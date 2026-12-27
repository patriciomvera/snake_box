import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30016 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1008892084880883740) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 9150593983432754987092) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535475754) (lf 8781650062872800903194) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1138699) (lf 14362001415) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 112163071557696) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 8560172030501967134728) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 127554489745446) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 105560230330379) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8781505939988143390732) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 1071971072872398928) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 105557411708952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027619828400288) (lf 105560230330426) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181492323) (lf 7010555464011580047382) (lf 7181492323) (lf 7181492323)) (lf 3195205))) (node (node (node (lf 1335431) (lf 85770966892568) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 1117019159479009382) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211051) (lf 104464342564896) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049477) (lf 16643981323) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 116561923440716) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 7453160222693544607756) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303956299961) (lf 108863060230186) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46731190542357) (lf 1008923973335646294) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 1008900882047959084) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 5903651739295679725588) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 114361960628286) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1117002666804314136) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 117655261069370) (lf 1613893) (lf 1613893)) (node (lf 129757943185604) (lf 8191246163922941165590) (lf 129757943185604) (lf 129757943185604)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 123154362794008) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 76974940848136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722695729) (lf 7010555471708161441828) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302667) (lf 94565516541963) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 14362214486) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933443) (lf 87970325725196) (lf 5704933443) (lf 5704933443)) (node (lf 7986864191) (lf 8560145030894435418160) (lf 7986864191) (lf 7986864191))) (node (node (lf 84023517438318590189256710) (lf 900805692213133336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 7822284278442500816950) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832738461) (lf 855785094202769428) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8781560015069509140550) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 918844282663174216) (lf 13490495621) (lf 13490495621)) (node (lf 135805726957799) (lf 6272631660065350516762) (lf 135805726957799) (lf 135805726957799)) (lf 3195235))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 123157516910646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 7010555456314998652936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 12349390886) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 100064618741814) (lf 3288473609) (lf 3288473609)) (node (lf 12349489316) (lf 819749697698054188) (lf 12349489316) (lf 12349489316)) (node (lf 117112149942421) (lf 7010555458514021908492) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 1044939579503476798) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 868376) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 954863184077553718) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 6272586621870053474326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 130857453863016) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454621) (lf 7527046286976412385308) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486189767) (lf 954875278705459276) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 7305766421785276301338) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1116978477548388380) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077023300) (lf 1117009263874359380) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1941613) (lf 8191120068630932701216) (lf 1941613) (lf 1941613))) (node (node (lf 614411) (lf 15033491552) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 111059801817096) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 96768432144426) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 109958276907019) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9150485875051465343020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 8191246158425383026700) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 1071978769453793374) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 123151745237016) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 963880277192015930) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 999900282413105174) (lf 1859747) (lf 1859747)) (lf 3211591))) (node (node (node (lf 1597579) (lf 1138712) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 10067288086) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960551) (lf 8560181050895361425440) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 819749699509993516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 13691076684) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 6051225687487578062860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153058410315186360) (lf 127554758180906) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 1117010364392734806) (lf 10537312403) (lf 10537312403)) (node (lf 11584834534455803985946) (lf 94565517049900) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241820749) (lf 84672327663636) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 130854635290686) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 1117004865827602456) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 7527172407557188288576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757942939812) (lf 8560199059796312801302) (lf 129757942939812) (lf 129757942939812)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 7516389387) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 117659287601196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 82472499068936) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488510795824) (lf 7231979450987862016036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433735) (lf 100064886734902) (lf 1433735) (lf 1433735)) (node (lf 105564995944592) (lf 15033303136) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916739) (lf 7010510422517748121612) (lf 14295916739) (lf 14295916739)) (node (lf 210014640521278) (lf 8781541988576371720240) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118209782210711) (lf 85769423388696) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372719) (lf 7527172402059630149686) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338079) (lf 7674728321559367811092) (lf 6510338079) (lf 6510338079)) (node (lf 3260715) (lf 122059079008326) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777241) (lf 109961632350236) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 9150539933640156676168) (lf 14295801989) (lf 14295801989)) (node (lf 135805324288167) (lf 8191102050933888303130) (lf 135805324288167) (lf 135805324288167)) (lf 3359083))) (node (node (node (lf 1237127) (lf 475147) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 136351656640566) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 855785093397463048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 104464745218086) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 112155286781963) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 918828887084318764) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 8781442889593360089100) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211529) (lf 936856486981271620) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 94561892663320) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744825) (lf 1008906379606097974) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323032608) (lf 828750302432985110) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473723)) (node (node (lf 1008911880453079196) (lf 774704905331245084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7896134315035445444742) (lf 9150548943038434689100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 8191210137324945391642) (lf 66528037642343) (lf 66528037642343)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7822320292945868685340) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 9150621006130030886998) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194637) (lf 8781442900588476366880) (lf 7584194637) (lf 7584194637))) (node (node (lf 1663115) (lf 1106026) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 112163608428616) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 127552476479496) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 1044936280029069354) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 112157300195339) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005339) (lf 114358605185036) (lf 14967005339) (lf 14967005339)) (node (lf 3211543) (lf 8781532989073698357310) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489084556) (lf 1116998268757737496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 1008918473160097850) (lf 14161584323) (lf 14161584323)) (node (lf 15638225061) (lf 8191210135125922136086) (lf 15638225061) (lf 15638225061)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 100064886702104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1008892085954936860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 104465953628222) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 122056528871456) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046286980775231620) (lf 900814492802809900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672337) (lf 123159530176596) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322191048) (lf 7010456379322219577356) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 893021) (lf 909828291610361904) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 1117019160485757030) (lf 14295408773) (lf 14295408773)) (node (lf 4094124077) (lf 918834384642457654) (lf 4094124077) (lf 4094124077)) (node (lf 1810645) (lf 7674566191972782178324) (lf 1810645) (lf 1810645)) (node (lf 3211553) (lf 8560181070686570725444) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 1117010363385823256) (lf 12819112095) (lf 12819112095)) (node (lf 13490495683) (lf 954868681635692608) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 127553416003606) (lf 57731273252903) (lf 57731273252903)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 10470121500) (lf 11074117765) (lf 11074117765)) (node (lf 95668988559498) (lf 11543642156) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871693) (lf 87970057289736) (lf 130305886871693) (lf 130305886871693)) (node (lf 958515) (lf 108862657576996) (lf 958515) (lf 958515))) (node (node (lf 1695919) (lf 918834388870463542) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 8781397853597086302220) (lf 14430134419) (lf 14430134419)) (node (lf 141303889002688) (lf 8781587024572645507120) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 963870386419851398) (lf 475160) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565935550622) (lf 9150485880549023481910) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321431) (lf 111060607123476) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 8781695125257353756746) (lf 3457325) (lf 3457325))) (node (node (lf 87045020344130017658339344) (lf 126454307012636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 828759098794573850) (lf 127008828350631) (lf 127008828350631)) (lf 3506539))) (node (node (node (lf 9739988966106397196292) (lf 12886040640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 14227767354) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 12349145096) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 7453376409769309945894) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 7516667915) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 94565516656684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 12349177868) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 13289062470) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 94565113888792) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 9150620988537844842550) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490593) (lf 8560009908611962896406) (lf 141302345490593) (lf 141302345490593)) (lf 3375425)) (node (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1035940071998275660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 7674737332057157451802) (lf 16712016103) (lf 16712016103)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 117656804573195) (lf 1335429) (lf 1335429)) (node (lf 160531650748420) (lf 7822338307344378200092) (lf 160531650748420) (lf 160531650748420)) (node (lf 114912455598217) (lf 1035951066711900256) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941677) (lf 1071957877122252832) (lf 1941677) (lf 1941677))) (node (node (lf 81000833945388945089052676) (lf 1106032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 126457259802696) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 81373255860236) (lf 62127843434569) (lf 62127843434569)) (node (lf 1693419988264583272) (lf 104465013653546) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 122060556353690) (lf 8781650055176219508748) (lf 122060556353690) (lf 122060556353690)) (node (lf 3490073) (lf 8560181067388035842110) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 1008916274136809496) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1008922871206674490) (lf 15235342531) (lf 15235342531)) (node (lf 15906709701) (lf 7674728322658879438870) (lf 15906709701) (lf 15906709701)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 105562444922904) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 85769424027676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 13288513606) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 7010528450110397169700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 963864884028997643) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 136353669906516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322158224) (lf 6272613637970259607564) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105581) (lf 1071957878195994672) (lf 2105581) (lf 2105581))) (node (node (lf 30238650343447) (lf 136348502524016) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 100063074795574) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 91269397528596) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 122058944790596) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 126450951569432) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 6272613645666841002010) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 85771235967004) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 828753600028393480) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 130852890460196) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 963870381587218443) (lf 2214731789) (lf 2214731789)) (node (lf 12416606373) (lf 819749694074175532) (lf 12416606373) (lf 12416606373)) (node (lf 12544308438262509879364) (lf 93467883945996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3318163) (lf 8560289146082511536176) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 14227767320) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 918834387058524214) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 127553281785876) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309873) (lf 8560289163674697580624) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972785569808) (lf 6715389547731715719196) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217821735768159698950) (lf 1117002666804592712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 909828290133966874) (lf 135805189808295) (lf 135805189808295)) (lf 3408241))) (node (node (node (lf 900799099506311300) (lf 13690830859) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 868410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 8781505937789120135176) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 114360350015526) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 963875882433953856) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 7822284272944942678060) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 7453340366678639755276) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 13557497930) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 864791188308672536) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194036617376) (lf 954868679756480570) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714698912) (lf 91269531746326) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506497)) (node (node (lf 3422871587) (lf 864776894657544220) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 963886875604074580) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 114359544709146) (lf 136355080093896) (lf 136355080093896)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1035913683047759900) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1035944469642133588) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535279146) (lf 90170691190816) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 106507) (lf 14362402902) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 130853024677926) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 105562176880704) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 107761535320076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260687) (lf 14899675230) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 109955995090968) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 105560632983610) (lf 1597507) (lf 1597507)) (node (lf 13060772241828601151522) (lf 96767089967126) (lf 13060772241828601151522) (lf 13060772241828601151522)) (lf 3227973))) (node (node (node (lf 1597575) (lf 85771235328024) (lf 1597575) (lf 1597575)) (node (lf 1417381) (lf 8265096193911231774748) (lf 1417381) (lf 1417381)) (node (lf 8560226109437932765320) (lf 1117019159479058534) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584211047) (lf 8560145022098342395936) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093893) (lf 16644137080) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 117661435084876) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 7674521151578461880332) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775456441) (lf 111062083518506) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182728842672787832836) (lf 117657073172566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 9150593961442522431532) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321749) (lf 6125012668180596998164) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 8560226103384309628990) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1008918473160097816) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1117010363385823290) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757943185572) (lf 8560181045397803286550) (lf 129757943185572) (lf 129757943185572)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 126452897726488) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 81372987424776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 96768029491236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433739) (lf 94567329038380) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 136353804124246) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151123) (lf 7010501415318493364236) (lf 5839151123) (lf 5839151123)) (node (lf 7449862207) (lf 8781505959779352690736) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517546408279848181766) (lf 918820090991050776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362592311) (lf 7896071254737473241142) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 12349243412) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 114362497499206) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749209) (lf 100066027552796) (lf 35736342749209) (lf 35736342749209)) (node (lf 14295867589) (lf 9150503904843137646664) (lf 14295867589) (lf 14295867589)) (node (lf 131407277777095) (lf 6493992588950267789338) (lf 131407277777095) (lf 131407277777095)) (lf 3408231))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 126456051843126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 7305703361494888349704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 100063074762763) (lf 5435957257) (lf 5435957257)) (node (lf 12349489300) (lf 9150404810258172526636) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 7674638245168773726220) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 1071961177267748926) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 917528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 9150539923744552026166) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401457348688) (lf 7010456384819777716246) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035)) (node (node (lf 123708011454609) (lf 7822194192156302082076) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023060679) (lf 9150539935839179931724) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 7453340374375221149722) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 864776897476165660) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 1117009263874408532) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194667) (lf 7674638256163890004000) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 12885770304) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 114358336749576) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 8560081977201117233194) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 954875280517398604) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 8781541968785162420236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227925) (lf 1071984267011932264) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682645) (lf 126450682773528) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644359235) (lf 1008916274136809530) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 1044936278686892054) (lf 15504007363) (lf 15504007363)) (lf 3227975))) (node (node (node (lf 1335443) (lf 94567060045848) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 963856089278496796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 10738376736) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 114359947362336) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 94561892663307) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695688749) (lf 13691125836) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573321) (lf 6125012663782550487052) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200477880) (lf 130853293113386) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295408787) (lf 123152416636939) (lf 14295408787) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 1116987273641803820) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241820701) (lf 6272613642368306118676) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 8781695118660283990078) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 1008922871206674456) (lf 6375858207) (lf 6375858207)) (node (lf 11953868501719538221060) (lf 7896161332227578953792) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 114359276273686) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 136348502523928) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 123156845821996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 5903651732698609958920) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 104464611000356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695879) (lf 864791188308672523) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7453232280287582666764) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 8781560002974881234992) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 1116978477548142616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 7822320307239519846454) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376054863) (lf 107762072190996) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 127556637229126) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 112160655638556) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 963880278936961096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 6494019610548032061466) (lf 128108608413863) (lf 128108608413863)) (lf 3391851))) (node (node (node (lf 1368199) (lf 1138746) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 12885426234) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 882806691161735176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 8560145025396877279270) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 117656804573242) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 954857684640153644) (lf 34638307680295) (lf 34638307680295)) (node (lf 990909030104334484) (lf 882806691430170636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227913) (lf 13154844740) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 918828887084204056) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691323553) (lf 9150593966940080570422) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 7010483406417541988374) (lf 123710025212113) (lf 123710025212113)) (lf 3506491)) (node (node (lf 8265006124671624773776) (lf 9150359765465805717532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 1008918474234003532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 8781505947684724785178) (lf 62129454243913) (lf 62129454243913)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1315075282931302404) (lf 8265042150715703230492) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912455614601) (lf 117655261233238) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194605) (lf 855785095008075808) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 868363) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 116561655005256) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 130851011411976) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 1071957877793341482) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 112159515033676) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8486457131592242069548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966939803) (lf 122055186694156) (lf 14966939803) (lf 14966939803)) (node (lf 3227927) (lf 7674737351848366751806) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 918844280247222296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 112157300195386) (lf 15235326147) (lf 15235326147)) (node (lf 15906660549) (lf 8560145016600784257046) (lf 15906660549) (lf 15906660549)) (lf 3408201))) (node (node (node (lf 1089541) (lf 3892510731) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 9150593952646429409308) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 1507445) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 127554087092256) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 954857688062918700) (lf 139275) (lf 139275)) (node (lf 62126769446929) (lf 126458065109076) (lf 62126769446929) (lf 62126769446929)) (node (lf 8265082710607389065360) (lf 7305604284502109274124) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 892989) (lf 936849889374634032) (lf 892989) (lf 892989))) (node (node (lf 954848892909928580) (lf 7517061131) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 954863182198292534) (lf 4094124061) (lf 4094124061)) (node (lf 1810637) (lf 87970862596116) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 111063828348996) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 123152416636952) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8265105220901695832128) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 130851950936086) (lf 56631493189671) (lf 56631493189671)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 85765799510027) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 6272631650169745866760) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 114360215797796) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 917610) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 828755799320117260) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 122057602613296) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 12885426200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565935485086) (lf 7822338321638029361206) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321423) (lf 114359142055956) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 122059750096976) (lf 3178801) (lf 3178801))) (node (node (lf 87046200935750735069642768) (lf 10469851164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 1035937872572366920) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7305703371390492999706) (lf 135805726941383) (lf 135805726941383)) (lf 3539307))) (node (node (node (lf 9740205138888510980100) (lf 13422878792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 14362001466) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 999900281473581064) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 136348770959418) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 1116987273641410604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672326) (lf 1044936278015803404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 1044943977549987910) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 94565516541976) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 100063075188790) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709890896033) (lf 828752501456273430) (lf 123709890896033) (lf 123709890896033)) (lf 3408193)) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 112157703094348) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8191246166121964421146) (lf 15638257865) (lf 15638257865)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 123154362793995) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8265060165114212745244) (lf 11611185315) (lf 11611185315)) (node (lf 128106595131529) (lf 123152819372128) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 7231979448788838760480) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 917515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 13422641224) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 5682272791614206427148) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583272) (lf 8191210146121038413866) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 116557293158484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 963864885371519020) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060556288154) (lf 8781695091172493295628) (lf 122060556288154) (lf 122060556288154)) (node (lf 3522841) (lf 8781541996272953114686) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 1035937872303685656) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 116555346772026) (lf 14161633475) (lf 14161633475)) (node (lf 15906709669) (lf 107762206408726) (lf 15906709669) (lf 15906709669)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 112159246352408) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1116978477548830748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 13959602256) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 93469494558756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302673) (lf 1008900880973791243) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678096) (lf 123159664394326) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229187940496) (lf 7010483400919983849484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105565) (lf 7231979457584931782704) (lf 2105565) (lf 2105565))) (node (node (lf 47832447000599) (lf 10469212184) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1116992771199549494) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 6494019607249497178132) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 127556503011396) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 7517061144) (lf 12819095703) (lf 12819095703)) (node (lf 13758963909) (lf 7896125307828606435400) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777123) (lf 7010483408616565243930) (lf 131407277777123) (lf 131407277777123)) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 91268592222216) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 8781695104366632828964) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1008906381149601846) (lf 3288473613) (lf 3288473613)) (node (lf 12416606357) (lf 7084369473998944649260) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509879316) (lf 8191120057635816423436) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 14362001432) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 130851816718356) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 8781695128555888640080) (lf 3359031) (lf 3359031))) (node (node (lf 106113677910173) (lf 774704901707366428) (lf 106113677910173) (lf 106113677910173)) (node (lf 118210990497987) (lf 1117002666804641864) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394310) (lf 936849887898239002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441009))) (node (node (node (lf 109960357789828) (lf 14228185172) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693858444) (lf 917562) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 8560226090190170095654) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 963875879145439243) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 8486367059599694495788) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 7674701295563557027852) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326221) (lf 1044946176573243466) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 918834384642424856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119024) (lf 963875879145439290) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564941984) (lf 828755799991205910) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522881)) (node (node (lf 6644097059) (lf 900805692213379100) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 9150548947436481200212) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801067) (lf 8560226083593100328986) (lf 61030076801067) (lf 61030076801067)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 85769020981276) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1035944470044786772) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355929156955920744490) (lf 828753601639006240) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 221195) (lf 14362435670) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 117660629778496) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 108860778528776) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 828759099868315690) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 105560632983563) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 900814490588217388) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 7453376395475658784780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 15570763880) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 112155286781976) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1116998268757737530) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 855785094336987158) (lf 1892579) (lf 1892579)) (lf 3260741))) (node (node (node (lf 1204363) (lf 1105944) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 954848890023739420) (lf 11611185285) (lf 11611185285)) (node (lf 1044945627757707400) (lf 136347495825514) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 107762877497376) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552835717) (lf 819749699241558060) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 123158993305676) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 82472767504396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956185273) (lf 114360618450986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980732527781374738436) (lf 117656804786262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834534455804051498) (lf 1035922479409578028) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321741) (lf 6272586620770541846548) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 122058542137406) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 1035940071326973976) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 123152416636986) (lf 46734412128261) (lf 46734412128261)) (node (lf 127558517031076) (lf 7674755344256643710998) (lf 127558517031076) (lf 127558517031076)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 9329000472) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 6124994647185017716744) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 126458870415456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 90169349013516) (lf 14430150867) (lf 14430150867)) (node (lf 210014640652382) (lf 107763951239216) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279781031942) (lf 963856087935844376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 8486367065097252634678) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 7453340371076686266388) (lf 6510338135) (lf 6510338135)) (node (lf 3195179) (lf 8560226107782356140102) (lf 3195179) (lf 3195179))) (node (node (lf 53328528793625) (lf 10469457948) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747289221) (lf 7896161336625625464904) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 7010510430214329516058) (lf 131407277777063) (lf 131407277777063)) (lf 3424615))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 12214681654) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 96766150443016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 7231979452087373643814) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1116992772206690358) (lf 3288604689) (lf 3288604689)) (node (lf 11946721428) (lf 864785690750566444) (lf 11946721428) (lf 11946721428)) (node (lf 120960574963908) (lf 96766418878476) (lf 120960574963908) (lf 120960574963908)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707))) (node (node (lf 10404098780955983101962) (lf 16643981336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389105) (lf 8486466144289054965814) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348640) (lf 7305604289999667413014) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391803)) (node (node (lf 864779649745649808) (lf 7895981168451274506268) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127008023044291) (lf 8486466156383682871372) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7674701303260138422298) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 9150593984532266614870) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 96767761055776) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269899) (lf 15436144742) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 12885819456) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 8560226073697495678984) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 936849888971980842) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1008918473160097803) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 918828889097732140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 111060070252556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277077) (lf 107764890763326) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 7516667928) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 109958679560250) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1071957876451164182) (lf 15504007331) (lf 15504007331)) (lf 3260743))) (node (node (node (lf 1597587) (lf 94560952975371) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 9150548916650155622428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 101166479220778) (lf 13758980291) (lf 13758980291)) (node (lf 16040902830) (lf 8560226086891635212320) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 94567328596012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 136353133035596) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 6272586616372495335436) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905708339384) (lf 855785096081817648) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537312389) (lf 123154631311456) (lf 10537312389) (lf 10537312389)) (node (lf 11584834533905444192282) (lf 1116987273641852972) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241755165) (lf 7010483405318030360596) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 7674737355146901635140) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 116555346771992) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 8486457142587358347328) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616135) (lf 8560226081394077073430) (lf 61029942616135) (lf 61029942616135)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 10470088732) (lf 13221568645) (lf 13221568645)) (node (lf 95669055742090) (lf 126455380754476) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871749) (lf 84671522357256) (lf 130305886871749) (lf 130305886871749)) (node (lf 974965) (lf 8560145024297365651492) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 864791193341919286) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 15435907174) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 91268860657676) (lf 1761491) (lf 1761491)) (node (lf 17249018049) (lf 114361021104176) (lf 17249018049) (lf 17249018049))) (node (node (lf 963857191810515078) (lf 11543085080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864796144030826654) (lf 7896107283534492270646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376054815) (lf 7674737328758622568468) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 8781695123058330501190) (lf 3375405) (lf 3375405))) (node (node (lf 35736342700049) (lf 116558702215196) (lf 35736342700049) (lf 35736342700049)) (node (lf 56629748359235) (lf 9150548940839411433544) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 7674611231267590848538) (lf 131407143526599) (lf 131407143526599)) (lf 3441003))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 13422362682) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 8781505954281794551846) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715085) (lf 117653516009483) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1035922479140782124) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960574849172) (lf 909828289194442764) (lf 120960574849172) (lf 120960574849172)) (node (lf 3260681) (lf 1044942878038360132) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 954857684640038936) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 1035927976967716918) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 7305631311597431685142) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 1008911880453079184) (lf 819740897981153308) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486466154191170060422) (lf 9150593979034708475980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 7305793443383040573466) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 9059893259) (lf 1138821) (lf 1138821)) (node (lf 1315075282931302404) (lf 900805694897848348) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 128106595147913) (lf 1117010363385987158) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 12349341728) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 1138794) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 117661166649416) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 6272559594774731063308) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 7231979454286396899370) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161207443) (lf 112159246647372) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 954857686116761644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14161633435) (lf 127552744914956) (lf 14161633435) (lf 14161633435)) (node (lf 3277079) (lf 108864402407486) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489035404) (lf 954873077803057176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 1117004865827602490) (lf 13624729795) (lf 13624729795)) (node (lf 15906660517) (lf 7305793441184017317910) (lf 15906660517) (lf 15906660517)) (lf 3375437))) (node (node (node (lf 872488965) (lf 9328607256) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 1035913683316555804) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 122058139672670) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 130852622024736) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 14227947604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 7453178237092054122508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 761917) (lf 12349472816) (lf 761917) (lf 761917))) (node (node (lf 1237015) (lf 9329049706) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 963870381587251254) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 6272631656766815633428) (lf 1810589) (lf 1810589)) (node (lf 3277089) (lf 114362363281476) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 123152819290136) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 1008911877164236864) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 8781695096670051434518) (lf 61029808136231) (lf 61029808136231)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 864776894657298443) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 12214288438) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 90169080578056) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 122056797306916) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 954863185889493046) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 16643981418) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 7010528436916257636364) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 127555160834096) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 13422362648) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144030826654) (lf 8265060179407863906358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 8560226080294565445652) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 127557308317776) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919820304) (lf 10469900316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 1035937872975020104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 7674638252865355120666) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 13422911560) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 15033172026) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 1044936277747367944) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 8560199068592405823526) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 918839882200645643) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503480342) (lf 7379562415175108132908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672278) (lf 7231979437793722482700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 1071965575314260038) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 1116987273641295896) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 900825483422728250) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 90170020102166) (lf 141302345375905) (lf 141302345375905)) (lf 3440961)) (node (node (lf 2885984291) (lf 8264961085922410414108) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1117004865827848268) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 7674755346455666966554) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 9060614155) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 918820093004709916) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035209) (lf 1117015860944175200) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 7453340377673756033056) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 1138800) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 13422690376) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 828744804203675660) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161204) (lf 8781505956480817807402) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 116555749425163) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 963864885774172204) (lf 16711688377) (lf 16711688377)) (node (lf 120960373571738) (lf 5682272796012252938260) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195163) (lf 7674755366246876266558) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 109958276907032) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 116555749425210) (lf 15235375299) (lf 15235375299)) (node (lf 15637979301) (lf 7674737329858134196246) (lf 15637979301) (lf 15637979301)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 116557292929048) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 15570215016) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 8560054952304818077732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 94565113888779) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 7305631306099873546252) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 7453340386469849055280) (lf 1941725) (lf 1941725))) (node (node (lf 47832447049751) (lf 774704900767711256) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244535) (lf 7379562420672666271798) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 93468420816916) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 111063962566726) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 136347495776280) (lf 14966579351) (lf 14966579351)) (node (lf 14295834821) (lf 8265060189303468556360) (lf 14295834821) (lf 14295834821)) (node (lf 128108608643271) (lf 7305631313796454940698) (lf 128108608643271) (lf 128108608643271)) (lf 3514795))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 93467615510536) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 8781442903887011250214) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1008906378532012043) (lf 5435957261) (lf 5435957261)) (node (lf 12013838485) (lf 7822239236948668891180) (lf 12013838485) (lf 12013838485)) (node (lf 12544308434414017740820) (lf 8560054939110678544396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685140) (lf 15033171992) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1441187619047702576) (lf 8265096208204882935862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690051153) (lf 8781695095570539806740) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408183) (lf 127558247841886) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454623) (lf 7084324429206577840156) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520195) (lf 8265096220299510841420) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 12349292570) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393))) (node (node (node (lf 109960827576454) (lf 14227767307) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 16643981370) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 8781587019075087368230) (lf 974951) (lf 974951))) (node (node (lf 14027202705) (lf 963875882702389312) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 864785693569187884) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 104463000387596) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 13960151120) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280084) (lf 100062672109592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 1008911876090232890) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 93468555034646) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3547567)) (node (node (lf 11208532131) (lf 918820090991296540) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 1008922871877861460) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 8781587012478017601562) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 85769423634460) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 116555749605460) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164155175485482) (lf 8560036935707285307424) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 352267) (lf 15033171975) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 123158187999296) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8560181037701221892104) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7010555475006696325162) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 1116998269764829248) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 900814490990870572) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553951382) (lf 108861046964236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 15973417070) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 117653516009496) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 918844280247222330) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 12349259798) (lf 1859779) (lf 1859779)) (lf 3162439))) (node (node (node (lf 1335435) (lf 196619) (lf 1335435) (lf 1335435)) (node (lf 1351813) (lf 954848890426392604) (lf 1351813) (lf 1351813)) (node (lf 1044949476249747592) (lf 9127763976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584210991) (lf 108862389141536) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552966797) (lf 819749693805658123) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 126457528238156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 8781325796003048243212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140754200477928) (lf 122057199960106) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981044251920580612) (lf 117655261069323) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11584834534455804051482) (lf 1035922479812231212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321693) (lf 7010456383720266088468) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 127556100358206) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 112157702848536) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 123152819290170) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757540286628) (lf 111060741341206) (lf 129757540286628) (lf 129757540286628)) (lf 3473749))) (node (node (node (lf 9463472261) (lf 9060614168) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301387) (lf 7305586267904576503816) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992432) (lf 12349374500) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302663) (lf 100059450884107) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 15033253984) (lf 105564995960976) (lf 105564995960976)) (node (lf 1745107) (lf 8560027917512914272268) (lf 1745107) (lf 1745107)) (node (lf 210014640652350) (lf 108863462883376) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782145171) (lf 85769020735512) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 9150449851752004452406) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 104463537258516) (lf 6510338127) (lf 6510338127)) (node (lf 3244331) (lf 8781587036667273412678) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 105563585773596) (lf 35736342732825) (lf 35736342732825)) (node (lf 13758931077) (lf 8265096218100487585864) (lf 13758931077) (lf 13758931077)) (node (lf 135805324288199) (lf 7305658335394219212826) (lf 135805324288199) (lf 135805324288199)) (lf 3457383))) (node (node (node (lf 1122439) (lf 1105978) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 12214730806) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 8781442887394336833544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 7305766428382346068006) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 105557411708939) (lf 5436088337) (lf 5436088337)) (node (lf 12349374612) (lf 900814488306401324) (lf 12349374612) (lf 12349374612)) (node (lf 120960574963860) (lf 8560081960708442816524) (lf 120960574963860) (lf 120960574963860)) (node (lf 3178761) (lf 909834889216999492) (lf 3178761) (lf 3178761))) (node (node (lf 10671595675) (lf 819749693805658136) (lf 10671595675) (lf 10671595675)) (node (lf 106115691389089) (lf 9150548930943806783542) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 8191048005539336503318) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440955)) (node (node (lf 1008894837821505680) (lf 774704904928591900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023109831) (lf 963882477960216652) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 104463939911706) (lf 1908841) (lf 1908841)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 7527172387765978988572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 1035945569153761366) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 8560081971703559094304) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 15435874315) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 122054918258696) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 12349423658) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 918828889500385324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087259) (lf 8781559983183671934988) (lf 14967087259) (lf 14967087259)) (node (lf 3162391) (lf 8560172060188781084734) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084564) (lf 136347495383064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 963882476215304250) (lf 13624713411) (lf 13624713411)) (node (lf 15638225093) (lf 104463671476246) (lf 15638225093) (lf 15638225093)) (lf 3293511))) (node (node (node (lf 1597603) (lf 100064618266648) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 1008892085552283676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198019) (lf 855780694075883568) (lf 13893198019) (lf 13893198019)) (node (lf 131407076245678) (lf 8781587015776552484896) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 864785690750451723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 6493947545257412608012) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200363192) (lf 882806693846089776) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14295474325) (lf 123152819290123) (lf 14295474325) (lf 14295474325)) (node (lf 4362575931) (lf 900819985864540214) (lf 4362575931) (lf 4362575931)) (node (lf 1843421) (lf 7305631310497920057364) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 108864805060676) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 117654858416152) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 954868681233039424) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 122055857782806) (lf 61029942616103) (lf 61029942616103)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 11543593004) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 7674566185375712411656) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 8781505953182282924068) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 918834388602028086) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 15435956326) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 8191102043237306908684) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 8191291214212866113584) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870385950048390) (lf 12214255640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565935550638) (lf 900819988549009462) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913153249393488019486) (lf 108861583835156) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391789) (lf 127556905664586) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 123155772080156) (lf 53330676293657) (lf 53330676293657)) (node (lf 47834058006599) (lf 1008916275210747976) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 93468823470106) (lf 131407143526567) (lf 131407143526567)) (lf 3457387))) (node (node (node (lf 40133852209157) (lf 12885426187) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577741) (lf 13690830906) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 936849886690279432) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 107763280150566) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 7114014731) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 94565114003500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 936849886958714892) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 936857586492899398) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 1008900880973791256) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744801) (lf 1035927977370370102) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025113761) (lf 87970996813846) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 1008911880453062800) (lf 7084369465202851627036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489772093574) (lf 1035940071595622476) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 7453376403172240179226) (lf 66528037642313) (lf 66528037642313)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 105562176487435) (lf 1204357) (lf 1204357)) (node (lf 160531180961796) (lf 9150485866255372320796) (lf 160531180961796) (lf 160531180961796)) (node (lf 128107132035269) (lf 1117010363386036310) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941709) (lf 999900283084193824) (lf 1941709) (lf 1941709))) (node (node (lf 80999653353768227677749252) (lf 917511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 123158724870216) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 7010429357724455305228) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 7453340383171314171946) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 112157702848523) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 954857686519414828) (lf 12953526455) (lf 12953526455)) (node (lf 122060556353738) (lf 130851279847436) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293463) (lf 8191246185913173721150) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 963880277192015896) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 963886874261880890) (lf 14161600707) (lf 14161600707)) (node (lf 15235326117) (lf 7453367393773962166294) (lf 15235326117) (lf 15235326117)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 105562176487448) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1035913683719208988) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 909831586185822270) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946281) (lf 8781695102167609573408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187979) (lf 963864887317676076) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 14227996756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322190992) (lf 84671790792716) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1711431637323710524) (lf 1044936280431722544) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 30238247673875) (lf 136348770959466) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362575901) (lf 1035927976698921014) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 6493992585651732906004) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 8560226106682844512324) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1117015860944044056) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 9150593972437638709312) (lf 14295802051) (lf 14295802051)) (node (lf 65427854647335) (lf 6125039693076896153626) (lf 65427854647335) (lf 65427854647335)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 85769020735499) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 105565330604086) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 6272640657369000624136) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 127554355527716) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 16643981424) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7453250294686092181516) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 130853695766576) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 13690830872) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 8486421108292781178934) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967038111) (lf 122055723565076) (lf 14967038111) (lf 14967038111)) (node (lf 3244337) (lf 130855843250256) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919787536) (lf 136349911810076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 109958679838792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 891813891624452122) (lf 131407143297191) (lf 131407143297191)) (lf 3375473))) (node (node (node (lf 900799099506311300) (lf 13691314252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 15435874362) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 104462731952136) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8781559997477323096102) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 918839886428602432) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 7527136367765052981292) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 7305766414088694906892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 936859785516154954) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477269) (lf 100059450884120) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 918839882200645690) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564942032) (lf 828753600967917590) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473729)) (node (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 1117004865827897420) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 111061009776666) (lf 16712016073) (lf 16712016073)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 136348502523915) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 918820093407363100) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747652) (lf 126451354255462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856929895) (lf 7674701306558673305632) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 16644104312) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 7231799293808627335180) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956300009) (lf 107763548586026) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46730922074131) (lf 1117009264881107028) (lf 46730922074131) (lf 46730922074131)) (node (lf 136352328261814) (lf 9150548925446248644652) (lf 136352328261814) (lf 136352328261814)) (node (lf 122059885199514) (lf 82473304375316) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244315) (lf 111063425695806) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 109958679560216) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 1117009263874179130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906414757) (lf 108861718052886) (lf 15906414757) (lf 15906414757)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 117656804573208) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 11543199788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947084) (lf 15972868206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 828759099465662500) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1695889) (lf 94567328989228) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 14362165334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 7674566187574735667212) (lf 5839167571) (lf 5839167571)) (node (lf 17181802716) (lf 104465416306736) (lf 17181802716) (lf 17181802716))) (node (node (lf 84022336846697872777953286) (lf 819740897712504856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592315) (lf 7527136373262611120182) (lf 4362592315) (lf 4362592315)) (node (lf 14832803997) (lf 7010555462912068419604) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8560199086184591867974) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 136347495825432) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 918844282260521032) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 87971265249306) (lf 128108608643239) (lf 128108608643239)) (lf 3539297))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651596) (lf 117659958689846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 828759097586614280) (lf 130305886822541) (lf 130305886822541)) (node (lf 13651122103079349665842) (lf 855785095410728998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731785) (lf 100064887128118) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 7896026213243641315372) (lf 12416491669) (lf 12416491669)) (node (lf 12544308438262509764628) (lf 828759097855049740) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3482023) (lf 12752191550) (lf 3482023) (lf 3482023))) (node (node (lf 1261021641035644936) (lf 15435874328) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047702560) (lf 8486457137089800208438) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690051105) (lf 5903651740395191353366) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 130856782774366) (lf 3424567) (lf 3424567))) (node (node (lf 106113677893777) (lf 7379472334386467536924) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393167559) (lf 954875278302806092) (lf 118211393167559) (lf 118211393167559)) (node (lf 8781695141208057757862) (lf 1044936278955327514) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023))) (node (node (node (lf 109960827576452) (lf 14228217940) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 107761266884616) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 122056931524646) (lf 974935) (lf 974935))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 864785693971841068) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 8560145011103226118156) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 1044949475108126800) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280076) (lf 1116992771199516696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231053472) (lf 1035933474257109050) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214430625952) (lf 8560054944608236683286) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178821)) (node (node (lf 11476967587) (lf 954848888547131420) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 1008922872280514644) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535475786) (lf 127553684439066) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p30016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x411c0a050c1959e18a456950bf80d60a5406950bd817e034416150bb892642da85cc80b0d8942de1518630a16b0bb437850b3817e0b1a858c46f00be0e241fe83d6a15f1b6404b50ad891a18c2855c29f0c611c1e38380b4a15302ec853c0cd058542961da85a6a1471bf405a50a1a05e08b23f1c7fd0fc6197a84fc33f14a92cd61a18b34a037017c80d509d819e033431850518dd61d5a80dc03900e11d0e0ac80df05021bc2387c0cd018e406a378c05f0de21ecc3a1822b001a001438746f180be1bbc38b9050845f1bc4117509b868a239a389c7130e3d40ee00880b520761b5284cc10905c51d2e3d9874aa07b023c81e426583fe099284bc0d109711e0e3f287828f230424818476f8ede1e4236cc6d901691bfe37f80b4a103023c8405095a1060d8a849c0ef057d09960478265049d424683181d0848b0c84122507b80d641ea847c29706a542360438244a01b19bc806508b865e0cfc1ae508985260942843c80b0ecb1ff43b247498faa1d22809c0670092404a83ac06720e9421618b830e8f3f03e416346fb8f3e1dbc37d46f98e961ecc37c5045811603bc1359044a1071fac3ba5081840a0a6c128507f852a08e234dc69b20fb1adc3f487fd0ff5413605d80c720991b8637087a8a0f70a5480d507989761592806c6750d351d8e8368763101240323f5c7ed0fd51c1638280b4a0ef1ebc3de88108f471ff43d1507581ea4132839c1e106fd41c633f85450d9141be8128380a0db0b341a28326a04b03b4812506b890e18c203ac04b00e941a62498630a0cf121c06947458e8a0d5a832c2a50c6101d60338075017e18c2818c069037640c23a2c0cf0c61091e12380b520761d123a0c7e50e81418e39986eb8fca1baa814c063205141860758074a0bf05640e8505d80c202d48238144a0b720243b15059819e0d5a814c03700e11bce3fb86f2856f40a415b4f8b8cbe1adc7c587e0a0ab1b24403c6b71f16201a822c05101511e3e043806303ee4154123873f0e7b1fdc3a246f1a08a1d0236dc1e107011b6637e87f50de11b4e3c880b50db61c1a003c73d0e861b4c36c86e70f1e001a380c7010169001e00380728f171f943c550578e861ecc3c7505583ee08b2829cad3048629ea828c071000604fa15cc2b90169413e04b82b50de61fdc3aa504d809201d2825d04701691d663ac80b48e271f9438950498c42258a823c713208b1f9438047598e061c5409f42b98e0a0ae436c8758800f001c1eb502581160624812504380c200e406f815900e2409e05a90270dcd41063ea8720a07f1fd439e503d83fe09423c3c7f50f0d1c7605a871d20771fdc37f503983620a5c1b58352a06f1cbc0e950358212052a387c13f00e21c3c3fa86e68e131cc43fb8708a05b023c81650338db21d0a3e5c7fd0f9540c617e814aa05f1d0c05a86d90e0940b614e824ca05707dc1155029816a1d4c813c7f50df9409602780a8a04729442f48a4ca04302ec80fc0bd06ad407603582a1203707f411c407b80ce01ea80cc06b054207f411d47dd8c8e1b7e36f87dca02f0ff42dc50158cea1b1c7bc869880ef013403b501381e601d27bec49508c10d4633a8f7c869f0d44066834e8ec3033c1a943b9877214f427246e38dc61d82104c207041219b27eec5411fb940462fa86a68dc31b843f8500f8a4e07242b2500d8ee20d7a805c09f08d51b963f386e5100e402633a86c89fc73f8c3b146dd8fd61b743ba835ca00f0b3c17150058d1a0c6435550038d1a1b3418d86aaa0031eec370877906bd3ffe10080309ffb159433884bf0f721e9426d4ffb8ee21b944038ff89fe713147f94ff98d021b227fbc4c51feb14fc7f9c12f09cd3fc63b8875b90121d6a7f7c0d10ab13fb63d187fd0f6d1a76337869c9fd714cc35f4fe982760bca3d2c7ed0f493f9e08b866c9fcb03ec1c047198dc21c627f1c8090fcd3f8636e875f05e53f7e3d087ad90121eb27eec1df013e06427edc29b04953f6636586a69faf1b14322880710121f5a7eac56309771fac3f687b8896312c405f84ba9fa7168435e84e49fa31a041a182f09f9f19c425f84d89f9b005c01683ca9f97023c0ff8fc9853a092a7e3c06701ea01d27e2c5bd0cd93f0e64583fb19093f0636586ae9f7f0adc39e87f50ea53ef605f80cf03cd1c563ea87149f770fac7dcc5bd1f6f171c3364203818a032c01842018402080c33645058d1e1414036848907d53ed6036848907d13ece33086670a0d3ec636686ae9f5f03cc7d6c06700e93eae084813283df14e423541e983de02ec0f44fa98c361afa7d3c48509713e9616380cd03d53e8e07c8371058d142e28586630a093e862ba85730d7d3e7e2b6856b0d7d3e7628385050d1e3e6e241806d08160e341f54f9789063e5a7ccc0670906104c1f5407780ce03dc20c80769f2f104c25c4f95899e13443358f9105c13e4e35b835d0ff61ff43b94f91844e087c0184f8f8c363e362a086be9f1720243fc4f89853e09327c3c6b70ea21f7c4004f858c363e0e29c86be9f0319ac09682e29eff12ac25780d29efb1a6c7bdc6c71ef31f9c7bbc809100d3dd633786790d393dce33386630bc2176c15182389ee319bc7b7c67b0d393db626484cb00613da67b48f6b8c1e2b4a7b4c22314a13d9e30982af0c953d96166833d065e0c9234cc66f0d313d8e24e84a117d9) (ReplayFast.packedGroup 6 0x1314273519b8786169a8ccc5430a31465e3108602a32b1b3c0f0837ca3271ecc3ca5191877a3f4a8c7c589006146363d487f10d39462e3d284daa31319d434e479b853a0d4a3c0c3a90f021e6a8c3c7eb09b6195434e5185839e15a28c1c49f087f184421f51818b12161c01851718a4e45c28bfc7b30fc145f626d84d9023a0e840ca846b038212542b4517b898e145a8bcd08306bd45de09782e484bf0abc12f517583fe092a8b9c089010645ca3e6c7eb0f9945ce24f843ea2e302140418337039605fa8b7c1c106f945b63f5869ca2d71b3c35f5169859a0d1419651678f2e1ca288bc08b01da034a7eec5411fba034c04581909bd314cc28e4d6780a602aa0d2cd67034206926b3cd671ac606a46f44d67834e068c0d58d669b2303ec88b41a5834a068c6c851638de61e22671c0e301ae038467150c587120ffc633c3d7218a01ca630d16318c20a44633516581b610e402086d8a2c70a141418c78a2c314ec0ca515f9d8e45761fc8ec49a0b343c2da8d04a2b7121c3175159836a04440b551578c3611a28aac0bf017a18c22bec57d0d7615e28a9c11702d545460da814aa29f0d6c0ce9090a29b133429785510a2d452e08581ad030605aa885c38d0a02442a8a4c16b0232145a8a3c2c301a212d28a2c1bf0ab1450e07e82c2a28317342e9866ca27f022c0c9513da0c2063289dc399072e19b289ccfa103d144de14b8365225144d61c983caa2670ddc35f513189060faa897c4c509c9437613790dca25b0dcc35f512b859e0b82894c0fd058d449e20683eaa24b15bc0f65123837a052a890cff106b9447e06681e4a23b10cc04c511b81f212d288ccfa10965445e2b781eaa22b0a5c16350cd852e06fc8665113826604341705111898a0ee2398c6f30e61443e01a817121214436116800f07ad418e83181d2a217123c1f4510981ee3eb239cc7390de9441e24183e8a20b0b6433647fd81da1ff2881c0bd01760d4a880d05b0fc143fe1c683ca9f7f0a042d7863b1f7e08b281bc77d206d43f61c683f0a1f70d641aa4d519aa2055c6d350f989220e341f550f7870a0f5a87ac48307e1437622d80aca16306c40f250a3854a0d4a850c6171f19415e0cc816f006e4242827c0f108ae02b2821c0fb03cd3eee35b8fa58ef60d7a1c9c393072219b2138c05104e2117c0564809854a0d5239cc739042520160248fac849305cc12448038ff61eec2b1480185021fd606d803f04ba1fd23ffc0fb09650c4e189814c8e8f1d1c3a0902a8ffb12e487484b48ff3013c0c490dc86271a4c186424982020922185c30b0cca0c4a3fbd05707ad1fd6041904e8db3020c36c47ed80c64282117c063045d1f960368fba8fbf11dc858400780ca001a3eac19b20851416282850684930a241244245810e09123e7c0f91f4904fe0cd813e8e87066c3a1478f850e1e3a039c05f00e501c602f807082c702140b1422b80c608aa04dc08301350596042816487af01941eb40978106025a1eac06507a90f6603283d88463018c118422d80c608b20a2c061028905060308140828701840a140998106026226ec67109b9137e33884de89b719c426d44d98ce213623e2c7ed0f891d7e3f6875e8f7b1ff43fc474f8ffa1d3a393c7fd0e4d00463f280108e731f9439c470b8fca1c2a3bec7f521451dee3be877a8edb1df43b6472d8efa1cb238dc77d0e351eee3de87ba8f5f1ef43d747a98f7a1ea23ccc7bd0f311cae3de872a8f931f7c3e747c78fbe1f1a3cbc7df0f2d197e404865e8f6720243e4473b8f661cea3d8c7d50f611cd63ea87348b071fdc2c146d58fee1b523c0c7f70f011cde3fb87368d6f201435b47fb90061ada3fcc7fb0d6d1f863fc86b68f83200435b46d78ffe1ada32fc7e10cbd160e3e0858280231b5c00846d58daa0042848c0df00be4242879c05f033203840ad803702de4242815c063205541fe035907ea1e31a2c3554fdb811e3f6a7e4c08f1f913e5e07b8f968163022c05840ad811602b211cc06b047110c60488430847b01ac11e423b80d608ea11fc06b047d094604782508497023c125424d811e0932127c08f049d0fae03683ea829701a40a5415180d205420a9c06902a501f6033807c8157022c05540a9811602a2057c08b015d053e034814e829b01a40a6407980ce01e20b5c08d02d50fb603683ec87df01b41f743e980da0fa2844c08f21113ed61ca8fb483a31ccc0e85091a12201c2877c1af206b01a481a50ed88ae12d2875c6d10d7d1d463ef8750a053038481450e988b63e82873c37521cb185c35f50dd81da022c05580a903ce43740f24f838d9e3e0a871c069035e052a870c61b04e9437e34586a68493021c0d183210492058a86ec6cf1f09436e05e86328e43007c01683ea87e301b41f842498e42092286cc5590e93133428e47218e921c8286bc0fb096943560d386f0a1a7020c06d825d007e025a09fc0ff02aa04fa868c0f9052a0b0a7c4c3e30a111d4e12a90c68dfb023c7c44635853e18d205ac0b50c7a1bf43fa875305753f5e2f58fd68e071c0c05a5061808e019c83050cf80963eba7e3c04b1f8d433607e848501a51b6636c809aa19727b41a189f880ff013403f470d8faa1c32864c48d216d431e520833f147d43163c386e6a163017c04486d3216108be11780b4a0570a1c81550c3811e0a4c0695047816a)) (q (ReplayFast.packedGroup 6 0x16147b751c18b46168402c91c0a4bb185404a87c10f2e110a92dc6930a054966169812b05c9495e30f85810bfd495630d80a704ed49361d883c10061492e1a19210a47b014c058518786f60aa4323510f8d123f7e36686a89a4334844354eb79d2233cc12c8eb69fbb1e843d684f49f1314ac09091e89edf17cc2d04ca98a4619c46544e418b4619a41704d99893a1912651c091011a14d428d4c9f9b32328c21a8c9e9b3310dc21c8d989b9706648874dc3818a02dc25c4dc1893e200a6dcc0c50182024404686630ab2147a6b0c66b05c5349688e85649a430c8c91e80c301820d5a68ec2c3070132a61668ca899c312b42bf4cb982660b8a657cf770d8d32a61a2922a993714a443f4c4b8a82119a422c7bd0fd24032191d23b064621ac42f88651936030c013823906e20d946258851108a2162489c08b011e186492548599226349c19088589937022c047861904ed312e68e82df0116023c046818d03260dc435e827686470c8c435492d8116023429f812f0325242e045808d1215248e3478f88911714dc8ce48858cde0d141a843238186094c05b82c306452166045808d1936349a191c3230d760c74451888b0186030442c8c9490ff45b436b4859818202dc29781e686470c74451832311162164048808d10a22194414914d0a3a146c6db8885097a150c7ef887e921f096c12a8ce090b3030405b81e6864748ec18e88a3111632e442c832310a2244c422cdb71b850c8e12183210646211246fc0c501820244046923f0ab2146a422c84511be48fc921813b1245216605b8015011a3494121890f195e32a416f8fad108a216449681c91abe34840ab8c4a9a4b030c12980b70116023c0468cad1ac234946e0825d0586372a692c08f011a36e416f89131a4a05544114caf8116023412d8255195d330e66182591c8134ae121891299731b3c12980c3018202dc1618c9586ae0dfa489c08f249a244c0b881731a55244e926808b011e32540b78cb8921f094c91c488b81160234445890b8a7607840c8488b81860cc406280c1003a022c046890f121615047ee819306ea047409786bf0c1221fc44585231225243e198866f0c2a243c48cc6d70fd64622489c66f0ff61b5c3d49186921f022c04685210a5214940c9812f1231242e198866f01160234468890f1ede1fac48986d70a42148c0c9812f1215244e30789129b6f024404685311b6d3fa63438fe89fbf14ac343813b024213d47ef84da9b87009400a81329953022c047808d1952370412c8dc29b6f131c28e4d1d8116023c046827304f20dc4655c6bd0321326e65582ed1a3a357c0ba8c9a9a4704d417945bb8b7619b2655c08b011a36dc69181751955494e3e086df0c894946307824306561804927c7c90ed11f763ee87c0a49b022c047808d195a36e40ba8d24a18b11dc862524b844609e28bfd17f0c01492640386c6a4570cc491546498f821b7c32448c38cd20b9245fc8c3126a184c45f48c38c16183c4614d278116023464bcc971a4d490e33d9242992f325c696817319753f867f0880c9a4f349c6dd52478c221fea922c26d0585490e179869d0dc61fca920c4b908cd48fe048808d0e9148f6047808d1bba3a3c1908edea4770094060814aa473030c05b82c2a317462c36b51bba376136234dc66f0d35349e69381751961325e0b78171192d48de0b98cc0a46b350c6ee817319e148ce14d8205047548c614a9226a45f014c056522d891e1f92915c60f04861f8482d8324a453082c106866ca44f07f411d522581fa12da893c38d224d488e218853323b1488604484790ef9487e21a843d19f148760db816aa43719f436352198362034a90bceeb08063bf290ac4830969484e74085b51e95484619a835ea41f0f6c01842f580d20bd27f9c53b1fe541f63378f71066a41f2906c335055e3e4a6bec6471aa31b7c3f74d3d9aa234f40ab8db30bfa35f269ecd3d0bfa356a17ac06d0a150bbe177865705e9482e21b8098a11b096484652098806366a38ec2810e39423604b86f92119481e0d0810302c544763dd87fa9b23035c01a8d910ade12cc0b6911ca40b0a8411c504780c2411a901c059006148060fa825b211947fe2c591fd8d2219b28fdc63d057547e60da811102a5472624783eea09712248e441438336412c0a147b98a46158c3db87b90f461fac26f84db07ee195434c51678a5a0ce404a844322ce0602137c26f059303bc05642c1859202f416051f786fa062c35f51f5868a3dc47bc86c8a3e715040538194a3e30a5c1ab51eba3d60e028f7c6b523d215148f6c7a122df3ddc3624ffd8d6a15148ef8ffd067645ba8f5d0cd0afd3ff635a8ffca3d312fc26d51e78c461b1a8efc4bf23bd47962a2907123c715948f0c7bb1021477e83884db0f4a20328eec6cd0d7d476e29b84e4a3b3133428c51d7821605aa8eac6210d8d474e27291d18cce16828e7c4c70771473626384e4a3630cbc8d851cb81e212da8e4c39507d5471e8dd84dea38b03c405651c380a6113c8e0c38f079546fe35386610b4546f633485a6a3771ea43fd51b98902435a8dbc6cb0d7d46d629884c709cd465e3059196a367131c27551b1867e0ca28d7c22305c946b61e184eaa3571a4c28651a98d260c3a8d3c3bd234b131427451a3877a13b28d0c6cf0aed467e33385a30b4201641c883caa33b) (ReplayFast.packedGroup 6 0x3d4c6d782df0aea12d472a8e310866115c01c819b0db2344a481c6cf0192031c03485710ada38ac6d5874305d20bb41aa8f20903f39fc2b68e78893301b47788c7d093201b440ec2df1ca1205e0d390b48933189436586cf00da12646a481f3050203843a188170faa207c40e85ef201a3de47fc462580da01a46cf44998d961b3c24c8f131872240c48385ef0c493c4e0368d499e9215c47134c398d9e0324063806d00d20d6c61c835505d21d0c6cf4c399e2615b478b46259206241c80686750c4a352224cc6cb0d9e01b420392b508ea126461c8571120624e4713835b06a10116404865f00da019c0228c8518a601b40338fc325520fcc6458c9107ea11c463f92ab05be315481792af8b321afa817c06b00ce316c0f9806918920324063805d0d9e1b2c2b8929718a231940cd80e70502205c63b835505d208ac3a08701103e207431e9014902f0a040cd805d05da0d6c1158817205d4ab6372900ca557008c00984e318af14e41e54c5380ce31c2022c06718e20fcc06580b9008a12d23aac7370ea90116404865f25524aac02246d9850207cc12e86d901360f4437a87410459011616f84330ade15b42b583f3019202e4036806900ce01740108c851892314462a8c7f0336011435f903f0c36116c64482c30496310423b8c6518ae036462986d898af01ac033828104fe315a955c45510123e7c9544c5384b2097462951ad88aa12d28b7c2590db140fe06580b9089212d26abc0230026185c1e54d558c2e12d26a6c6991a9345bc3f34d1185be041a659c0c7017201b40f381ed02da06241ac88011a0d31f6036806b1ce5212e7a184071e95202609b88888e0b1e8c26f465f80da353c09b888903f60ff46ab8d5300d215bc68f92ab1a6507ee0338c4283f307ec0fc865e8dff197c3f345e387e64a1a09bc55b026d128e1fb8c7c826f128c1f980cb017212e409b45b78b0a168a2b3c53d0acd16ce33386610a11159e00f80131f1a04ca09bc3d900ce322a083c5f90b0a169a082c28100ba1bfc38292850daa40cc2db85b3020a041c115865f026e1f9c34c884a8947178c2f384a319660f641f98d11201a1fc43dd85670ac6149c16f80df0196032405c806b00d212e46d58e791ca605640cd803903e601c484886e706b240fc40482c71d9920260358e7900d236ac1408743045a0ba44044d11a546227a3fac06b1cf20a040348dab018e02e40ac8e2b03ce07b40b6818906b21fd46884d2f8d1e4ab22f1c3d907e6032c05c806d0bc612e47a145e387fe0f641f980cb017212e47aa44a387b20fcc06580b90946178c1ff84b91aa9178e1ec83f3019602e40368d2e8bbf178c33085de89470f641f980cb017201b42518d2f89723532251c3d907e60fe49438d491a5e128a6dec0c7017207b2697c5e725460f0c44f8877201a14947ea44a3a546128a659c3d907e6032c05c8cb2997b361c0ac8e14996712e477e47b987f23ba2251c89f0f7221ea1ecc06d07b2128c7784915922a36f40b98cbc922b05d40b78cb28947128c24d84a1255e34bc95980c70172079c0f6818b06ea1afc30b89149a5f4abc25183d900da01a46978d6d82ae367a697c3d900da353a622c1591a3d246e03680691ada055c69746d38b2e4412260c4c50a7a46b20a1c2ed051a050a251c06d07b2125e0338c8487b3125c25184a125460fec1fe83f5127240343f487e70fe21e8c7bb87bb2572246c2918fcf09be13642b2865509820f640aa884687b32074035806900ce017462286c90d8a067414685b50da60f6295cc4a1093624541fa83fd00ce0f0c63f503b86ce07b2804c33f2011236e7728c6c827304e446d4fdd8f461edc633c5230ac9003e34384bf1fba1372002c00f000a319a6cac4031b2904e625088e0826f04e409b903a9dcb0ff42018ee4a2c71b9c3c383d49fbf458c04c431b8d1a0c6c7ef52b78c321afa958d2b325614ad60368067191e0ff47a452b380da01a41fe8d9f02b2389a958c841255f128442352a78d1a0c649464809818e01b40348dab1e860bb42da8f2110123d5a951d2a3254d380e6ba8c5502b2380a956c06d00d2131428452a7a54e0c740348daf2552031c05c81ed1c624aae0ac88249da744a476952a980ce323a952c06900da4a92953d2a31e054a962858882a547032c063806d00d2156434592a1899a142270bc1591c2d4a7e1ae929d8ef6204a94dc4530d7d4a6635f853f0a820f2a94bc0c901720b1a94ac5350d7d4a4e412888302762182948c61904464a3e8de82e0a51b01ac03482cf06214a2e30c85a8a51316142f05287819602e425c528585021fb2003c00704594a0e7f8835ea503199c335820ea4ff14d40ca527d83e649ee147822ca4df011c93752798036008c014802f1eda13a286dc20307d5423624883eaa083033c05f81ec8e9702fc86d4165820205cc0b24723841208e2006c32104b21c8c0b18003001a4232391c72320821d2c37b8245000a025a846c27f211905160d08103028949de03081a90e0949d60768185015149ce1ce866c84630a1c1185271830e475a937c0eb00f149b60e79179a2f24032935c7a50ee93dfe2bb82f51efd369e09d8ca51b5610dc6d352698cee1a62933c4c524cb1a4c33650f5884a43d42145263809201ea930c6b920e5477e29191dea4bb0ce492e525f8322063c02780ac9edf))) (q (q (ReplayFast.packedGroup 6 0x1b41f980cb017215ac42587d522311b9e312811d07e601b4415884b1a0e20dc0ab80e10196031c05c806d00d6017473988091e7a0a0481483670dce1ba43798d91102e3d2241bc023002611148da83ca905718940ab803700da31f481486e90e6e16747288d0703e6097410a4817835248823fec497000611e43fe8817103b055c412481b855e0cd41b1481780da01a46ca8d9c8ffb0fcc06580b91aaa1ff2404c0e100da01ac0348d9f1ce63c5414088168ffb0fcc2ba47f58fea100c2028f448feb3cb42038f308fab0fcc036884b120615b22f1c0c91f4515d606580b91f4212e22b5c84b08ae15b223cc003092e11e408e891b104911e603680690ad615d423c819b1b3d11e60368f43092e000c0ad80df006e11e41ecc55b07b115d62b58003018e01b400f816d02de15d40b58df08aeb000c0b68497080615d4063801f02d515d60b7816d02b6037c03680b900d601a402e8013122a371c6eb8d651bda02ac0cd845d089e117c6f781fb011211bc6e990290502409a2b5c7d5033601a4036819f1b42125c001815b023a0fcc2f18f9f0ad61fd42ba819510411f561f980cb017212e424b80030ffa1ccc40486eb00da01ac73987d502b604741f980cb017240a441084b5019202e403691f308ae0b0c8af4809892e000c0ad811d22c21fd441047fd8ab6125c001815b01be074c3fac0030faa05d40368d068fab05b405c80130156116c2258539015204747cf85170cd646ba1ecc56107b11bc60ba86f08dab021c0fb86d48de3036404c46d98046004c29b8c568cbf16842bcc66709d515d606580b908b612d22b3c06d00d61a3c2f044a387f6128a259d00d1aa2191223dc2ed0e8511e68318070879b032c05c8d548137097404d422b8b0a16820fdd12d252d04de0f9822a820b0d9494b406f84863d92022c6e1201900861fc8eea8007000c1f98023003e004c01085390a7614dc1e5813300dd0086010800307e6032c05c84b308a60114037c06d00ce310c6a783f91a95011600186bd07e6008406580b909661aec2b340218006011403681fb004201bc0828f431c4e15844444105804201bc2a182f500d2197c1fe881d1b5501be06380b90316079a010c01f002614ec29b8132800701142a182f500d601a40338137004220240fd8003092e11ec6328c8b1892316c074828109e2206416f927718aa40cc0f9822b05d20bb463b806f187215da037c0c7017240ec32f40039012000c0368c7d0a8601a47a18ec71b3e038c239828103520b7c728803900de32cc713856110361f52037c0c7017201b402e85770af21b3c0f2816d0312341c041825d215d000e404854305ea01ac034847b058a0ffc1fe8e791b5630ec76682df035213c407080031ca6206403781f30fea4a142bb83cd0d4a0412010c137008a0fcc06580b900d2017448389210bc600841fc83ff08f215d468f8d831b36038448182df1f4235d425a8d6f007210cc22b819f0db232922bac04511f2008223cc54305ea032c05c806b00d234e46bc8e6f1d0213c423c402180da01ac739806d00d2367c09b806d00423b1a23cc4b510562492010c0450352241c2f183f30196032405c806d00ba0084140857502b2389c7d089031e5e1ff481f84b522ae341c79e84790496459412c8ea08aeb0a0448380e1008a06a449085e30a861bc485a82e907e601b478a8c390af61afc1b38837019602e425a861b0aea211a61cc0c9018e1b3c1aa400388f601740d484f110320384140877d208e1b9c0018070924301b4022854305ea01a4778881d1b0d241e022806d00ce32140348c4911f313c42a192a49057125448182df08ae09ec45b86bf0bce1a94367892911f23d9c40fcd51201907ee03681fb1a9e0ff46a9481d89e2220a09bc04500ce04dc638880907e6032c05c806d09723bc4404854305ea0fcc03483f91b0e3bac27889031f4232f441f480980da314c77883fd1df912661628498826f011409b8373252d15b679784051e95050e1fc83ff1e7504de2a183f3026e15ec94b83f3250e0d942b681430cbf150c17a806900ce31446458c490ac213c4490414388f6150c17a806b00d201741fe8e2b1cf236ac79080df02b213c440c81428adb0fcc943806d092e4ac47a1449780da125a24cc06d00ce3f0c64842c587fa0ffc7aa41378d7e032c06480c701720dc40f685772236186c162404587e6032432f8809008a126409b83fd07f220742b6881f1dfa3e8c2bf481f87e60ff41fc881d0932032c06480b9105612d240ed2ab1e7215ac79a456d808a04dc32f856d10111fb60fb87ec8adb12642b683f907e6032c06480b900d601a402e80210d7e240c79c8d9b1cde45742b7903f01c20a0471284b51e66066c219861b08b611dc1258d03103e3a7a2b6c3ff07f20ff47aa92af1e6904de32f8809008a126409b806d10960fcc7a184031e5e4aac9574137808a01a40368d9f1012197c2b6856f1c4e056406f8ef1026e241c80d881c920f01a40368d9f0ade389c0cd815901be01ac73980c9018e1bb439a81d706b244a4763874306b60ba41aa8f149207032c05c91ac90573ea4161481f806a45ba2bac2af105515b60368f4889331b3c24c856d00da4a5c763456d8d9e03241fe85750ada4a5c76645759da63d4a24cc3f3019602e4035806900ba038424c83fd07f2207c4818f031e72) (ReplayFast.packedGroup 6 0x8d42f25079a0f21a728b9cbb70a4e283248cc66f123145be347866c97db2fb4510852514652fb6296852717d93fee7fd835ea2cf14b44e7516586863e4a8aecfd52019402e2a0900aa2a31a2c336514f8a8a1b1289bc5290f8127d629189f4a23b16a42d183c7231d1ebe94f8f5289e71eec3d787a90cfe12fc2a284f2a2331a441884dbd8a8a36f287dc4cd24b543b633891ba97bb0144058439b873649ca511c5810c5217fa50dc4bd09b51fee04a87fb0f32110250cca1b17ba28642928a2297bb149c2968bdc943714a4291852b14352f8e514852d17c543760e58fbaa16b0d0c1af50af855209d284ac4810aed423607880aaa0c712042184fdd8a8a3f745e9505d8d1e176a692c5451a49415e1ca84890861411e7908f1507ea3c3281fc629243540ee20f804d084d3e967d28812908f211c285502fa3c2158a814c0cf06a9409e8a5857a9fb70a747e1c1b706a53d267a4900c9f5307041af4fa3899e00c27cfd0950d393d4e34083430d8d3d262a087e90fe21e8c3dd917c9e7b12543224f398d1e140a40fc677103e30e26c8c5e91cfe36444064f318bd249a2796c6670cc2140a78bc3bb1edd3c4e31185e920293b4e07d84b89d3f17c42c28df0845717c41154e7f8cfa188c3624c039806301a718c68b0a0537c634485da9807188c6014bd58c4218a45ea4c058c4218a460244f389b213cc1fa85628dd3134433642c5858a1ba26f7cf7720e137b626881472355375e4a08dd3a42e31c26e3d18d09bd36fe06681ec897712ec80646e58dca1a722dcc3d30b71181e2c086290c0d36f683891e118cd36e62f285dd0bea0fa26d7c80917ad368625685769b3b0eec2d34d958c424052112c3c7044a169a6c8c7eb201935d6311921a9acb072c09c4d5785260b1a3e6c7cd232d35560e5817c856f03a415b4d4d8c422212141d0870d8d0036141800c9a9314b492e4d398d0247d2661c0f300f9243e4878cc29a5f0cc49284d1f81d247ea689c67f23dd207630a91668fbf038c3ef48158cf2207236ac4951029026e01f809a8adb018c36a44a387fe128a0a1c1430ad932f607e9214996718448b94c7d82b6415a122c28904890bde10382f68de300f43784c578d1636e2629c1af029930e63059256984f0d0c7fc4bd38a4647a24cdc11122a1249607890dc92431b2c878491b88a209a448d80ad0032006c12580d1086100162da8004923702f405f824b005e10c248ac493053e034a483c49f0ac5240e154837e91f31b847ba484b83fa08e2423d25b21dd210e26391da90830a5411f42f785ee08f241ec1fd0479207e3e6869c8c97207c325483b8cd60c4241bc15b006e453a415c0f1015d001e2468634800b0014003423183ee08c2410cb150c26301a40ec4bf09ed041608292371b7d206629b84e6902f1a4c34883ec902b0ff43fa48098c4618845e947fd8d2216142ed47d5953e17a454c4759934217a44cd42c5858a3f0a374cc91058b0b1442546e7898e146236ec1b923ad1b6633683930c5b1634018462b8cea35322bac38d220d15ae2e1908c893308147ed449786ee1ae43cf82c1052609e223cc62b01a218b21ecc29504750f4602980a8879f079c8b581e4879b01f403d80bf00360fa202ec5b524f5000e06580b900d20fcc23c805d079a0ff46d584b900ba11e400183f300d20f341fc8d9b07fa36ac2b58ca5023a0f3c6b7817502b6458441043cf87e60f3403483fd1b560fe46cd89031f410f36034806718910d462a0819483f716740ebc2cf05c906a629e84ea82831b147bc869c827f1b748064139a23a15a202ec05d103a000a082c17502de32da02ec00301fe11e408e83f300ce04e40d48c510336017423883d1079e11dc6458843107e05046448d2f0e2220dc41e86f318fe0e8c021883b0de2112c620405d8272019c00181a9102a31440358c5b0dce11e408282e905da31dc02e806718a211e41f98c8b07ea0f6463f88410db230e42bf405d833601ac0338c5b01fe032c063805d226e319414080e50e06411c39a84ef09e24aa42ac80c9018e156c0eb4105902a066c033806b18b603fc1f980c90172017409f8711020a1d6407380d901ca322c6208c650ad631fc1c280430daa317413382c2820b01ac0338c5b05020a34632810518ed06a61f9806708f207ec64583f518fe0f3436c8003023a0d440d443cd8dce11e40fd80671916000c07f813908e236f4035806718b601741b8836718ca31dc14080e905da069c40a875883f704e423c83f3019602e40fd84b886c70d8c2b487bb0ef107ee033856f05ea125c647413980ce11e400183f302aa314409c8c7f07ea322c94383cd1f4104e6033800302aa31440358c5b0dce04741f980c70172008c0098575191607ec0f381ed06ea0d9c63b82ed25320fcc03580690d7a355c27381390cc619ac18a4351a36a355a0fdc3f30db211e4033800302aa31442ba84990b3206a623c8067191611c40368fc30932309c0358c5b000603fc37386bf03f61a942b88c6505ea323c14080e9035213c44928819125218f482e82ed06a115d648185748dcf000c03388250c4a055c638462580d2361a2f1c33b2559075e87d81d68ad7032c05c90ec892f13c441f447980da3bc423c806d0bc63b1c3fe84790006125c01b806d0c4a055c373856b18fa40a437487370b3a39440f982168ad7)) (q (ReplayFast.packedGroup 6 0x4d8c9b753d1867a0d72075c0eb01594f3e2c383b70b41003606d800ca79b16a42d1858707954f2e0f0916092ef0cfc4bb52b1837e0d4a5ded2b10a4614a45de4e559c96395472c53c98f3606c40db8190a78f162410e85a2a78b02f46df53c3899e0e7a96fc69325bd4dde1139376a76f06540c88129276d4f0616791fea77f090c8d853bd860a19b29ddc55123b14ee61db84c909d51ba634786e8a76f023401853958362440c0f64ea79d4e3a62743c90f1d0d4a167478eb504b233c266ac90f1d0e335412e8e389c8702dc06092849c7702449ca4ce5998a3a24672825b1c853316662825504ba3362662ccc504b238ea56cc343067e2b6272ac6c31ca94ed69b19264a76729bc2948a70a7631d2428d93af890a15629d6c5230ad14eae2a191d8857f02dc06182bea75303e40f653a7825205a40c953298bbe4ca47da533982d24ce29d2c293049949962669264a747436428d53a184860c929cfc04d00f54e7616f8f04836b06d40a6539b80b216829ccc33524b94e5e0ff824ea72b0e3c0184c459ade34cc6228c429adf4e54624815b1add4e560aa815718a14e4e14e8250a7230c4418681bb02994bb69c2936f25d94e3e150823aa5534aa428e538d891e0faa9c5ce3319223b546d887431d013a9e75586c31d4d4e260d781ec908b19bc4225387865e0cfc1af5385859e49929c1c33120d94e06216846086270c4c185537f87ee32129bdc53526f53c0e78186c31e0d4dee26a816926f64df6961851ca6f714d49a18519086205a4101537982ce14629bbcf9126d24dda5a3c69126c619b259dcb3b168d4dde09482e2965f0cfc5975361871a4da284fd361213e295a9bac31126e70454336537187f6101c636536f8d261ba29b6c5a30cd2161c2c482e526d704a4018536985a20b4c018536385aa4d8a99ec06b01924cf2827c053209d4d9e06783eaa6cb13349a14f5d9ec23c9c3618f5ca6c70b5c018536186860d14535535f800621ca9a2c2a304753dee33a8f7a9df33aa479383211bfd050633a81409bbb4d1493d4b47970a0d145a347df9dfa3be47308edf1de231c47838ddd051e16d40d187dea6bb05a428e535b867e0cbc364908706514d6692c82e505a200c29abc69309a20b5c336535585ce0b94167831ea6a7088c13d5351814e312a9a7c66b06192cd619f8b34a69b363c0ab8c76a693015c9a483caa6972de41a28b4096770d0c19f8b3aa6930b3c1c951b78a7646da086c10d021e19b2986c67526194d1e0d98558a68b06cc0c751578a82455a3eac7d515394d0e29a8516a683044c284533f867e35d299ac49b26694cf603480c706a60c2a99dc49d087d4ce626a8518a66f184434d4f938a523e4a64dc66f19354cd61d18f34a66714ec8b5533189a610c2997c48f084d4cb63659004a657112435f53298d1e1772993c5092246140a992c42720763eb2991c4550afd4c862158604a63f02f405d8354a63b0e341f649039b2a4b7419d8902a63704ec6c353198d2217722dcc61f0b714c5e367931583c214ec2bf53118d020d0c98853138a8615ea362c67f195e1b12988c621055e4972987c31f05c14c3633f868116cd4c2e18e837ca6131ad41a18fa51ea5404634486cb20214c1e3658ce0a60b13dc2da82eea60747148b053018cce13248fd462d8d1e19b42c5c58b0c594bfe8c6803087670ecc27550778cfe04ec6138cafa0ee13d2372c6750dc91f5e18f82e28f6332bc3eb47af86860d72381c3430c421eba2a7c7030f62153a97ec6cd063a43c28f1d1e30d9104e624f8138a5f74bbc1ae52f981e6065297bc11d09bd3cce89d83f09a070e8c79a8f33086e340a97ac2a30e454bce05f85589ef73dec34e52f18f521fc48c452ef8dbe1dda976c4cf1f214bae08a814ea5d3033c25b52e7855e2a0a7bec42b1ef94b960aa85648c930abc19a8648a5c71a2c970c3190d594b7e267866ca5bb188492847dd855e1f7296dc319200d319e0e78c66a5b304b496bc22705c94b56366831d0d5d4b4e1d190eca5a30abc32352cf87821692966ca4b25970abc54352c983fa1782963c6b907014b1631086810d8942e63de90b8a587122c21852c187463f3a95fc621055e4942798d2371aa33544798505d8b0a417295ec2a304714aee2c285a4a0bb0f8c82e52b989363f567ea869ca56b063c0c980ed01594ace00c802f079547f62c291fca5632ee42928bc690432084305860f162d1bfe33786770b021bfc79852ab8d021b1a022c04509b93e768778f9ca553122c2ac52418116024405b80c524814a9629184dea1ab3d5471985611eb90a366c38e6118e23ad46a18edf051a0bb40ab80e121a94a7e2c0861f0c0121fe337887ea53304bc29f84eca50f388479085611e4944fe046913ea50b07b40c8527b831e064c07681ec8e13006405641d38526092a092c1250e12074a6e0c5251b812ca61c78430961f2ca4306860f0c162c3a595cb2b0c1e182c59652778d721a9a939c5f10d5949a60ef837ea4bb4a7c36352578b12161486d52519afa403291bc6230bd21912910c23523f717842ee91f589220fa278bc6171e2d47be31085ff2377194c36351ad8f4a1f6a595cc250c262caa5f9c545201d2ca68d68bf30c2a2ca28d6c6110c262c328d5c14b0a1905f60e4817c9aab149c6aa518f868641c28c6c6910b1a19b28bec6670cc6) (ReplayFast.packedGroup 6 0x416082873091a30ef48e891da919314f41e193d691530ef489748658a6e468a41cc6b70ef64e1a3b7c0c1016e02440128015011a36dc3b781e703ca04cc297851d0cd6502419182e28edf2194a4981e1194615c42b785350a8648fc6db86bf122633143048617018200940a68091011622a43b788fd1072369c47b476f8ede1b92454c6751192234446a88a90662326a662c9130a6a44fc06180c1292607841a9808d012214743358663004a48fc0a6830f05be1e7ca44808b011e3a24662885e9d13023c74454938a6a237aa47cdb7003a022c0148025002a009c0998535276d4e8e35d8e429a6f096c12c8d36a41b14bc35f4ec98cca19a42ed4d278c26483262bce1302b236123b7c33f0edd1fd62f383ff0fe9219645188650d1a179c18c93a30d512196435948f18ae524c428886510e2030c060833d069a3b24a4a82df1a4d525606080b703c93b26061948f01820d344388865067a02dc764549390ca21c406180c1016e524416f834d10d60cf4764c2c71d924fdaa48c08b011a063406080b703da14ec89f4c578bce4e8c62b86a8a74703140608091011a4e8aa47c5e706363482a46c0c301820d4a920c61724820eec9eb4d658a4e3592764c08b011e335272ece5d0b623b2262bc091011a198c62b852f0a39522e06180c50c651dbe1a188c8833b1dbc0ce5489912a4fdc121886aa7471aec36593a2a90f133428f511d8c2e4472a42c66505c1520e825913108cd520630b85a08af314f41e1857901b52806306852d0f7927fea408a010a4627faa40c5270a562e626f4c02d09a637a4a1cd4390a2d28a6514852314652e965d2861922d62e02a3fc27928fb03bc055547b8c1621faa3cc3390a4e1ef2a3bcfc7070151d6310946ca8e7112c0788481096951c60f0857a8f0f0a04116477f8f0e1dfa7efc4571acd0f5606e83d5086e3f7a05ac0e9016951be3488314a8db1a041a28333249142be197833d1eca0d7412090aea6834d04993546b80ae4d52a34c10d0061519e36e8516a8cb19b42f2820905420c1c11c5463809e02c29b7c619044616da762c6190b4532be2018ec4989f14f41e184e4988f4dbc01845b98bd616e213fc05f04fd1d5607080e501d2313a13fc06100ca311a109c0e104fe07d401c8255056a1d5410945618ac20752364c67f195e1b22a30c4bf0cfe41c42a28cae824b03fc0cd812481d7011c075545f80a24712a2ec88b0a6e015c272545b8e7e1cdc10954598c2e16a29a7c10b021e14627a8c53f09d52d16331934e88fb2dfc1a28b44800b11f4002470781ae01ca0cec19d01ce1c1a407c29f04a1201e305880f0f9217fc8f7864f100d203e40787c10c9a1b1a79fc48307dd39de2bb80fb0af539d6338852b0f7939c67388e751e7e16d47a84e71a8b239c42d68e76a8b316c42d78f409a53006c03c4731993234a40b88d3283b303640ba86f10e620762a2bc03f04ba515639c809aa8a70b7c1c0545198e205646c3544f85be46d2a26cd8302b23192a25c23f04760c0c1045449a452092aa23d22904a151161ab80bd0969358e0ce8d6288ab1afc22a944381fa12d2a20c40b0ae950fe1c4847707ad2d3633d8679169950f605d80cf09692ca62408b28a87710ac28b4327859a0c9aa1cc1b902d506f60de8150a86f0c241808378816b0a1405a54358c3216829c4c0f3271150ce365857ea86316142f885a28537081414d8238a85f0424826814aa85b212ca15c04b285302f47d65427a7f208fc08a80cd0295509693d81af031d06d608881b4891305440a780bb002e01e21cac489072a0fc2a11c2cf062e0154171439d873a147428c85a5071e4b0aa10c109029d507e151823ea12b06ec0a845538aa6425428b541d8a5621faa0dc46f0949506636590de8d5b1a2c35654178242137aa0ac12f200d0e7633385190a3a0e7496150b5866e42d2a09c66b0cca141aa08c12f2369503e31185e91109461e19d87d9230d494680a925127d30cec9f4540d86960de2a05c4d10a11502618b9006a80f0c5c895540580b238ea8e5c44b23954fbe9f79188a8072a6454d861f153950062da85af1de54ffe3088aa8a7fb182c3068aaa9fc31a047f08ff8a7f706b40b553f9841208f29fbc08f011609cc42f43d588ee0e241ea53f586de1afa373c5310dcd1e4e3d18792a18b035c862529d8cfe3f848384e17907e4a8a6c4d29d270d130e07f84c309e931ce6c48e1718e5017623e81f300b9241e29289069e6f0fe479b483f8a8a20fa9f9c54511ad41e62919078a7e301ac03486690cc20c429f7c7e927db1e8c7e753eb8d224a329f4c2a906f54f1e1de87f6a7770ef47b753a78bae4d126aac3371aa9368629c8da09a3f0a1468f53078a6a4e9a8abc0a722ad466e29c9306844b186c11240db8c2e466a04dc0db013532f62088cbc9967149465953398a5e4eea8e6c5352671314e30c93c68fef14c48e644658212314a231c4650d7a118a02ec5b50fee01729f3c56323c21b229f2c0571f9a04ca9f1c6790d314b0629492c0a7c3015c1e553df85a60b8a99bc5e9266d15960e585270ac94f769ee8c250c222fd29eec60b0c1a2fda9edcd4318e2055c6c342bd84f609e415e82509c8702340458e42a7b30cfc92e53d781160244234537f811a024428e4143828631fc9bf8c90a7ab051c284938d0a0d4f4e0a38310a6df)))) (q (q (q (ReplayFast.packedGroup 6 0x2e2e3388b8aa8e314eca3854d98672184c36b4f9d890e26027a1cf9d23b517ee2fd8f42a9af39dc25a85769847182c96e4c219842308c3148c24984318843118c2098af315c634545b8a66185c21683b508d14de624384b89f0f07cc12e803f28b5155e2ab937884c70ce404a852d1f0e098aa6ac58d04a1534e1119354a9a31ec43224247810e091aa67c4c70aa24ce48a6838f22b214127cec5771f3a15eaa54c50902124c9a702c30f06220a84a544d77852e0b0c05d91f098b338146bb815918b153361a78eaca9970c6489554c9863a531e17086650d554bb616792eca6430d1457947e3859a1f8a32dc65b2641531619f9070a9870564620509182b2066c848530b8d9a4c2aa0fc5c5283d496e1dd9458a41f522492d8147241d2776a6189dd065e276aa61c335066227e2a5fc33906662bca9b0c06d26c1471e33891c69b2f327c6cb54b7a2760fa2a5ac019005604ca88fc0bd223d527e015802f223a4aca71ccf1d148a097412c8e389e3b10f421c8f1ca8cf03b40575163a93e11c48b1542380aa01440c953ef84860bba7d1c10f1f454f06300924f06494bfe16793c125fd1d26a338748a653460411182eaa5f7088c9ac508d809e423296bc0ed25a7013c05552cfa2760fb294fc22307171af41c591bd05c9441688286a8a48713542698f9096872cd45a14c5f98be3acc2018eaea267012c03d50d1866621fa7fad1810b493d9624f86449eb34da417248c3918616921e2c66b25ad06a61e281a89e7b16142f992ce9db3508ca034ecf844238f609682e49af3071c8bc4ce78caa14ac8c54cdda01a057438c87f086433b8474883211bbd331e1f19288991f501c8814ba5a5f6191a5ccc2cf062e0dec1be90d106192e4630892d2971714ac090918a965b2cb4591849f16212df671e8ce7198e095466e49ab8d720dea4c4c4ad03dd205640a8f590c763b3a40ac6390c7a3b623fdcfbd0ab11fb6331866b061d1e3e066823a8f13323c64986c318ed17eea4b84031909175630d84b48b070a1c3f643d7a8a238521d2c4c5189d0e2e1db83c909c64d62196c2d3025246ba178c3390c2a1fea177c60b253d0bae30c85a684531984331919083f307e43318ff483f352d4a5b89ab296a52dc33984bf23121f9c7bb87ad03f23fe427a8345297d07e6a5b91890fce1eb43f487cb0f4612fc33186910d1e52d429a82f10cde19cc2d585430a96473428b93790856054c11483450d860bbc2ea832d05da0bac0fc88150fc60e2c2fd83f31e2e0f5c5c887890a52160c9f791e91312183430183a5023e15b22fdcb8b1b6217bc5d3432d931204ec6bc42ef8a8608a436194b5068a1a3c8e686910cc64de40a994b7131204ec6d942298a6a198c28c81610a2e52dc8c487e70eb652d417886611ef6187419685fb045252fc17745fb8bbe4ca41ee83e11e2e10c2196cf7b23121fa43b284bf0cde19cc16694bd0fc60cb42fd89b285e3198c29a85e7201a1f9c3ad87e90eca52d433985ab14ea2b24166834527063654178878f14963d942f394b7296a2df4166834524864ab427885c70d22186478a8ef1069e0da494a4b7d8bce40343f786df0fd21e8ca5b8b9916fa12fc2f9861917162e9c9608b910a6a029c8998ba508d618843058f3ca9833a041768db0a97f04ec4c449ab973226aca5ec345059a04ec92154bb84860b341a2833106494e0e9c1834502c2466437254b9866229d2a5bc68f157544ce05385410c320e842ce804504f6047489991f2a96b1a4453054b3802e04a495a54b1844204c41724a29945214ac2938c00a6a31aec35c846108d2486607880a89d17186c9a84e458cd219841864981854a48624bbc97706860d144c04e3d9c7a3a2c12d8e449c7b097412c8e3ca0c71aec0ca444b8896471400d9062a45f14cc235444f889e48baa57c1fd240552b61c683e8807700ec2018072a9570b64901473b896a529425c861b22d508560f9803900e60854377c73b0ddd52a6104823aa21b01347d64d2981ee34a2074c28108e20fec2d880e90f3a1e2c3a0910ca94f1074a5050f788e20fd487b54a5896a14e425c506781fa419a08bc11702321762a51c4310a6614622ecc5d10bb219b28bec411220d1c0616a917d23190a4623a82910e014ef616b81152779419e14c9066a94303dc03e501b81c2406aa4fc3fd00e53e661c483d69a53104c6948f98a93b044c9b95207810e0a2438052038726480a03cc3e9017e01e2039c0e300e5129e0268fae81d303a432184a68fdb021c3f64b29888a2ca2389c1450e26481a2ddc5c10b75526e2f994998c32041a04ec09d0329525ea4b8c7f07fa3cd2a4bc3f507f2322aa4ac1fd2255524e170900700aa04ca56dc33f14e111f623e8343067e2cda56ccad915b60d14572505f81be417aa47c14929131a4c28353798a6a4de2a0dc54108c1468e672810513cd1bee21a941a894b1bec252512f866e149c1b14d65866e35924bcc5730ffd25de4bb89789b4f3a246d34fe38a46149c4e64e899d12073c0e489c69d132a1c0e389ce9b4f25744a981cb127534ae46f80d2998b08ec18a4b2f86862cba651d08b14d932061fe83f5190123f62008f4291ef03d403e48d5898a45ba42fc679193504e629281388edf1dbca47891310d61dbc428c08b011a0634428885f1a562252464c61711911cc67b88fe31ec9) (ReplayFast.packedGroup 6 0x1a40338c5903ca04bc9ed4c5980d2019c1eb483f825e35847a84005a54e00149af42b38d121aaa156c01f002646dc099400590c221b441f85f50192031c1aa8899019618cc05c82c707e60d0c036806b00ce3ab47718edd18d2397c15682b3000920fe43680c9018e02e4035806900ce0d547e086ad11124a8c9f9883f03da073c62c8c5705da35a287bc5370aed1916305861f0c893cde0358069063e0b3ca374d979b2e363a764c6790cf6235a646c331066627aa36ac6d5191a3cdc7a245e18cd2199433585e125ea3b22643c3310666277a640c0d106ad1b5636a8c81190d197e30b83c30a7a197a865c3bb290143262fb83bd0d4e1ae435d91d29f331a9c33085a48bff187c2ff86449b3318446cc4f41821a13847ff4d318b1207f42d14cbfa10209ca0b7c16f02e605c4698416f993205bc65f46398c72190c76b40b588ea02d2751c3cb0c2e16da65ac061226523f61fb88fc900f3cec7a583f51ea91dfe21e804107ea0e1487b877f0751173e04180891969066e310880680c3066c16f942d00963eb405e92270d2202dc0cd81fd00ce01842df82dd1b2501860258fad01ee01842e7841e9b4b1a4c28485b30cd6311a0cdc1fd1b4a066a714c0dd01ce3302703c2af138136ee29b84ec9b5b3db42754da9855e29226d2c04b1f5a03dc05b8da503fa01846d4942d0d220b64033841f0ba2364a6d4cda5009607f403385c90b7e0b647d680b71b25311e96f8c469b4b0b8c167942c9b2f3c942788f14888f111c9954d938cda35c626a84d300613286783863d1d69045e1ee81170061327e33394fe9313327c6cb8ca1087a36922e7d42d00963eb405e92270d2202dc0fe80670ba20f749b1946905c511be30d898887ab00f40ba83d480c350b40258fad017a489c20d840f00c2173c3fe40618836012c7d680bd244e0184033876f285a0b3c34894af09aa19b2227c57d05734a1c4e742918b0a043213ec08701123a8a12cc47108ea11bc7a0419b8096096203acad714a60abc547406180ee018403a8dad00ee36ec77f407583360a8c03a419d807a05cc905419b809607f40cd82b907e6103c9ce8061052220f40ce840f1d920b8a0cec83d0b5607f411c827d203a11c403290cf1b7635c46d48d93011206747cc42b983fa4324227823901a20e3c15c444f83fa012c0cdc19b04b10ae61dd84308523368c6dd8ef284b350a411d406180c2433c719406187e6103c71480612856489c03a819b881e1ff2030c0e7033601840fe829b20f608e480e883d017a09f415185ab1daa3d2c7548f271ec211c4043835b0c7a0a4415c878b04a60964703844f1a2938a603b8f549c0f3e647a74dbb860250b26b5ce371c5216d47034d638a5e1b2c266868b0aa2432c2834d5f8afe06cc2bb41a788ba359a0d0c52522cd06660cc81a10336069c6dd41999abe06640d18d6a9abf358c6af54fd8bee1ab25f5d4fd143e149c5f5552389aa046a48ac08f122954860db9152aa3f02ec06784b88bff10ec21a85fe9ef33dc47bc8f52aa0f541c7d9546980ce0124a34551d8a5a14a45084be3899a141a510cbe30a5614a45104d379a6e3262a8dcf570c763b32a8cd007069d3e9607e84b88f273e946ba44678cca19a42ee43d188ce0f4423044099f9e1e4c2045517a96e1792a8acc4f0cce036a3b1c33d0ec5544e2f985b6a2f30cfc8bc5511980e18345f0550f8b0a0baaa86c4a11ac9523e2aa948eaa1708ec919829504e554260a3811aaa0f4e342d950cb8af606bc73b4ffb86863fea4f7c9ef219500360b9800c93df0cfc1a289eeaa0b13148ed4e779cee07942bd550383824c4aa80d0271115437629390dca9ff046c2c554fd8a4a14b451848038d86200a717c2c704e538460e793869c173844705863b1c5d384632186391c2153ee19f8a78a9f32f7c3058be0a9ef169c20685a2a9eb15442a994d68dcb0cfc3724fed8ad23fb495254f381e617ea813d3390aa2409a8ccc161233153c6332866b288d1b7636e93fb0af953bea1c851ca9db0d1483854eb868a3fe2968c61325a13e7607d8f9ca923073c841514f8cfe453aa38c31d292132061fd8c809bd310b46f4505f8336417a892c1b32249154e2978552a6f700ac9bd400d83460032383c6cf28e10f1609883c4876714f41d94035806a1c1a8e5c4812395123624690aa9b431b2c6d0517b8a6245ea96bc18925ad5176262945c9fbf03c47ef53378cee4cda9bac2d726e947be30591ee8c93184c3244db98d1236e29bdc01726f54e06299938099c314e467051838a4a460a92bc58724ad463616a918ca9d30e341cb84ea8aeb3ed42ba846681db03b46b34fff80aa3ffaa4bc5390afe1ae4230483b8cc620ea2fdd4970bf63cba46dc8db1ddd539e3658576a9cb198433492cea9c714e430b84ad07761182a64c6cd299112ee25d900ea1074e1c8419188a25f072c89753e78a8a4f9aa70c33d29b5337609d8cdca9bf04ec6d5480f83fe203a74fc62329a1130e3448e9f251216dc151884a83a312fc33c85230d3a41e43f487e70fe21e8c3d687bb23d23f3c27a84c30ac6010c0cd81550246039c38581d0a1fb10a487e8426a21f17d488747fb83661fea279c52309e53d963088f64a177161494490bb0bb5537611a820ea9b70b347f4518b8ce2462a8f5c6cf0a7647ac8ca4d7d9afa1a6297bc3a125ed)) (q (ReplayFast.packedGroup 6 0xc9ac487b80064d8a43bc00322391b6600186d890cf000c92648618006430a42dc003222d213600190cc9077000c7c8482580063e52069c00301a500c600180309037000c7b647c380063dca38cc7cb0f851be605282788dc319e48b646db866221fa32ac52b0a52283a2dcc52b0a46284a2b9c243278115be8a4851a8acf43b432a887e8a1b0b3ca5b43a78cf621fa17ac61b014e09e2156c11d200d091681e827683eb0cc41978af483db03c425a40cb8bf2168a063c2af148502e640d92ef25a1025e800856880d700fc12d81f5012e1be41224069800604b49b5406781f2355a00fc2352631004e084814c801f52740a64003801e004ca6480028027000c007831d0026000c00786cd21e2220a009c003001e1b3406380b900d2019c009806b0d563ec49ed83d70cc604bc00f81e680d713bc007806b1c2e2222035c003001e3ec436686ab0cc6004c00fc59d23b5004e0098889001e151495140138006003c366801f00261aac035866503c232e2064c5810b7101ae001800f0d9a1aac3328003001e1b3417188d70d7a14dc156405d870a0e9a011c38500b9003e44f882503da0474064888900d621847b887e90fe21e8c38c800f11064a4c5e9815d10f60724097884c801f032c412806b10c2003c001806900ce008c17a836d1252315a17ac003018e47c41be4023913e2094035886103da047406488891ee21fc43dd82f510f6007c00981330a6a1fa43d1852309b612f43b2800f000644b44338d392706150c42d802326c90bd644482f50a8604bc807884c819703244448825113e01ac4308f710fe21c6433d81ed023a031c05c81c103ce062c0c1815d2526032c097887a81974eac83c406b801e000c035806901960dc41b5830a8197032444488250006032c063806900ce0c5c46985591106151463940c98a1a21ec29b80030d9e003c06480b9256e0b0a286c0030d9e07b444f801f0026135c099853b03c2143418b886110ce15ec2a18d388a1b000c00f81ed0026135c09981e118b220920f6c825001e000c034806727b60dc4622406d897e462a00ec2230c323902007d35f001e227c3708003003a07b418b8861104a3dc43f487f10f461eec444849500da019c21283a10db601a40338523254a15a40e08d6e83db1b8444f800f003a222424a80c7017201b40348067104a10941eb93db28a20e840f3811d025e21ec2918fec803b12542f38417003a24e44128889018e02e4034806707ae514434c81e70fe220fc3dd93ad10f500763fb85e700060c5c49886990fe21eec3f487a311122094034806710f614342918883252615a45e9815b1891003e44f80030dc2125400785e726be0fcc2568417113221dc4128611003a0c5c49886990fde1b7c91b88b6803b000c36780c9018e01ac0348067003a0e049ed94510ae615bc08e88f91efe476c441883b19ba2182007d35f00da01a444c800f11060bd42d985430ace3644446400f80da019c7ba87e90f4610941d0800f109a07b436dc3bd10f5003e41284ef000601a403386db03c21c1c18b8c451ade150c4309293025e003c43d46e180da019c9af84270dc24d7c29780030d9e01b403386bf0b3210824c4c6171f0524e6339928d12611b86444935f113e01b40338421084e179c1de887b0a460e8428688831f9e1b849f149318cf62182286c93900da01a426689310a8614343478861111a219ca0788989273000c18b88d29263218469c886692530d14433491f9de239842da8f0691a74fc446948f98006007c00981330db71b3c36d464b8c22192a436c86d05c923ae09791770cd63d42472c13b1311238609791770cd6139a46bc003019202e435f92450701008e06580230c3610c2469c00300d601a418b883b2709233e1b486be91670b7c6224891866639d2439c531236521b633584ea800b02b40c640039166179c002800310da226444688cf10e63cdc19d8d951121233e44f88738bea21ca45bc88d0be621ca459c8b3019201b403585df019618c2459c88d10db21b400188b310e617dc44f48b390da227c9af806d00ce10941dd84270172032c25b88990b5603240348fd9283218cc34692930c4636ca452cf2b1cda16c478d486d904a4a5c33b88990bd21a643f9877b0fd21f2c436885b0446186413a824105de2242436c86d00d2019c157944d103520be3058f8a8f53029c312c61b04f515c630c91b688df23e40f6c52b1f9d001600281ed267a20ba0f6c86d0192031c174834306aa3b7a002c06900ce0f5c00280c7017207b40f28edd030611bc2b89339125115c60028d6908de247c76e811d038221b403580690c4a04ec472830b27d60cec49885710f5247a435a8793127115c64088d75127111be2b8846f05d2031c0e0886d01920d5472f813b210623aa2b8c46f0cf621b405c935f00da019c17a8543224a109c2f386990fce3ddc613446f818e02e40f281ed0a764d7c036806708de0bd4892857108424abc213446f818e02e40f28edd0306062408e81ed0a7607046b4935f10da01ac03488a5061620ec946912b067619cc011869d0fd21fcc3d1877b06be484435a88b309be47a41d088b70a3a146423792c29167088c45948a59d92235c469869d097e1fa43f987a30ef647a426e85290742233c23788a51036238276ec06900ce4f6a72fc069068636126b4c0c70172) (ReplayFast.packedGroup 6 0xc440a392a29957089c11182cf1c8a0c2c18685a129021a4c0da82e308520424232945f195604ca9dbc5e91511359e6b38ad2a75b102c9d693b58676480a9d6c40b22924bc41e08209280e179c92d9379275a4eac90153ad859e179c30c8c531d8a46bc97f866102120c529d5cb0f218e4d9e48c8335066229aa978c40b2292501c2f3925b26f21dbc2d285a91186161c2c4861900d20c0a901cf7b230b43043108d678bd22b32104c40b22921dbc2f39185041207f411d80d126ce165c433935721f90c0e58792028413102c9bc91490ede179c92d912b06060bdc9b383a107820ec418b82090c32314ca8588d70476136605e8d668413179c8a4925b0ede2c3c48c89dd05ca01a410484bd267a4bc426c539d84760a5413a53678816179c8a491850851480e4ee8918a30b102c34b9203230a489c9af8617062e1b447f551858816125491991490bce496c9b3924d26be0e841e0823b2896314c25e91c5273a339418b91890fd21fc43d187bb09b22ac44b6918515f1480e205914924060eec9af949504754e7614a9142a407102c8a485e726ce07f411d80bd01a212dc30b94810b0e480c9ce814721e94e762c3876f10754de69b685e926ef2b142918ab2a6db2b242918ab69ed73dac5284b27983e183c5935367a4b616942c4823b26bf02f406884b6a29317b434b87d48bdb17bc2f68ace88174d7c2f393670782102c7d6840f017a02fc31887fc8817102c9af8ded0ede4d9c1e083b110f6161434885e7084e0f848a485dd26d71a4484e9065001e51ba8a4c6910b0a4d7c9b383c10ede0ec443d9148a6d30cc4520536788164d7c2c286910bce1694214804b1f5a32d48aa85dc9bdb1614348876f0bce0f8c944823500c2219c85d8dec80c301842d2535f8ede4d7c16793672442087c113881b23f94d9e16786970b0a1a443b785e721d64d8e10f9362a4431614348876f0bce4aec1e483b7244248a29afc585059e4992875c5850d22168c95d94070c2e4d249aa450d8d2214343fe935f2511102e2f392250b0a1a4434b876f21d63c5c25b91550ffa007c20585a5059e4d8e1138d92a44b120c24387fc9fcb48947f284b6a6bf08dc31850eb8b0a1a443b785e70962185ca4084530b6e0ed441d810d281243aa9acd15526f14cf65388331148d38ee8b38e3aa657459c2755329898a523a98cc5e726dd1c1608e8704a5ff1dbc2f3886712521682926d24d0a461494550524da49a2ac297dc5890476391297ac40f196a4a22979c39508c54bbe34993d4a14706dc85152eda80e5024095883aa40719a490152c399ca2702953cc711a86056c70a52a5a2664e7c2d451d18786474462752038cc2480a951c83b0b0e223294fc58922cd480e1889203061d4a762c39506a40734c49c741eb817e033c0f54b7fa47a03ac2144afb95f60cc45bf4ae59ae2147a4eec9dd24060ccc19c8ae489171b9c2459292a52f1194185525f83b614d40b3925e8aaf13342ab5085859e4212949c4c70a6253bc946c10b0a394a0e84c8310a49b148c2948aa4a48b02ec9795243898e19b2914c81b126101860308422a4230a74a6a520f80ae0b9284cc2cf05fa42640a651678262459a905c55903721472901c33713b9176e33384f90bb547c60348194a3d7120ca5b51d392c6524453d51b3862e50528c0c54503a13e7e0e383370a563e7a8bbd493296a45be0a38da4a1f7154487d42638c2a098a8b3c12b00612e2e25f8b8a9f3f3e7c320887ea29308d46c9511d82d2548a31fc33f1ef50d8e31f864106c5445e6b88b46a19b042418850c38696034a841c3371ce941e6639916e978f133c3164a11821604ca2dcc5b9178e28425dcc9c90a5a2a4232ac6552a3a2ee2650cca11df941ce24f8d48824b05540925067844200c282acfbb2a06415281ec1b1203e079a7a1c4c50a6e3d0c44550018a5e45aa5e3c5b90a4e2f1a3ebc12f0fae2062282c4cd23b24d944cd850b0a0a0f948254fff814e15040c8432782760b341a283271fd13fd609d929c864f1d741938fe09f9f3fec7fa8762864f150c3b28fcf064d3fd62a18fce9f1b1b447c64fed868a403495687e90a861d948368fcf82c21b9a72fc6cf20e52dd60f0890b1cbe1c1a59ecb2f167a2cbc1a28b749f4748a41274f9d8a4e1a6a7cac4c50c593e4633591da9f17088410d80309dcf06bc0a84d73817e033c0f24c9d993a35cc12d8d7a99df33bc675cee7086e10d46754ee79dce10f46764cef99de3bdc21c8ee89eff47142bf4e0da89a38327b9c33d039e4a0ca6d4f6da6ce40d20fac1f516ea0cd45734f59933650923ebc12f0fad3d0600783149e6f199c33595168faf19ac3eb4ee3933636c276ed4b505c902be07780ae8007000c7a04dad800636b248ac003122936960018da49b27000c6c941178006045a6b8c0031ae1327e0018c9e988f000c6234ec980063ffa736c0031f39397e00191ea9c77000c97d4e1780064a7a6b7c0031fe935a60018f589aaf000c9214d2b80064ca265cc003293d31ce0018fa28b17000c2c5462d800618b262cc003241d0e2e001838a968f000c97f4af58006480a509c0032955283e00194049303000c833493980062602498c003168d24a6001918091f3000c69548d780064db2469c0031c7522de00193b4913f000c9db489980064dda446c00325d9222600193689107))) (q (q (ReplayFast.packedGroup 6 0x19e633c867b16c92d3e5668a63149a29dc85b8a88814318643d4827b01424f325a4c3a3238d07d62f3936f03e92c1e1f480d10471234610f881a8e630f241db803083eb1cc40fa876f0a7e04bc9dc88e109ce132c41d47318bce07d439888d117721cc45a48b070cf62f5c43f4b4994860ce44e44b078e62480a581d29323691cc698c8731160600d42f781f5160e2ce65338a7b12c652f45604b078d9e14dca8048d18b0a2342581c5e726de2c0a398c5ef006a299c6f68a8d0e6229ea581c5ef0bce07d42c288d1161e00d45338ac91556294453d852516711fd61db82d122cd1c162aa8f4289471fd42518c7b0802320a36dd37118de0ffc77745959de20ffc63841f58bce4dbc0fa8a9303ea17bc55b41f58b0a3da42ca8b0703ea29fc5eb80350db6290c52c8a910a5241f236dc697006a1dbc2f38e450acf0c7c44c41f59ed216545eb80350bce4aec2db83a10c2e07d42b3852917522c0c5df8b49216e2e1a2cacf69006a1b6c58385950e0a14ec0f08b7505be44cc4aa818f13363112382ca590cf62a6c5218a9714da148c198947a8b2b2c1c36d8f69006a179c95d85b70742185c959859522da0e3452c8a910bc219ec294869d05ca1c143f445958962093c5488a971bda1652583c0351ed22f5c5218a59139219ec82946db806a3da45a7867b171a1b3c5838bd71fd62f0429486da971b2c1c5eb8bcf0a461b6e36d8b8c9ed300d42f78f69151a29445338ad3216e29ea5c1cb83065e0cd45784b8395fe0cc45c14f698bde48a43678a5114f60cc47b4852915563fae30b8fea9ed300d42f78a670cf6179c7b4887ea45317bc9b685e70bde3da401a922594a2299c53d8b398cf61b6a570cae106622ce27b4c6091ed216da910c9d5067229425b4cc1b176a2da459090b7174d45b675193e100a64f2a5ebd16d17ae183c5835203806a29628c2d315209e4f2a8b6c60b0c262c1250fc52b0a52287a87dc52b0a46273a875c339066e29024fac52b13e942ee1998331138142de1218730a0a70ce4a0e4f9f8b1617723acc759133d39161da948081df09e413a80ef25a5359e919939c9a4b04340994c1f862617a47b54bf1a9f21844a884bef80a201540ca4b278b0a4a241c691fa964b00c449492de94470cd41978a3e86270c4c5934209841217a49fe8ad28413082460f860d17e123461e194808ddf206c27245ed8c423c1a2cac49f1d4912ae05f80a88853090c74943c5a29a415c87d43138c16184c59242199376183c4b942098c1618445f740358bce082401a853704320c4c8a488d110ca0ef48ed86b9099243d41add0130afe12bc4024313841200d410c85850ede179c16791fd09920f142659229107608d41899220843314dc3b788a9098a51748a491db0b0a0edc45b4035895600d433a84290c32185c304866f1956414c2f48a4d154e14a48b686d7066229da01ac4290ede00d42ca888c806b12ac214918508f2186430b85ed059e501c1728e591a4a0b0476b920306b638d496b90131a2e324c01f825d006a1bbc10c4429895619d410484291956391433a81419ace46141139149043e4bfc111876f0a5e355c8b58d250d3a1fa43e58a230bd23e7c4e881410a864732511cacf1ed605045118543287539168a4876f0bce496c2d494071ace4ff41e08d2511ae1a743f490830a1b27542f489d08957391416782090d2e1ae435e850d095647f43b786910bce0c4c11a8d570b0a1dbc79e8d92a0a719bc5288ab715822aac29486e10dae0cc453d450d8bce1614348876f21d6223428692250aee123c85d4e458b0a1a44167876f0bce4d8c2db4ded9bda17bc5218a9b048629b26f6d05314a112ae34885e707c637b43fe9289095642da655cab30bd22ada426d1d521821b1a32fc37d0af621342bf440ba29a154c21843138b0a1a4494485dd07c24daa185caa10a5a2732181c52913950826205914906060ef49ea82270ede087c40d820905be13a2104c40b22920c0c1de93d5044e10a41048fad01ee433c7e38479282a0c2c7448e191c164302185c76f0bce4bb41c086b9279d0c0e181830b08164de4655430b88160c0c3b791490412012c65a82cf0446087c7228fad1f8e433c07b830b0762226443383bb26f24d9a185c0bf0176179c20f83f1005a4bfc18986b90702440a181c40b0412452497883c1280e41847d680f50bce452492d937924064eac11dc61926a5082620591490ede179c10483bd27aa088c10f8227103608ec18b82df0cbe36b47a88521060508ee8038209081645241de93d50446179c10f876f044e4f8c9d69415059e04ac97f86b90476102c23c866f08524ed41854d25a76e2a32185cb0f06160c4c23280bb019e42a41be84b71d1227747058ac915822fac692423b8412102c8a483bd27aa087c3b7822727c604ac97f94150446179c9d680b108f248c411d938f13564d7c88f8423072a10a47448cef1c162aaa9f1d1a702564a8a9eac76f0bce1694461929f8b0e4a7a9d6d4810cbe4bee33086690cce3814084814d019a06ec97d442992be17a44b1420988164eb410f822304124de48a4876f195610a41d883bb10ce22649b3d367276a0c2a9b3c10928120c0a655c40b1ace088c18b9203218e183c9b34429844e087c2f38cab1c8a10a421290f5090600b42c392ff29021ae47f29103096d3916167876f0d26) (ReplayFast.packedGroup 6 0x67c2b04e179226385a695c9131a55032634180c89133226463d4aef80ae444a502d42127be053a4f3c9e706720cc450249e795de0ccc4f34a2b94562be41988b7894570cd41978aea944b28948f48a2a9ee3151425d4afd9ed22bf41988b809ed30cd41978aee9ecf3d9c57e833914153d9e19a833713cd371e6e38b810666282a7a8cb9d065e2ec2777c32f0a1a2cca6f6c6631e6d371e19b832f140937060e390b490331a3c3348819111136b62588dd29957453482b8eee89174a4c21880cf23ae122a60fc68f07c6301e2629326974319b41c984e127c12c760fa91da962f1314445945d025618b2570c3431af128c65d88b61180e2c5c85b8b9c92e70b7c6d648eb82ae36c240cc3e50bc91f5e91f84cd0c590ece5fe8527144907e604e834303f23d9c4f38d7912e106a633583b305a2459c0d488888f5f0abc8454423867e36521dfc34529b507e63d7863d1ef107d61df83af22ce206c40c413989ca13b42649166813b07d409c809d03f218642f382230b4616a433483a1077a46bc08e87d71462108c65547d7806a17a45318ab3084719ec2b341f9a632027609c809d20460cc453d809d0272408c19885e914ed027660f803503ea3cf47ba88eb02721dbc2f386971b8207e4367809d0cea431434e92bb05ca1fa41d0811d0eca159c3eb8b6083f3370401a8c1f03ea3cf47ba88eb0272179c2118ae10cf607e410f92bb05ca0e8408e8567162e0cc45ce41f9806a04e4570867b0d3a1fa43b2816d0b0a23ac1ac81f50ede179c5538d9303f21f5c5d0833112e652f458e4ba1a3022e826e0cc1f244204e260fc03503ea3cf47ba88eb02721dbc2f386971b82307c367809d218a19d495d82e5074204742b3933c983f00d40fa8f3d1eea23ac09c86b50bce108c99e8a551ee21fa43d18c1f043e4aec97b82e4983f04e40fa8dc1006a29546e38f710fce3ddc79e8f750b0a1dbc2f38aa71b2607e460f8331297a292260fca79183e29ca6e3c94d0662254252aca55066228f26e0c42f027136ee2128a1ba212107a4e6c9cd0672291a217d0bb138a0ce451f44239e7a3c5c2c2876f0bce0ef49dd93d50d721af410f881b1b5a459c16f83dd073e10bc7f28423219e51da475c0350bce1a5c18f801d0272288c9b48a6a8c7318e4a8d47e383c214ec9e5810b0321159e35a8dc68a4b1a3c7774271943619b20a0c4bf0fc61fa209cc0350282159c2f48a630bce00d40fa8567028217a4475813911a23c5c52e8a5b0a520b247b44139806a05042b385e914c600d4138814103ea3c5c29285670bd223ac33786d714c2253c52d81391b8207242a189c30dc2297c1f1868f198d09c60fa83bd0ace17a44758141006a1dbc337827114c2270c531894f03923c5c09c8a5a983f18848a7450d8c423de20a0c14103ea14342f383bd25761dbc79e821f1036414a5ffc21f17710e9e05d925e828307d42868f17028249340fa85670bd223ac1d34aa797524af482e450d8ace17a40fa88eb02822b1433d876f21ca21fc1de852704e21432475c60b159a3c5c5ff4209933637b20a0c20903ea0504468c76f077a21948ed93d50256132441d41418cf6159c0fa85e7074e050478b82c911d62abc468895891d714a44ab8aa311a352f49d941418bd207d42f38cab12be14a4553925b0c2e05023ebcc07162e52ec5ce45678ede307c2b381f5077a09c609788eb1ea2089c468409d8a7e04bc3eb88e11b761b3c0f093cb230a1afc04e82709ddf1544663447f88fe153a5f3cbe709bd0b2682e83e31dde4554992426b84d60b222b3c67503ea159c78b820910fe2aac2948ab697cf137429484bf17cd159e6558a310cf608242b390e5a6f221fa2b3ca310cf6307c0fa80350ede179c34b820910fe14a455583bb2902496c30b85871f06159a862c53b22d6087c79e936f1e2e167c87290c4a1f704643e1883aa1cb078416f945300d2465414b82c301ea0f7407e8422a18b07848b080ad04de02f405d835724c11f0e01783970f8541f629c90e4983f307c0fa83bd27aa087c113876f1036179c829c3bd09d246442c39166983f08240fa8675183e143478b8a1f10fd307e33a8209183e50746554c1f841207d478b8a1f123108260fa85e720a6082460f822324b5414e78b936f161d154e3fb91cf098e154c58183af08613f8e9738a469eeb1dbc2f38f429ed319bc36b87eb1eea21fc33d8a5e9e7b089c79e4f438bc20f744444bdf8a52250a57dc61723a1287657d8a250a52287257dc52b0a5a2f7a50fca1f15f53bbe82e8ba9054641aa5ffc60b27fd28c601a8a66944f28c4513852717fd28c6291852b14612f8678a8c771e52392c67e8f1f007216b48624afb97c214b451344678cd61994391846695db2bec19a832f15d934be1668d2e8cf319dc33c49cb939618344e94edd899a476428b91591bdb415c2854b5daa4206dc5aad1d705c52d4e2948b3e8a4b14945aa852916b91496292852316a5331e2ab84cd239a46aa641c66b268131ee17082e7025a22225e0c06905c927d6034888905c527ce4fa8b5d0a4e27ca0d0c1a1154a149c4e54bbf89c21b625dcc2d11db927c696487c286170c2c5a9852d13e50c2e295852913e10c0e185852b06052ea63478cc6971b2aa429689d296ff43ec7f18ab0905720ac5bf41f583ea45225c3c3c711ad2d964e8852d154d)) (q (ReplayFast.packedGroup 6 0x3bd473185b11e1536b66109162874712741d18d489b5331c41fc8ef09aef12fc7fe918a97572a2c5d58ad49aab166c2cc8f9105c12eae5d58ad2982726ec366831d200643c45028b732636304a5d5cbab0d9a0c747d894c921e21aac33186650d120b8c23c8f071012313c0104ce79f7a3b4a627c59d189e44cc6d64c9b9dfe31bc2028ee897634a441118aef95de0b9a5d5c6cd063a24847d894c90d56199434482e308f23c1c5cd80211b5d2e6e18e86cd0d56198c7d88537255e476a010c055026600b41f68ef124c631c42ce8020881312742044b93870235dc1be4b818f461edc5f9440987460f4c2044b6f8a56182c58d4b618a6a4ada5acc92910f6499a585c9e30a5a2c2a2c5d1ff0b1624c25aac7a905ea0a4ca234b1b99ce1a6a582c6210c522dba518c551229a13345184a2f961a2c5458d92c116090ece1d985230a5628ba112c2230c360b94112866921490896111891305ca35a4334822496a7454c5aa4b41a222533ca824aa78be62a9a578c52f0aa23b72104d339229a15441044a31a0ae3ce2505d3b910da0f244414565817a09421a0c5652332355209ec341027a0bca500c6211b3125ae1ca8420925b086c6b448cd9c2e244c11190b7235e4ee41e488889123185c1728107076a2222306ce45107621da2b3c617020e5162292c91304460cb48d7866905a2219c175450d8a6e22a210cc60f0c1a25aa103c60b043107e611183bd216d01be0378a6500de2584037850d0a4a3d9c0fc82068a4b01bc2868525013a19ec34c87f30ef637044e945258a1a027433d86990fd21e8c0378697063e282c6e38b810a4a2ebc295812109be0e849484525813a3fb20d4c1a905c5143603782070a1a3da404e867b0d321fcc3bd8a4f15a629e415793d08a1b081c04e867b0d321fcc3bd87e90f461d940378697063e1864489883f0446534c9488899215e04741d083b517362e4c29484de840f2a2c037c20700de0274286806f14ad14365338a3d055e308a103c697063e143411194d32522244c103450d80de1a5c18f809d0a1a40343f487a3107e244ca699291113204741d083b50a4a1ac426f8bf08a4b4a441d0900d0fd2149452d85670a52365419f8b328acf1e8c33784df1dde1ef2292c2230cea2d845ac8567193514360378697063e0274466900d0fd21e8c41f94d3252222645a0811d07420ed45a984de80df01bc4a9850d12c501be496850d125a182c037809d0cf61a643f48525112219ec34c87e90cde271c8758a0107861fda496ca8d00de149404e867b0d321fcc3bd89d514a2071c92545ed8b0a2352292c06f0d2e0c7c2f686970a4917b611194d315de4a42292c9130446534c94887f505c1081e170805711120edc889406f840e14340378952840f258c037c2070a1a01ba19ec13b149101be103809d0cf61a643f48765067a29440378a7a867b081c19e8da9013a19ec34c87f30ef61fa43d187650d2e0c7c30c89130446534c948889905c242bc08e83a1076a19944968b9c840f027419e867b0d322a343f786df0f8e1a5c18f8871113200b400d8a31040e01ec2f683e50a4917b653f85f9151231d42c0861f202e1912103c20708f217b2518c697063e053c98d8a84925b32ac5f3433d9b5228c404e8bab067a0b0433d8697063e288ca3d8521249a390c44c802d076a3914496882515e217e45a7c68f1d692bc62c38697040e0f6c5a793c30856207a496c697063e2bc4496433d97060cf25d5c6970cf61a643f9877b0fd21d9418f86191226088c948832d11320b84857838d072219949938af114e528c66d4809d0cf62eac5188bb09d6b0f949934bb5a266498c9aa42078be62ea455382071767087c9874bb1950e2a0c5208a6b06623de25d5c67b0d321fa43d18697063e2ec43058bab1226088c948889905c20e348b64bab8cf61a5c18f8af117562ecc11185671ef12ec65d88bb529a64a4429192f680cf1ea403382f49b531a5c18f883e925b36a475a483f907e24b41db88989123271c5358891150528064e38a01150142ee1978950a07f0edc4444bad866e35e25b4d4f104e92bfe293884495e31a5c18f931b217647e4a10938922792b8619f903e83f3027433d86990fe61dec3f786df03f202744dd8ae1147128c6307860b15fd0cf633d809d16d228c47bc860f04320cf45784af995f22ec45d693ef16f145b63328c82a2c711e47834ae9865e0cd45744af795ee0cc45bb4f658c3e3d924d2d2c10276269c06489a4a18b244c30c90c48acf0b9c948811d0742159a862c5a30cd24312892c14f02a200ac0668250a213447c42d4bdf8a562f7a0d7cdb102a2508424481af21cb3564648815b1c65431696c88d6800b05448fc9421017606bc00250bba6360544a1081af254d0cf619e926c917f183ca3c4579917e2c3c06d929f0af142de92c8d2b05d619a4a584e3b922618649e78c530b520f2471d508b87a63bca7b9c5852539176e34785da99730cbc7b9419d81ba06720cfc0271971039e073819e90ef391443b505d8be64172382d3290e092ea62f98ba8803f163400f48e18a7e2382114c5f7045137a62998de8a0a703ec8925023805a4dea722c5871c89173e04285ce9fcb09ec84482789e93148c7a442f18a5a0bc2673c64d19cd3de6291869a9eeb0b3ca4944c38be2130a3a4c3fd22c515862668748833f) (q (ReplayFast.packedGroup 6 0x1e941b68b92934b02742178303134a299c52e8b6f138526a62588dc30c19269633d8b0f131f02744c5c42f0d35261650282cf1b8125fe7de8ce707d217ea4bdc2cf0d220c341a582cf0d224a0a4b9c0f9214e079a4a2c2e10cca19ac173858522262ec400a801b00ae441c94785670d72236c1c0837b1cda5192472c5c710db44ec10194b690872f345e48d7717a11dfe111914311b603444c48fa48e8b0a943a246db86d62e4a36acc5d192617f464444a389461b522e9c05700b20b9a275cc8b18ca347c64944558d9e0dc422a80db890a15ea03cc0210efe01e429b80db062e251436d8843130a25cc275925910da053c16d88e50286120c2e948e59e7e23922e9d4b70ba625fa275c53712e60c5c16f897b09d6132c0a7898711c90c8e18b8322930f199c33189f0930b210c24a83170742261492c814f078638ec4b28ac313ae29a45298aad027630a46a448e592ca2b0c53488e50276368a4c2c5370b3e45aa472cac307a62b42421c4c91085236e07e91468db700843bf80790a6e036c4a2831711b61b6c4b986d512f64964436814f0daa3ed429b86cf11ca15fa4bfc96515ae2b0c534813b0c4236d2472c1dd0ff2118c4b28ac314d22394556497b85be13aca7486630cce0fb41f491fb01a2212a4b9c76f27aa087c11389728db71b3c36d8537058a25169319133273e21b246dc0db0bf201e426485fb0b8e14dc36786bf0b3621b416d94b7091e4682264c5370b3245aa06dc0790a6e036c46d91072882132427248db92ce236c0a186cf0a6e1afc2cf83b707920b848958d211111236e36785371aaa1afa06dc96700f21b3c06d83cf0db61ee664d87b9080e100463547b998ea100c77646db871a0fa424790f681b701e4367853712ce1afc2fc8989256e16642cd87b905c244ac1738fb50b860b44502824f0262036c0588ceb17d226a458888db16b50f3e36d83ce91b704ec64e47b991b632043dc8c6e8b8b171c1c683c90b3a0fa492c8491018a0b6c5df4491862e0c8c44140db9e023bdc2fe8e8c80f301e418b893f15ae0fdc06d85c5058a25ec24891f50ba625124bdcafb12f5171657d84b081b72b5c1fb860b0bce161406d84b11ec625ec645861d22aa42742e085c503ce003c73c930d29a238ac6d582ed02b225fa06dd44f01b525ee2588f630c423d5a1fbcc2108f217e42148f6080f336b403c8f0512ce31c41fb8ef10b863c1c3108ad692cf498c89982e687ef0ff41fc8efd1dd60f0c258407987ee3bc44b38c711f2e3bf42008eeb071a013403c4967880e101477e94411dd50fde1ff83fb07ee31c477e80771dd525161c694b705b649e249fd26322664e7c172866b09d1202631c8f611daa18f47aa47c781a21e9a3bfc6cd063a2e6c3bf86ab0d1211e47838809179e267c50a8bcb03922f5460747a7817e3ef468e477f8d9a0c74a6486ab1f62198c62743cf98ea3bfc1fe8ef283c7459c17140218042078c1e78a9e8ae726845e68a0526362d421e7c02103c60f3c3bf857312ca2ae4561860b0f4e275c2f38b8b26de52fa39dc6cf02a242540de80cd0176033c0ee837f0afa1cec16147a79312275c5568f89235a28022b9c3170bf22ae42b989648eff0f3c305802103c636b44c485850c421dfc3d2d4091eea1a44086477f944230cc5028d870efe29a409d8ac28eff252c4bf946d131d1c666528d9b1b3e1dfc6d54573885206bc561813b0f4e27da214c5eb15a110266d48eea879f008456b81e38d9e0c7415981e3079e0c7423c8c0a874726545a5813b1789078e18e8fb10d9e0c7415983cf0d9e1c642f3831d2006281423c8bff17622e4c12781e313120e8c2048a5f0ae60cec1bd82c301a2446c31083451e0212745c74409881204ec3d389ed13b2188421444098c4236321d1c6710c162f7c1d18409128a51d44c3440997be1e9420443a38ce224fc4bd83a312cd1e961a287a48e330c748018a050d9e0acc50b8bb112b22abc09d87188ae729cc21782cd0c162af42b98a488f4f3e243d387c70192298a3d2c7a5127510264c2840913151e9619982cd129a090c1928d7b0ece1e943e289a48e332d7c5998add01921c649f745738b02187c2b943cf958227548018ab712c63e2409087a10f561d6c38d83cf03824c2c19d90031362258a50bc479180a36324d8ca7b29b6299a1e7c15d0276299a010c021063a2b5c55c8ac3159625944eb860b136100865c0860b00420f3c5e68a1717922f444d089b18c422e2c0908d12879f2e04010860b13623b7c1e7837d06f21aec3108f07213a0a6485690690add0f3e7de87fb1da63bf47b184a1136e28cc6008c0d17160ce478185331646455484e861b079d26c64d88e1506d60dbc60b49b1867628a43108f0726b241942488efd1de212841fa8c01136219fc8ea93ed1015305e1c08fbd20ca385c65040218d9a1aaca638fb10cca1a2417184790042302e4048f069703390c60e89bf1476305c6058b811f11390e36686ab298e3ec4332868905c611e40108bd51e0d26c64d88c0d039228b270cc2431631385e7d28ed30701371e2f2946520f619ac1704c819dca0fd46354bab81a241620dfc1bf190245125b6ca8b16da2eaa6e0c2e105c601547d54c138ba20c42607c5451c321fec7844b6d95aa0c7436690f1221e304c8018a0508f2361c783862313722db409d8c0e9b5f) (ReplayFast.packedGroup 6 0x4741658a25020e159c3048a2f034f0ce442240ed804653242fc858517720bac076898927ca0b9433281a681db008ca6486190bf21614175802106b22db41468bb9280e40343f487f10f461eec16582e5044a0b4c15e814f01da31141b6899c85970ecc1d0811d09be28944d68bf917e62ff20dfc023299217e4a03802115de0b9c5d88945020e444c00d8a9b0bf60fa406880bf17560b0c4d5402380420d6401192d5051a30f46488f05062e0b7c5b68d59016226ec4a389af135a14ac37094d9044625c2011c0230b364002011c02106b206fc01192d515360a34648874507423c1416f8b6d1ab202c44a389af08de26b2146c09d15a907660588d58804700848019409059e0c5c7ba810f23fa077401141bf804206fc2fc8bff044e167454d828d05b20764673897f0bf600b447241d9804206fc11183b30bf216440ec8359051a2db42f382df0b3a166c11382cb05d90db64d789ad09e626ca176c9e710890b2e58782cb188a054405d951f015248ba165c9bb0c2625c2146c021037e088c2fc859103b22a6c2f3898513ce0a349ed89bd137626bc4d689b312fa25c434386131ef10a362fc859103b2167411381331a4a00b42e3897f0bf61dfc4d8837883b30c5c3d241bf863a1b3480286ab0cc6199417180550266042c5d8802d17263ef43fd94a30a3d008e61283f717b10086011926f0042259c931913300f64e7c1e6807d062e0b945dc8017017a02ec07980f501ee1224165825102d604141398ce513ca278c4ec89e9127a12fc09d86ff0e3105e61e584b1071a0b12058c157035d008e5ff8021013a06fc64883590162501c72b802315de05e44c493e505ca199433481a70b46093c35e8ea90ade084c1b88ed482f302c4010809d037e2ffca03802315de11ac127828d0caa3aa2011ce570b4a4aec79d823d08f253947408f611e96050c01140b197fe008404e81bf1922089c11181790b2e167c0ec82ed0e7626246d891c127ca0f2c0588f4f1ab20e3468a815706da3d54162843713250db68b586cf11b650f47d0836d06fd0bb633a809d0d321fa43f587a305da3aa432a85b885db0a6c892824b1f963a046d8829303ce3c9c176938a8cab19541628fb51e9e17f41c691f51ec1195659493591e9e0c2e2fe8f6083b306fc010809d062e1e941278479263a3aa47b08bd50bfa0b145948f4e82f3088c1138021013a06fc6488359061619d436e873b0ab626246d88b0f016234540ec86551e0a1a6c16f8d5902ae05e44a041d99e7632440a184031f6a3d547a79107090610e401684b5026603ec6ac8e33188a076236ec0210cea088c04e81bf0d321fa43f587a30e8a16e62dc8bd70db91d1679d8c910286100c7aa84b11c8a441a185c1bf00420274a0482cf026600b408791fd06151176016801b02650c2e23c83ed1ec2050c5ea41dd813a3c120d3c2eb0c32069c8b541bf804206fc18b845d13121b3c0ee8bff0ab2093c185859924190c2e587809d0d2e19d434c87ef0dbe1fa408386bd0ade0dc4a338ce5131e1ad432a8a1f06162c2c73a8a011a9a27f22b7c6cf0afe15ec46d943d090a51141bf45598c32400222ec1bf00421a5c2fc81dd08ba02743a28559161e15ba3a2c697020e159c304856f943210bc4224559813a1a5c80687e90f460e841918317078e224408e85590d62137c4104559a01a0e843378559144e27cc6a689fe8ab31fa43d187eb09be1562138c11d05b609c22acc9cd0dad11762c2846b05d5069e15e805308ba069ca3e9135017a2da2235c61908d644b411d827523862ffc12880cd01a215642b7446b8c320c8c5ff82bd00a611740d391c31f9a02ec922816b15c907760df831700421a5c2fc8bff05be16742cd8227044607744c4916b0e7602c4290846b1f4219d404e86990fd21e8c3f58b0f0cde093c36e85fb1f6a170c36a8d3d0dae27343a28d0312851d16868833912d11b7633786d7190e27344fd8b891f12260a235c021037e0b7c18b81dd0e7631141118989161e1b3c04e890312c50db65d58357017a52920eec021044616740df82d90d2e17e40ee8fbd19ce081c14641dd8042088c113859d037e0b6419186970bf216145ff81dd0d2e17e414685fb0b8e364a146c09d201a1fa433785b917ae10bc3de42078bf6171ca5b41dd84460b7c18b8021013a547c0a88c450cea081c4ac842f1ef225720dfc0210d2e17e42c28bff013a26145d887a5049e06fc17082e72226251433582d30036015c02781070ace1af40ee86dd26fa46820eec6b90c120b8433281dd19ca0e044bf8a4283bb25cc15483d706fa0a5c3d383e91b8e17ec30e8b4d1afa267a0dfc02117621a5c2fc85850f4a26142ce859b037e0a347d0898903ba519c5a9846b023a2692146c1bf06da00841138bff0d2e17e42c287a5130a339c7de87450ff6079c11c8631051a04cc692914b005a043c2e394a30fbd079e05e81e68e8b06fc01086970bf216143d2903c837f0db401082270b3a2ec434b85f90b0a1e944c283d707020de435d86cf203a2d743a281bf1362375c4f682e3020a199405885e51f6a4d424f6d34f026526c65d5951f203e12e21b6c0210b3616745d886970bf2161404e90450efe40041b6446ba7b648d46eb436d92e60db20f3c0cd03cd0db64c283d71bae0db41be86bb08d619d450c82190d360ce4199896886db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd647018e0d024603fc8e18457030e1d540cc8207042e0a6c2e5941f04fe08b412c824704260ff4750424798ba1b546308255048d08b664582131d49085e331846d25021bf42f242079f6e08b2091c03f04ba1ce486940ff994a530c6604071800a16640109411266605b41ac858300420c5ca0880051f9a053c2cc9333096216742fc816d06b203fc1ba837300e2311401c4071a5663f342d5812d05b644d447285c90b820a3403881f3042d03fe0108005013f166494a403986b2192c6458dab1ca6354c01c80ff02461c2c38687330dda417c80d8e2b06e23b32002c0212532027c0029409062e04a45ba89a905da0dbc2d094810d722ef4103436f8b0a4bea103c005280e088c04f802125320c5c5ba9409025226a41768bd7023a16ec4214005813e00840028b75140a348444c802d1c8a26a417681dd03a307444d04005813e0084191834b05be00142a081a58c1a439c0b4818e800b008404f832306960b7c1138223034a081c98b8955000a07660ec809d03a10d2e2d288c30b12161c0344207864612c43838485096a03c49e587e3025a0b7c6b741a580420bb40a18f3f220e4dbc95d802d1c8a517c16f93cb1351027e01085e7013e0694a0394091db20b3c18b8223043e166c09485f912f623942fd834b040e11940a690a9286d081e3488317210a0cec1b7820686970c5ca04802123ee1afc19d834b2132062c103c3d70e3226820d2c021013e0694690889907461ae49c08206874700848508207840e0e8a200cc711dfa391c7478cf11cc2096c10a43a380424a6404f9317177a069450285e71dd631c46c385731dfa25541d18157169a1a641eb93db0fd24b5c3d18cf123d210f45dd4207834a027c6e941a580424a6404f931702da0d640d286b90d760dd40838223044e0b6416f9063031e266c622820728363ed42fd8400840f17e40568955017e081a0d2c0212142008494c809f262e05b41ac81a50b0701e454a856f8a8a2a5a0e8cbcd16a20744a6f41a58bf216141918021013e4c5c0b683590bf63ed42e185cb0b8e069495b86bf0b3611b4172866b05a63e8c0a7856f03b60d9c1b881df054e034c24785168adf31143258f35191636ac6a98e2b00864242236c129025a0b6ca5b886d01a2093410741a58bf217ec2e580e10b8e170c2c285ab0d7a041c1118227043e0b6400294b710da19b412780d1017e033c236848f02320b0c05683570f12069467185831d4d027e010809f0a761b3c5ba831713124adc1cfc53b03c215ba04fc02109621504920809f280e502476c81290bf2355c5a3409f813e0e7a200c9a1132a26648c08996873f008425886170a8216e4920928f113216443bf89b108020de4234839f0312358204fc0210962150430b86bf0b720dd408385f90b22087c16f906328e6027c25c8fa701a2121c11c85e50cc6145a2ddc0351e0916e62588fb5090611a404f84b8880310b425842ed85da16e42008403192116e664584051ea907465ed8bc3093e2f4203cca9f152a2a5c0e88a928043008449f8078892302fc1e841e3a2fa179203cc4910b7201e401081e30dde0c7462983c3099213ae04e8a9e89932f5c0d344918b7201e40f1831d0042179c2648a9f13922a544aa8f71152d069e5488a43153e272429681a680f31bbc10f8078867b3c9ca60938a80f316e42488fdf09d600840f186ef062e00ac0a78c530786236c03c8d151daa395c6d8825d0679124637782d10b7200840f1802f0032124427582c5263a163427085d9041e0fa40688c53049913ae01081e30dde00bc00c84910b72138c270831d0bf216641e184c90b8a12c4116c5ab05a207c4015801906460d6414686d90b7644b42e48071042f08b439f87410e6e1d5c10b803909d508b693e822d05023b5a377c02103c61bbca2786fe83b312c40ec87459eaa1cc64cf8993093e266237fc02103c60c8c92c873080f3027403c46ef83c60c8c01086ff24b21bbc39dc8c3026235ba377c0210dfe078c191831d020e1af450581310ddd1c664ce8d95133d1bfe0f1802105be21ca03cc35900f22db2370c81b09d11b7625887b88c97192c4da849d1345128e23c84a328061f547854655a08a41ba0f1c02103c60b8417394071a421fd40f1802105c219ac27286bd2379078e01085b900b2087c1db8db71112078a325c49b0942269a2dcc7f7004113ce29e846889131b34159446f88d625921fbc10507ee2502235c951110a253a1fbc9491296250c24e864a83b30764648426393922a4c5218a910ce2098a1d9c61321a10e0618e86cd07010cf651e833d12990db67198c9102b236c2176cf3b1e6a101c63f42cba0fe48141bf42bb80ae34920a0c141149e1604526428d98aa394c1fe8e508283294c5248a3f147a291c337867902821a620dfcfa1208506be6578ecc81c3038462d40ed8cda161c76440e19cde100c73c407198b639cc1fe8e788047038415d905100e10086010802324c644cc9cf88c28043008c937802112ce498c899939f00fa0c741728bb9020e02f405d80f301ea094430c9153234502c633c869a804700841ac80232992501c14680ed19222db44b08a65157e06bc0ac80b119b903b6010802329920a341ac81bf06462db407682cb1312287458782ec85970ecc16589e7108a18245878107078e2242165d00d0fe21eec3f487a30766) (ReplayFast.packedGroup 6 0x1ac01181a586e63faa0b8cf4f06163aa2065d1af044619a47624079852a1c8a035c07900460c8c18e800502e2032c03582d9044e087c111822d034a0e340bbd0bd07d501ae065817100f2008c1b2837106460c7418b800506b205dc35e85930c3248f40d382e50cd6199416982d11906074c82b943900d6041404e89d6834f0b6c9f285ed076e21048b3820f05260b0c05f83eb034b0b140ee40cb82e201e40118317000a032c35e81770446236a0bbc5a30b6e069a0b8c07902e20bb40028323062e05bc16c821f044e08b416f802306e20c7413e4171800a0c5c03c816f0446236c011416f8b4a4aec0d3406b80d637fc7198c7d1ab1032e22a84b080f30c8c18e800500f20b6410440af8d1e19b42de932680f30c8c18e800500f20b9416880cb00460dcc18b837100f20b9416882cb0cd2199419185e7063a00146418cbd0bf2170c40c80af0b32014c89682bd0cca320c16982a920ae2c3c0b7857d2216143c62283f682df1484335816f12aa31144cd91230a3d05be0d280b502ee266c0b78df8815f0bac057805a80f3001418e82db062e17e4266807880d7313463b8c8b1882317462a8c511c5205c40354177885e074203cc68f1f8a52a2011c21700460dd47f540238426085c03c82df05b20c8c18e8317000a0d64113821f0446185c2608e45131208b441e8023229205dc3ea83ff072210a4a4184ab07d510a67138d4f02b625921c8c4c1229205dc3ea8407085211944cd839088cb4524622896488533914229913102861f520bbcc4312ca2ae409089d68047324476a8d591c663a0401b815b0502008c4ae894d12ca24ec309817715fd0e8e4af896312a22594a07894e8723354c7158ecd21e637e21b7c2c521fe0bb2006ced51bfe3aa47938d59001a3452146ca9f15322a4454e842f266d09fe2148ad684b3258c4b28f1312bd085e10b8af10009085e03c82d906460c740028213042e09647de87ff044e087c111822d04fe077212cc31d042e084c03c82df04b2089c258827d04ff05e4176427d8faa43944aa425980f20b641918005044e091e10f822d8b0a081a10bd44f00f1084e03c82d906460c740028209844e087c2c885f9040f1ba45e3803083bb2a7c8a484c883a321144eb407980f226240e841d9a7f64ce20e8c079000a0c5c104407986460c7400280792a2a2ee4065c6170ace0ed41e3888900620b940848f730dd2032a0d3c6670cd219842c38f7305ca3db4a544123819e40d207fc38b141502d605a849b09422aaa05acac9093a2a9203cc07905ca0b44169831d062e001407f8a19016a079c7de90e32826150c0d9885b0476092c6728a3d149629145298123148502d60028317063a01e417282d301fe28640cc82d10cca320c334832306fe1ae42d185a70bce4d84029827b016a31140d28954816b052c4cd80cd049602d20d2d413188a150c4b2895d0c9645720ccc3672062504c622854312ca253c4ab895d12aa048e33d92b881ff01e48da40b5820a4b0a03cc12300f23ef43ff92d703ce02d45dc93e50476092c6728a471496291499a8a42816b048c03c8fbd0ffe4b5c16d8323063a00142629259026224a411d8159076e03fc31683eb0c12166416280b481ff001419182db063a03fa0acc4e50d7a169a091c2db06460c7400286b901ff03fc9f281070b5103fe2629259026218b42fc89290b4501e61bf807927ca1e4400280ff1ee6169207fc31d0f220b6c0028f730bf21a3c266866c80f30dfc18b807920424b4a03cc13124b20014262837f0f220b6c191831d06b218b42fc84790962487403c40b58faa069a03cc0791012452456b4079992236c47198d151bfe05646e54005800a0084931807d24de077c93f40058042001418e8fb12992166c29a91dc80e336ac9048c48800b008400280790a8201c45ba83b524822262038c0b505be0c8c01080790a8201c40d240b5804201e42a08071016a2dd41738129248221da05ac021000a01c403c83230c2e2e1a03cc071000a0084a088fcd256601e402c8223141e167c1e5919f266600a42588179024603fc5a380b503320f5c3ac874483330534854940c816b502405a802081ff048c0108005282201c403c80590b3e4ccc0bc8fcd029e077407f412380420014a08807100f201642cf933302f212c47e6831705be25540a781d881ff12c40e84079804201c48629407073e008400294111f9a501c0a7807102da0d6425880ff263a0b143ea8db11e9601e42788a9481ff00840029411280e4acc038835901fe0b9433285e1164e0e3458340ffa82205b409681790b0501c6002802100e22dd407f85410b3a0ed49208c7a81ff01c40108b75096203fc4aa864b1df903fe0388021000a167417385d328220f2c1c88fcd2566234ca03814f07ae02d60c581830a3901c6002802102da0d64a0885992666160c01080050b32504499980710a82233c2ce912d0f520c8c1da83c7112201a418b942121420dd4444858f0bf2179c1ac80ff0246081c10991c3030e066410b829b0b9609f4146827f048e08b44b280b508d5091e6328ecd07fa3b1a109c541189614540c841238f52413ca2084452a3e4ebc9a184bd0cc6048c14d8ce512de25b47a489748247179430e846e81ff00842cc8541119e167489687a906460ed403481f1062e50848508375078e22242c7941102da)) (q (ReplayFast.packedGroup 6 0xdac16180fd02ee262412393e502dd05de36785370cbd01ae00e86cf004601ac002416f924217e4a8284a30e4204ca076c0ed00460b9c00e86cf256e2ec427190b681db008c00e86cf000a03b4091c37b16ba4ce2076c023003a1b3c36d8023003a001417386cf00d70df48a5933880a714dc035401d80460014091800500a63b64a049407003a008c34982cf01da37047b98d2481db131409588c901d902d63b7808f101205c449a405b991a52fc504405382de016c00e80231a4205dc82581a7016a0b9c171805308c601446f48888834f412c2418f9b034d02d601180b5209606a41c683eb0c2e088c05f83d10d761f1a0d4c0550046118c11193510ca9069e70b84b90d721aec078846882ef34840b78023000a0f940bb82e705c60b4c41d40b580460014170866b0cca02d20bbc16f003a008c00281a70d1e05da0d3c02305c2014c2b3417785ba2094076866d02123dca0b7c023000a05bc8b682e282df34840d3816f0bf20074011860d044604240bc82c519ce06a41eb817682f317e40bc41a9a17a3e920d3c00500b6008c0d482e305c20154a5a81a6835300143478c82834f1a3c63994a880b700740118d210352007402d8d210bf204ac306417786f20cec12c416f800a008c8b682e080b70014a8a816f09810076002801d0d260b3c76c94090046016c89d8177034e4e346928dc11f65069e0028023003a502476c805b02ee1a4c1678d251b82304a0bbc2cf24ce04ac92b405b803a3b64a048023000a016c00e9407000a50240958db72545016e099802500b500760118005003a048e36690f0816b444c00d938d07d6048c28340af84b62cb203ccbeb24421a6a00ec0af0552008c05a8079003a0b9c17182111a4205dc029822304c617e436e417784220aa411181d104c500760578079016a008c00e8055034e04cc5d8802d02ed069e2fc84b127ca128a0bcc7d51e0900762fc84b100460b846908669003a16940ee85d326c20f3a03cc023000a1a3c03c82e705c619ac16982d1034d01e605780050b0a01e402a82dd043e088c91c820680f3001434780af00460b843358079016a0b4425893e522262ec402781d31ba6100205ac023016a17e40bc82e705c6348416981ae82f302d42fc80af00460014098812b003a48e4494817905ba1fd439d41798bf2007491c84c505c220ec1db8fd2816b008c05780b505ce0b8c1698179119a48e40d740b5800a02d40b7c2dd0bd902d601182e105a2001405a83e51a42459a05ac12b000a1a3c60340af815e12c4011816f05ce076c11180b503bb286414641d18bf207420edc02302de0b8c16882d30cca19ac17381a7800a4c9c1f282271a4200c20b7c0af004605bc0d341d189620f3a0d3c5f9143212c49f282ed17620a320b7c0050d1e02bc01193e50b0a34840868d25104a0154993816f020e415c35e8560815f008c0578fbd17560de2057c0af034d02d605a8efc834f008c17182d305ce34840d385f9035f20ec9e786bd2771069e01182e305a60b9c00281790bc20f9441d417985ce167443940af9a4202bc16e82d10cca04ac002916702f217e40cc838d0e7506660958c0682f319942628eb4815f008c170812b026200142628d211f2a03b42fc8661015e0fac1c68fd2815f17e4258883b076e128a02dc2cf22ed014e2e99360807306bc63240238072008c2a08323063a0c5c00290a106d20dd41b98053076a0f1c444805b06a2063c17284571336087c2ce8c45045a255441e82c5067a43e404e8639137d016e1918039000a0c5c18e80230a8242841ba8053076a0f1c44481290c1a1f5c2fc40538c2e15042b382d905be089c10f818f045a266c0cc40398046016c1b8837302f2001418e83230046016c01c80af09620dc418b8ff72566014c16c82270b3a08b41b7827c80a70b943328c8326c2014c93f40af896204a4097812d05b64f845e385f906de11e4a0187d51ec100e618e802300b602bc46d9317007102be1119499218900e60028317063a0c8c011805b06e202bc258816d034e1af40ca818f04de266c5f78c45007225520d3c1a70cd20b642d341a785ca4b64135927e833317e47b985a0815f04a409682df05b634ac6b789290bf2041c9d280af045a1af4137820f0322172c4cd85110a1505e629d806b8afe15ec07e84850969016e011805b0a761b3c95b8317073d016e02d802306460c74002806b05b20b7c113821f0b3a165c10384b109de3fdc0bc83cb0faa0e0c1c68d591eaa32447a580370e9101ae002831d0046238418b832300b601ac1728fcd0cca320c9b0805324fe438ca09854306ea12c411d92b3049e33940b685350d7e16640cc8a5915ce34e458441998072066404e8a5283333564050c8eb192101ae47092b31f9a04b416d93e111a624a483c838d096217e416280a10faa2a6c127847902e1016e0118317000a069c02d853b0d9e4adc0cc806b262d066617286651955016e0d3802306460c7418b80050962016c16c8227043e088c11685f905da255413e87d5049e0d9c0ef8d59192202b40ab8ee30019016e0119299063a069c1918317000a230c17285f9020e19ac33282d305a2526c35c8c831f46172c1f383e50ad600c4926805b03320dfc15381db10b5069e0118323063a0014094812d05be0b6c6b789290b4e17e435e87d680d70b7ca2f93ca8047) (ReplayFast.packedGroup 6 0x1604314921b0c02396c3a98eda8a0b0084a03869726a91306863861514de0cfc540449b8bf21692150c6210c4626e460c900f146900860ac8697013a0084a8a806f000a3c5c33a89890d321fa4337842f16fe14144228f6b0626184ca078a3c82b334840374021804201bc33c8005098a0ef492c91a7093654140ac81790cc20a8223dcb0f1089008633d847b1442016c01086d5000a15cc26046e9868a492223dc67b004211ec36a467b804201bc33c847b8cd20b4c168800510ce19ac0ac40218cf6008437482e5261e0014087810b08f6544c2f986bd073911ee08e8a2100b611ea374c0210cf11b768268faf100a41d405e8c948cf70084172867b02664c3c79e800480430b94010867a8dab0d3c18f82c10db9008601086d48dbb01d459d8eac804317cc01086db863e1b661a7909f1dbd1b5695d86ab876e122a33dc69505ca11b433c805b1442130233ccb0f0cea0274255c30313150a86098930f125200141de85a70d7219b4150881b250209349d2902d09550dbe258836e8cbf02ec9744655a252192e28a8e8a8c8b4934422426b9ea209ac1978a828c7f292c2918a468c7329043078a8a8b93022c2e44275811e09d2316c85110d5172667293f684eb1dbc04585c8843308644b040ef8c3252d413a908901dd09d6a5a823b04ea15962b292d28bdb185c2c282bb0b4d09d630c82748ba7023c04580b7018638ba2e4cb7d27ed16ee30b85bb0b4502564eb8aad012a294a2e2c963093e255a2e0c33721b916ee6ce85f88b73508c95a45af8a6a05a4a59414185a22eca058c679013a1a643f786df249a139404e80b106620502135c09d09ca354453b411f80a209aa008c11f002112be5238aa1095e2ada2d6c32f0ec512ee5d38a07097626322c9c22303f217e471d45838be64dba1b8cdb70fee0dc48da45739e7a17cc7a145618cd2327a28ec24b22ea2ee2287cdb70b0a0c8c9214505947e29d453c88bf1389139653d8a7514f229dc7b28a6e8983130456a8ad114d229f45618ab915ae160416684bf0ce220ba267c31f176113260e58762898313045b3868316e113063428687182112be198933688f72b5c529847b15710a86420823f054212aa1b3d01306ce3eb2255c1e706fd128e3478535198e0f8c282449ba4b2307a1c0c613070111ee30986710fc21ecc0368c1117464fbc60a43c78c2e19a444483c70b4d11be99790fc88db122c1cd929288d720c4411885910691196489892888c30b6c5d044578c961cc2143c289050e39a222ace351d06324c6d98ed708f63ca2214cd371a691016a6b80cf1ced0ffe027813287ef3f0c958851887a31f9c7bb83ff0fce3ddc3f786df07ca14ac1fb83d0880719147be881e87ef108c99f8a3487a30f441fb8a030c464b42200d21908c10ffe1fe852b1472281c5708a3687fb09f431f8b9c87f72be45d743e584fa4b441f28aea87ef2de429589f887cb4cfc58943d193b614ac57543cb92d611821d7c49f1ac90e7e0e7809683b7076c1cf81cf14650e7e4c881db14190e46294924887070cbc3de86b70ee61db48574381866a1f721bdc66507c6320a1bbcbe11e4d0dc61d7916686d7413c7d0916083a7074c4a5436989ce4674331930086173894715840318a10a5e185829686cf12bc2bf43659abe07942bf417782ee3c32191c3c9207d0c6e18d834506862dda18dcb31067e2cfa188c1eb1da5096e74a8e4904b633d2185c331066a2e12173c0d120510b2e2679150852f2bcc1978b00852b3cac78d83ff18f10a366048e19173d09f66028c0284df16bc2d68e6684c733fc791843d1e1d09665748af6848f2d0c1a28b3516f5085e40388fd1e6a0fec7974213a8fe09d2104d34b067e0d0c59941df918a090c47941dd9e4e3afc7348f2101d23c520edc1c9038e2eda0ecc81b1639074e4db81cb1321074636586aa835f3c7c74c85fd1e5106a67868c77080a3c9a0d3cf2118ee0ff478a41798cd219ac3fa815882ef31dc1fc8f1482df2c7c5918ae30d0e4f9a091d29706f1041633e8e9e81ff1dbc7ae40eda552146205ac6bb06ee0642029c6650822320a00ed26305c9001600e80052266498c03d801900fa02f493780f505ca19ac3328023049602ec079927f22a6006c07b80bf273e0c8c18e80ff0ace10c4672810513c2277c68189e28047511c139401d92ce0016011801d16ea014ca038223003a014ca048129000a1a4c0119407254648e406180c50c6202d4366831b07022e642cd818b27e902d605b80c50972024491c8693059e02d42c8859d0bf24e1407685fb0b9613f418840ed8116023c94288b080a700740118b7500a501ae63d821b044227d2029c0530d9a001401190f080a7348400e8023113200b4002882500d6183401689a900360074011883f000a014c1b7817880d7348400e80231132001441285f900a700b45a7401d803a1b3c011805306f600140358693059e3b64a04940701da0c440fe938f0b0a235469240ed800a501c1678dc12a0a165c9334053800a01ac3499407003a1b3c029836b04462e62029c06b003a1b3c011800500a61a4c1678ed92812501c6928dc10622161491840538a6e541402993230d7d01ae0768223003a1b3c01180050246008c00e86cf0db601ac01182e305a6007400286cf03b20df2035c0ed1a420074011800505ba015485e806b052e))) (q (q (ReplayFast.packedGroup 6 0x4c9c790cd2721004e187830d0f1e004a26ecc991a6e097469d44db85ae4f4a0e4cb2312ea07244f544d9867e1302267c623217113063d892d0868314cc1a044bb8c46494a257c6830c4612ba234cfb50aea11a2257c545217103b629880ec880314f420084f281db131c076449ba23204249c8449789a25422211c08f011609da08fd39321020c32056c53b03c22fbc3678b9305be4f2c056811f084511b645983d6875b0eb4216915688cb1b3c0f08ce08847408493444179336141a205c80902e2435460d43fda13a26048568e8a87f71ae41bf43e581ee402a1e8d00d0fce3ddc33a91d527d2308a1e2cf190b6a39aa092c12505e503be0778fe4874f006449643a3859e45b2105c58d04150e3e11190c48627088c85b4303844638ea114c2292191045e046811685ff182c48142d5899a102a150c41b25e909d63118d9884e3051c70240db81b615fa077c04f01dd09ae068876084b308d418a4251898a0edc97783c9076e2d6210ccb03236a1fdc1c7848a84170b54a6e41f98d2240b424c824f049a1bf47d1820b01a21c04a3784fd1e6d079e2f992ba834b186413d41598a5a110209fc1f328ad008601080b1218a244c107813f280e0bac00285250b0619d420b931711c21a743f786df0fd21e8c08e83bb07420274926815909be29741a284e4827f008403782cf01624b64489820f05d61a5c86288e1027e06942f986912269069634b8021016201bc09f809d1226083c80687e90f460b3c172811d05d60e8447081a50da24adc29084df17e209ac32241a58d2e02c40108913041e0bac862806f0bf2105c04e88e1059e0b9408e813f0742186429d86bf24ca06942a1857d0312125c11d41a5a01a1fa43d1862b04fa137c0228be70a5212fc6c88be4827f0b3c96c8913041e0cb42a080a70f5216ec17a806703220a4c894864b168d03be2b282128163027434b8021016242dc30c82eb0cce19842c292910cd20b942c4813f057a013c69580ef1312501c33a869d0fe21eec08481f90a86141c0f381a521c107e631582a1097634e45828b7283cf1a5c01080b1216e0bac33486610b0a1624172813f2726186415e804f14224224077898904a2079c1bf86bb019a199c076413f8c32359c17284cf01de04fc18a81090266013c7f240b1804202c400281f9177218641e083bb04260af426c825082b340343f487a309be09f480a40b18d2e00849aa80570c3202c433486610b0a11942c48593021201bc6b380ef062a04fe8819393222a4382058c69700424d5476280b10be604fca8a86aa827f4d5426793e50d2217b2058c0211d8a1a5c9aa8057023a0e84489809d0b7617e42c9840d099e2ee409981091b4a19d434c87e90fce1e8c7bb83d080430084470809d016216140ac82cf280e44ac34882e5027e169c3048617201a1fa43d18259043209c212ccab5156e2a0c95f8a46827f0e840108159059e0b9408e80b1280e238404e813f097a47f209fc045145604fa0acc0b102b24aec03785f3000905660ac80b10042238404e806f000a544c2b986bd05ca047409481590ae63c5c79e83a1201a1fa43b287a30626137426f84bf0a521f5c55140b18d2e09d401088e1013a02c4167940705ca047412c85410c2e16ec9eb820e84b30bfc10c8b0f201a1fbc36f87e90f961e8c26f84db108a196457e825915da17fc5c14219a76614a45548a8108462aaa058c0210d2e056410785bb0161083e33485870b122f02058c2750042238404e85a70d72083c1698665161e01bc80687ef0dbe0e9c0a580b11956504c92684e5108a150c69c8a5481631a5c1d18b0f00de02c40f08b9305b64f2c8308c44841f1a5c33a809d04ea008417086990fce3ddc3f487a30eca0b9408e92d90b4e0564470831304320f1434a83031b264e94420820e843319d434c87e90eca0c4c3f786df0f961e8c587924d04321394912884509b60cc432c8a45149a17fc52743c58d7a1ae481343038d2e2c3c03786750d2a02c41388e5f0a520cec4268aa885ff40343f38f770fde1b7c3f487cb07f60f941fe427584ea0eec1d0802106060b3c172811d11c20274a03900d0fd21e8c3f38f7704320f141e842758606501c1608021059e0b9409486970bf209d401088e10d2e17e40cf824f06060b3c172812925b2234c04e8479280e44ac9a482ff1e4e05c4a7d8a8a87a319d41e884df09ba14a425f8aa287a32a0c5598adb23ce2ada189ca5d148e29c4a5d8ab4860700840ac806f000a0f041d8888905ca238404e80050cea1a643f487cb0f4604a408e83bb07820e8418182190d9e1c1c36e912303c24ccc2cc836c8433493426f8ab3095e29c209fc0451506291c56d8ab725ce04fa010c02108da027410c802106261a4423685ed0a090c0e4b0894d12be258c9f789508433501c4ee830304322112189c46d0042501c04e831284eb09d443b431393ba19bc80687e90fce3ddc18987bd07a22a0c73a89c686273dac31c8313267e182c53c446d80420b3c23686910b0a490a236c4c10d2e008424d8579280e0b3c1729515013a277428785a70cc211b2287c6b9108a154c0d0449b859e0b94098812b093636dc49444c180421304348850e89830ef4300421993ba18e44e584c11af20862300c09d201a1f9c7bb87e90f960084a0389dd2a2a1a5c16085790bf211e44228b65171a) (ReplayFast.packedGroup 6 0x1a9c35d822b06d2027c27381fd00b2261c265886c8457001418f80150d12079435386bb0d7209f4129822a85a70bb48f5814284570b6434480cb0456130c11391351f6a52dc8f584908537292454282af158109f61298005063e005434481e50d4e1aec172866b05a617847da94ee84ab19b43e191fa835f0b0489480fd035d094e0f282df002a001418f86890d4e1ae42db41e5800a0c7c2f8801480ff0344859401580fe001418f801528e20b7c06180b7011e0b1c2e4401580fe0014013823d002a01ec6db80b701820794061834d004a053c00a8133188a11aa10ece251c4e0fe462842179496292451e8a41197228fa10ad3a9019a1e7a0d7c0d10ba9069e93185350cf1067e54e8a7f0f262a620bbc6cb1f09043e49d852b12b103be530813b1575027e27484ed0cc61aec353407f80fe001418f809f0c320e3c3529294813f043c03f80ef263a4e7c002831f013e04fc2cf91b704a60b1482784b106a24104769413f841e0b942d1866524ed027e002831f0d4a027a087c07f282203bc002831f05be015c094813f071e067c43b88d3273e0b040cf931d08f20d3c127810f058a413c0bb8ce515b22f8209fc05705b61a8c35290a12269043e1a782c108f2500c59e8a431c9e3a7412a8ec280ff03bc98e939f000a01fc09f82230c3223345dc8fe51fbe043c129413f81de4c749cf8005063e04fc113821f0b3a167c16c859704a60b140d384530d7e1a846c941a789621b2c906413f800a03bc03f91b5058211e498e939f069e094c0878fdf165204fc0cf824f19ca2b641bb413f81de00149cf931d00fe0c7c8da82c104a6043c5948fdf08f20e842f386a30b1e05dc21983b5078e19b425e81af034e39647418ed7027e345a0d3c1a704f906be002834f0536509c11f8ce5223e2b6462281af12e1069e4ee850f218243b4295862113a505de16092b3049e339484f85ec821f0d3c1b281a680ff11e4077931d273e001418f82df00ae05dc30c82170266043c10a91bf0d961a8410e9403058a01fc7ef9129004508760f4821c842b015c10a42178606138c35292b682ef03bca1082df05b6001418f8177067a1b2c35289a90962547c0858216867b0cf49f2861725350cf624a80050582015c23c939f07420f0c09584e109c615e425889290d7e10145d085990a861214829839d0ce612d40b080bd263e08fc1c584552182117419e863b1c191176292895e8717047452189c9103a2a420bbc00508f203bc98e939f063e05dc36586a503d20b14a01821d9b4e38d20bbc05705be001418f817727ca185c8df82158d46163c6924177876e0f0c24540ef843a03bc002831f08f205dc899838b1e7e11743528143042911761758005214212c4a2f91b70a7606542cd905321ae1a9c240866326850e2e16c913308f2001418f8659071505de00280ef043a083c172834f0b4e0b4c35e814f0cf2094c22e8f3f02ee25dc23e824707a632146b68d4e88bb19e42c985fb04a50876077821d044e087c37082d92266001418f864b0cb23cfc1a7845c8cb30bb42fd86a3259d192e23c838b800a085210ec0ef000a230c1c5834f043a529c79f825308bb05dc1b2c9ef12ee11f4104824707a604846a7421d800a0bac18f82c1069e08741728bb90cd20b4c12785a7029e1af430b825306ca192c83083cd19ca2b6482343658aee50cc1b291c929e5094e23c821481df001418f82db05be498c10e80ef214204a41a5812d0d4634ac96782c104a6471422e834f02ee2b6423e824707a6341c728825d1d8d117616084792806290c1a78b3d1d86393c12e8d0084a711e493185fb042b500c1a78b3d1e5103be002831f05be087407782151fd612c210ec6b90d4a16a210ac0ef05be498c16d8005063e3e6435192cf08f217eca01845d04a6087411e8f571926396410a8e8288bb3e642f380050cf503be16f82db000a0c7c3658f990d4603bc83e845d211a186411d8279052644a222ec6cb20fa00143fb94b5259e498c160946308ba14bc2028485096a02f498f824b02ee339456c445d8d9641f423c9403148652d4a31852f080a121425a80bd263e092c34140ef800a0c7c16f86cb1f32498c3fb845d296a0fb42fd86590c323e140774659800a0c7c2f380050a5e50cc0e086588d072cf44878e9c8cf7369c32c4679a0c24be403e4659a80602e21c5c38b09d90bae8d782230cd20baa05cca9d14fe02e4521464b83d2311422b8da71c55191652b813b150913264a7895312a224ec264895c80bf017c0328c6c8c7b00d480a41df83be24da02ad00700aa087c138888c84ef1e6c84782768c73382c7168e370c7a383a030d06b00c118ae4b1894d055e254a314c223225511162948b90842f14cc22293b080ff02f406884b9042e01fc1624601814a3f92138c6670b0e1a4c43d82710061087630c8589043a169a26dc69309b5125e16b84968bff0ef48ed45ed961e290c5288a45093a29440828a4c8b771a3436586a884a30944a824593a3920e541f683970a2d074634681d08aeb308423c8d5a84eb17ac13a455da46e157473f45738d321fbc36f84028acb16048bf45638a8a14c22a9d4e5263a1682298c56323c239fa292c6231fad143e7b586130c16293a24dc69109351416409907089e72b2c2918ab889cb2a0c2918a8689bf4e4480c9227061e03340a64013a96a)) (q (ReplayFast.packedGroup 6 0x95620690df0d721b3427f93a304ca235c2cb8254857325344a98d2712c5099620690df0d9a4e8c35d86b909fe13e41c68ddd0a260994100858929ed049e3c2870d024d0ad622d85d523890266238843d07ea026211dc48308221f92112c8470af9037624980d2813303742528098838b08ec11286b10d6a4db415a84e505720abc19f82430c42071432b925c85eb1a141a1862324b9089692682251e2e0012112c2f5044a0ad49b6940f26ed089611282f5006a08ec35882b526da4ddc33b86990fd21fbc3f387cb0dbe3ddc9f7855d158d0bd6279924d0a42185c8ee42db8c421ac435a832527821db4329881323a90ae6563852315690ad653a852314e10a6636690a085070c7424442659ae24d74018425d806a4ab211dc63f16fe042c926422594ba148c530420f841e0a641fe420f8f52203c92a41ff907602c20a0c6890d4d042e7c7823b041e47cc7ff810b011a029c11287a90526083c7ff814103fe1954a234141841e47cc7ff810b011a097443b869f0281097610791f31ffe042c04680a7044908ee10791f31ffe042c04680a705ea0896a2d8f8a841f07fc111806683ff0e3c0ff8141040b17dc00241ff812202dc062890b1d16455c1dd84b88283029c30c8223044a0cb41c7823b05ea083c2d3812d07760ed400285f9006201fc0a08205215624c445b8dec824718441d7409f8d02027a08fd081059e502418b940703fe099408f93930d26048a12dc1610b5909662a2902f229d085e3338669023507c66428e2702b6353a0eed4191b4212b423741c989ba10a20e2c3250eda204c8dd93c082cb1a24939415182763fa47f0875f0a861dd47d4857a827f14ec8a68551088e15da09bc52920a903be6c494c481cf088c01040d986320052009c013200d027ea5d83450505026e305809d25b901de00a86a880c719ac331825880bb4c84571404d800a0c7a021ca8f067e29f2019c4350df60e1c3c04011a0c23b7c04f803300ee004417483771c960c0404d8e68802301dc02e94a7009a027c76f9061009632d48998fad082a0ddc7868f211cd202dc05d82f9060a018c06c8667001e311c0f88d470086004206cc07700ba027c76f8377060a0be42c8866c80ef3b7c03b82df1c9501de03b926281370a0409b873f0e821bcc3ab8cfd01ca097486981c7056901de02e841507e6529c026803320c23c5467e8f0d1e4210f401f809b1e1a1bd43c1838507510176026805d01ee3eb4402804b118501767908033013e017406c8f26809b01dc7908033013e017402680d98c8600d456b404da73e106c7934033806601347d680f51d7d00ce75f907501ea3f1c03e8fad00663c8420e88c280673c3476f809f06ee0c047348e4b03e6018c019805d20c2036479384151a8e004624a8cfd010610f400886f50de1036624a85e7207600d406c843320ae487a06cd4591559027e04f8ebf1dbe017406c82df063e001407781c1013e0dfc35d9061032205b440280f7017a50bc36783591c9633f486988010dee1cd47348f2101ce08fc79292450a22248a077c1c11dbe017418f809f06fe1ae483080d905be09ec3678e4b19fa3afc12e80b1039103660e08edf00ba0c7c04f837f20c2418c36783771336054464b80d907460b940258cb51f5a39a407b89cf01aa07146a3806319fa3c846f38ebf1e2a020c0b284710e39036683081c106ee266c64b81511dbe017418f809f06fe418c36780050826140415c409f9dbe017418f800520c2070483a80f51f8e3eb4172801706ee0d9c4cd81512246325c1d1837b1a52113a02ecedf00ba027c89990110bea1a2483081c10d4e1b3474482df20c5027e04f85e700ba1a2483081c10d4e1ae435d86cb0d9a3a248318191100a41d405e80f704f603bc18c899b0e4614445f1928701b103be04f85e700ba1a24353906103821b2c3668e8920c6201405f80bd0d76064408580490ede18c47cf40d9959203bc10b92cb1b01027e02e85ab20c23c9c2fa838b24c601f41bb80f5060239a475f8cfd1c9607cc7c3878680bb0c6402e906103820e2c1b38049100a41d405e80f7047e036409f809f0cc61a2c3519245250e07741ca9342813f01741c5906106ce0364a1786a7082a4a8404f40d9a0c201741b381c120ea0b6c1c58805017a03dc05f823f285e33f406c804905be1ae435d86cb0d4a1a843a58f2704b64914799928703b9096e0c8827b01ee02f4950913b081e227c1f281f1099a2f8ca24851304b60da471c8e871489096e75d8e651e22096c7df436783820ddc4cd818c80bb017436583c70d4e5064346838b02a20ddc024852f06cd0f1e02e86cb0382529c297857e80bb07049858e8880231e0c78690471e2a01741c28010871701f403d92630176005c0a583779b1e05546a343699e3a487c67d43658b0600121a8c4bf08890d362a28523097e453c362880b10221e8c3dd92e523d10cf6338913686070ef494c42d987c61a3ca5442cb89fe13e41004255821a20ec16e82ca82a3053c0a8801701763eb2129d0410e9636fc319422b8976258a09fc53b06cd027e2fb8015800a0c7c00a868904a6027ca3885850be204fc16c822b04aa19b435d86cb0e1e43ec93d413f8be204fa136c26d058109f622d857e84570b64344910504aa261c42580d1296d07960e38954813f094c002831f002a1a2413e82d903ca) (q (ReplayFast.packedGroup 6 0x9940f28d63152907ae996826483cb27240028a7f038e3e243d5877b270e29b206bc1cb1856048a05cc0b904462f5a05cc0051392099405c85e703ca035c54981eb04e30c6416f801504bb467435d90de83d729fc54e89c9066e09943568fc11c2a2a5454b87cf062207ac9a3867f0ade149c40a8c352171079600281e514fd035e0028a7f0172179c4e490830ee6099485a80d714b102e60028a7f139207940028223153a097405c4265800a2a7c13884eb14862a74063826484e3039c54f42658c264b7454d40778be20994a1886b921be17c4344826528621ae403b426594b21a0454e825d000a088c53f80c714860d0c9cc425d8c422a6a12cc2c11d59095601a900c84971a143118343098109061d88f6e847b0f0c29e881b265505d66ac8ed5192234547938e3302ea20da10bc61b0f520ffc13d40c7953a031c53f407f80fe510a088c3390221084e2f8936e83df061488441e78c4209620d2c5630d621492019c5f7006505062f8814082fb12b40f790610795052e002935482374e6c2d141118a5a185436b40f795e60cfc58040f584860b6c91540f381e20ad2074c60b0c4212ca06bc68d25c10306060839b21b1030689d8502815f0354860409591be445a049c33f0c79017e4cd81bd25d61462024c049175201e402a876f1e09012603c804909de0fcc0fe80930b560f8c55382e900be0254046808f011602443b78cf318ea3a4477d8ef31bbe035ca1f84770f1a1e2c38a81451b160c2477081a3240d0256049858500f207f44468aa6812701e441e92270186015203cd25b004200cc04985a90d7a22a455c86b90b4a161c3338ad700f2025416a839d159605841a58021155a14a43388a5313ae0ce492388c30e5604740be8964812700cc92d802115aa2b5c1648ad10c3e160403c8a53155a02541d083c1077a0ec455c86710126275c56b82f1085645348398aca812713340108ad5204614d4494839d116e05845348d2f14f901e6019925b00424a2c762861907420f041de858515a201e4049838f0425024e04993dd04822b5456b8aad15720bbc29487d10f321104221842b093e453456540798c32314c7f24049806601e40108049012b023c04580950c3209e204ac76f0116023c91c8b7d1189012603c90610092443407a81a50762496c05f84310782103c20c80210066455482e809500ea501c1d1910d01ea02ec05e8faf05ca50bc2d985a30d72325204acc2119d23b4476584371559012604a8079006616940f386670cd219842c480af26aa0c7c0248805164a051c05e944b22060c52057c0790b521ae40578805118502be05e80bb01ea03cc1bf940706ad025603c80210066025405785a50b52079c9458589268a0f649c789ab018102be04a906100f2496c010803308320f0488680f501e6069424c80e90d721af4963857f00ea3acc71f8e85015e337a074c5a30b6e34c4138823c812b418403c925b004200cc5d480951f5a443402488c2812b2b4405e80bf01ee18bc0888aad081e415c677407980f2012c7d680b7012a03dc20f83db1075025603c804b1f5a02dc1d8883a80f332d45d4804b006601e420780e9012a046c7d6831f0e96044208dc04b081e03a40378ad0812b012c03c840f0776106465a8ba900660fcc7d68fc70e9602544048ace812b012c7d6874b017e02ec05e90cf1f8e4184074802d196a13bc21880951ce103a6012802b22dd025604a82df01d20274909821681d3308410b8aad0296046c72e84370ab6342c0748cd0842f35ac10b8f4d1aba0f5468d41118222398210bce7b1eb616d47a2414b95962ab408d849f15ad046e73e85b11e8d0446a008dae81ab188c3108acc80f332d403c84db1752012c0198fad1f8e433c05d80bd25221d2c04a806f0183308403a8eb8812b0d5c1bc407989a200b4012802b196a2ea402580330182104c03c8693028e21ec62c83150a860b7c19d90cf04ba046a03cc0c108260f7c867802d005632d45d4804b006601e428081090222044c7e390611f5a46bc0c6922308c602f423c809480f3088c65a8ba901aa030420990cf00660b7c03c811b984211e47e388090aea38d46d98155137d01e601684d10a0e012c012888905be046c28984790a86433c04e806f0cea41847e3846300f21b3c2f1837e80f32c3c04e85af101201e206ac0c10826433c0158cb51752012c019866109fe1684a4084790d7a186482b82df01d606547d68fc7017a025612580950afa102a04ac479013a308404a8d168183012c50d40338d1600cc060801709a2502c08481130cda0b942cb8dba818300cc34592a10d5a437c35c80c101aa012c7d680bb0632052a06ac5a90b460f0488680b71251030601994190d16437c35c80c1084a0f041dd8427090a12dc05b92a110ce24a427d82010b45030601984250762437c35c86ad1e5a142c2d18319247620ea019d0df0d761a2c0198be323b24b8c4cd403384aa089c12a822321be1ae4356868b0d9a0f6c27c82550da6168433482cb0a020f8c1ef86bb28320fcc16f831927f2093c060937f0062085c88e81610a264d44415834f058211e415388f901aa277413280f703d2369c84f8d2d0c72387465d8e1f1c3600f4019426583d2311426440c1818206e410b803084ab13e486f86bb0d721a2c86494190b5253dc92d83c10cd209541ce8a1105c9) (ReplayFast.packedGroup 6 0x44434485f10d4e1b344a981e901ad04464ae85c501c603bc4ad81c50ac6257a025c95d01de256c058811b12be044403b85f70776496c72280af08f2151487a8f5f009649147d641118222257208dcf1701b20592077c95d016200cc03b84a101c625643458671038a03bc2c285f10d4e1ae4366811b254a254c091893b027a0544085836e82a3254c4a682b9066a200c324413d8c22184c4ab810b1299048e250816d0396543489781e90c8238ca077c07709421a2c4af85310a8613345f185032096145ca4386bb200a266a071c0b112ba08a409e895b074a255c2588457006e30ec077893b0246038a09ec95d027a24ec2938037016208a403b895d0942079c4b0413d81de02c2088c4a10cfe15140d240ef84520542071d2fd12a502c64b291890fd202c44ae89650cde039ca08893b129a22fc4b040b192ca25740e280b112ae00dc2e286110cea3cc448c8fd512be150c2a2858512b613340739385094610ba060c0e7129902c630b896512ba00dc06080771e2e0eec4af809d016103062f784a101d22582058c6750a6615cc4b040ad863a254a01dc1cf01dd00de01d8a8d006e07ac533403b80762b5c97e8ac1063a00dc5338963140a4c6a01bc03b15ae400c01d8ad70632401c01d8ad7006e401202ac0550b0a223201bc03b15ae532c35d8a8d015a2b043468319059e00dc564889d12c6073c70a81e92082060c26685570252030476440ad806e2b2405689d503960cdc058835f1bde1dc2058c33f14f502b6277803b15ae1a3418c82cf113a44ac803812d02524e4426f81fd222d00ee01b8ac9015a2b042a280b104aa1f9c7bb803b151a402453d403b8d2e02c412a87e90f4602b456080371592502408e8bd3156e46cc01d40b1967202b634b803b015a299c2668021044646243f4876514a214d49c18a7a815b02b4546889d280e502409492a2815b00dc8e98ac8806f00dc11e4099835a07ba04bd01103b901ce19a80728127009c1d340738c26097a029c2cf00a5011616e817880831a1c09e4037806e4cb401dc0b112c500de0568a8d0222079455b8963012e299c01b81d115ad00de08881e5156e258c0568a8d012e299c156853b0ab6226c44b803504aa1fa43b287a3006e00ec277933902c229ec8d8832f22f21b94049828b039a070c23f403b80ee00d455b86971582092c25f92c11a861a440228aab24c60e842b38c710812485c16e91ea806f0fcc0568a8d03ca2adc4b1809714ce09543f487a3006a04440b6855b1e0a01046388099158212fc12d8aab095a3bf407184a90f3a1bac01d8073006e011212dc529055a47a204cc96303ca2adc0568a8d012e299c01a81111e0a227489585f300a9010683094a7083610546788efd1dd63bc4020809883cb04440568a8d12c60794a0a8a6684972b0403b8acf0bf2164c8454111822208f653380ad151a07ae0f2896282230444528853b015a2a3418c8ad704aa1fa43b287cb03d61ac45698a7b066a1b9419f8243277e150c9d081610cb6146a0f5c035015a2a3452883350a1e2112088c31901ce2b5a056c11116ea0c5c0f58ad702220784367804d19c2008407380ac83d7044418e8b748223258c058831d03d60012058cad713aa02c455b8121049502c656b918901ce2944058821f044e19bc4ea889d0fd604445558617078608f421684008497275429580e7013a48842878b1a83cb025c12d8ab6812f079404b81cf15920d6417482650066092a0f2c35905d22b0403781e515ad096e12d8ac114f60cbc193425b812e071c4ea81cf1fe62b2204bc25b012e2adc53d832f1f9d09c67fa865d20ed096e12d8ac114f64e1c7f894e084b70d64174855104b6358c132c06f15ad025e1a186810ce2135c44d8897159207140e78dbd23c62b042a184cd04ca096c4ea81210b820cdc85a9417012e1dcc3bc843b0e4e1eec1a08aaa84b714d48ec825b14f509961a1868123c615242a387a10f561e8c7bb877b0f6e3d4c1b0924b0ad20a1415b424b899a1b2c2978d63027e53d20f2c1e5151a0d0c17484ef02765184564852f00be092c5679011002a0d3c6c2424b827612fc0f28a8d06861a0412587a11eee1d6c3d693051ea5092e2d581e5151a04ec1a1946115921a043388f8913aa46dc30486190c2e294455580af066a0e420f5c5f71f81079697e8ac105060c7400285f7015e3f041a68ac8833f02e435440c7815e3d4a05cc3192022506400a4077800a29fc13281e529962a7452c8077153202e452180c7066a0bd205cc26501720794a658a59153a0544549800514fe067c0858619152214a4308838314d9079613280b902a2001453f819f0446290c0f285e70b3617c454e91b7038a500c1c041e590ea087c05c822703ca27d40028a7f0446290c19a826502a22a4c0cf8e45152214a430a86b70ef6031c65141e58446290c13280b902a20c6400a81e52832071454e800514fe067c5978d2683cb099418c8077153229641118a43000a29fc2f3824b1539067e05c82650ce22a4c0a8d29911c220fc2ce82708173054452c80b9299609920a8c00514fe0d0c17489c902a22a5c0e5833704ca01dc0cf415192aa0994365800514fe272419b81e5152614dc13c8a9503d629645978151059a29b213cc1e5152614dc1328005139229fc0e386cb066e1c1473b85431ff6401452c41e5800a))))) (q (q (q (ReplayFast.packedGroup 6 0x224041808702ce05f466b879b19f2043e087813f029d06560e28085010e243453a8ab1125e184419791b10ce244020c8c905032a23fa0c1c8fb067e23b20bcc2df00d503b60518ff701da059c26385350112020c043818319ae45ec8409245122a482c2478ccb1a0a03444478689288d03b629a81910dce06cc076414f867e23c2051c14f02f2029c29a819d01462414042808711e246c43b5876d0f76204ca6289271fee068c8ec40a38a6a029c0428089010e06540d280a31bea37346f2829d0f360fdc0679330814702140448087093e028a0d2c0a7034a127c19f88e8834b021404480871bea37341348267091a4a546ea8dfd0c76376c3528dfa833b472c32f93b0832b04fc47a414f810a02240438195029e029c087813f120a23c4042808723621da43b5876d0f2e1eec40994c5033a32cc4938ff726ca068e48e854318ce21220cec0a7021d0656053818382f205f608790570a2602140438515027e24144788e3123620cfc493876d0a0905e60428089010e053e47f892b125e465c3e9876d236229d209fc0850112020c04391830f2a416c0b088ef23622402087c0850112021c47a8917014724448cb87d30eda46c447440078ae2001a04bc085010e373a029cccf1a3216d4684400782e246dc04b800700a603640a7845108b6117c051813f24ea525a06cd397049e0b441724053a36e025c03b80d90a761b2c0a0810f209605e40298195198646e42fd4179831e064c661844b0bf5043e0bc813f00a714ec36581852866036c0f6400782e24044087888f012e46dc041808700a605e466c8499000e415c6668d170b6a341a0a7c083010e3362029c085010e014c0c2813f1236373a029c53b286603ac96d91c528be005c71e86651fb2014c0a78c45104d04fe04280891bed043e04b91b70a761b2c0428089095a33846d0810f027e06142288df6827f064c2898462821f0224041844d08be343204bd1b70d96025c09f819d021e338422681830b9d04fe04b91b701b31b2c2cc859f28320364a4286a8812f04bc08e91b70c12025c09f807710ba21e443e886f066a14a45a4413fa36e1b2c29d80890106043c0be81830afe1124686410f8a76062413e40978a761b2c808835b033a12b467080971abe10843fc813f021d0676365853b025a06740be81830af6144c0bc419da5ae3dfa0bec085010632da0bcc089010634320b9c8a70d024d6a0b8c1011141058e927919682c3022404180872306464c8cb41518692430a0a2d14d0aa22ca482b822481733fdc05c413d86da000a09cc1db03a5048e26882d70bb2136a08dc76f0116023c04683211d6e22b206ec1b301b9044e77381bd0af504462fb91be821f10449794105817a425a081c4c5264e040c2844101863a0402081c11309a2040c8d240ab8152438405541038b1e19b2080c6cd040a1aba077d2490f7a461a071c22305c1026652282af1501024604c81851ae500f678284ef05d20234047808b012237fc7548d15007a36c418082fd1d023c9c77c81f70346038c6ac810102e609240b181710e3e1d04a4585ab0461038e78284ef007a36c40478ea906020bf4143808d1df2022c68a82e905be3a0472b8747240100f60458d15011e3aa40468dff1e0a0ba40a287110e7a00f46ac80e305f63c9c77c828924020b7c72b40e3811a37fc0a287172066023c754902b1d0100f6174808d1bfe051438b90330e221bcc08180911e9e022c68a808f1d523c140b9803d033a1c4c7aa8ef905f63a042b6823107120e1c2d58f4b1f363cea006c08d011e022ca4682bf0019035e29b81f5027102e626383b9043102b611194ca80970d1495540038096000c00290bb12a5012e001804b006e02b44b280e7129a0ce419a893b12a607843678961013a0bfa056c5f700064b544a98337066a24ec1c7894c800702e4001895b015a259401b80d712ae184442f93c712b1035e001804b0172185c29c8f17077605f205cc0ad12ca00dc07380050c56026c4b040ad815a255c025800312b619fc01b86cb0172179c2f8895f0c46012c30b80371f0a3e0c4a6895309b2254205cc04b01621b2c06b80b90565035e4ad80770c2e00dc4af855307a617ac31184791e9902c62fb919b24b6433c04b40ad809600dc365800312b6184405889590ce20d4429480770f7a40442fb880b12be3f0435386230d1a253c7a980ac8163012c01b8611086619fc365822900ee1274058852512be030634485f11fb102c602585370a8643dca6b848122f5000e0258037105202c428683a500ee255c24e861100062594a0c85e70be2257c0828951068a09444a74003809654141db83a512ae143403b888b006e20a401085ef0b2e40343f780030dbe1a3c13a895e816302c44ac80c101ae255c294891912c9035e4b080b112ca027402580c1006e4124422809b1ef6043c154833b0216397c31540c192ca00dc30980c081632564338803701ae02c4305896081af012c36589590a52043c09f89568163012ca0c85f112be00cc03b80370162125424e89570a72539c2a1867d099d02c602594190be2257c2f3822a809700dc05880ef12b6012c06b811b12be042c4a6813d12ba038c4ac8671038a02c425783350532254a06bc04b027a257407189590ce2071405885c502221a242f886a70d9a0e3c0a8404b92ba02c449d804b12ae) (ReplayFast.packedGroup 6 0x226049818f0151021e04380fd01f603c4a509131220e014c18c82cf000a022416f910328de13f411d8175035202b601a8042812f52840424089810e52848989107102e001407e80f1017a0b3c881946f09fa4e1411d802329aa339486381a8810f03f407d80f1017a02dca509131220e014c18c82cf000a08d42e585d105f60c0410388d5010e38f465f851d19ca06a407b80350279021e18080fb29420b7c042cc450005014e0428087102e44c48838053000a523409182cf046a17442ec803111aa3e047ba4087902e44c48838053000a523409182cf223213f40438ec905c1021e0029518810b205c042807d017e0fac1f480532266323a029c2cf2352014c1864085810a021c1f683eb018a0154a6540878f72205c1678fb90b7a172c9ba8b45223206ec27e814c810b1ee440b82cf000a17e42c291fd0b96038c9ba8b450582523462f889903fe01d2041c68d0b8e17e2040c2e7228901ce33384cd03c61772029c4fd0bb1002e5318abd158a04ec7fa85450cba1b22003c24d049e02f438440018002014c1ac806f000e09543f4874f02f2039c45e40078002014c1ac806f000e0004029835900de09543f487650015019e30587bc80a7000402980670d32027400040678cea0002029c86f00a623c400087e900ce1d3c041808701ce501c10888c106620984307893280cf0004073876511e201cc03388a680e70214043833106560b344714067810a021c8b440538fd21f2c0448087232e224a003c0010112021c3e68254800305c443780070002014c19b8085010620b40e38067114e42d43b9872702fe05ec295811d236a22d2033c001000e228418c806703a222ea033c001000e014c042808722e21c9482d91b11155001e0298007038e209a003c053066e0214041800702fe05ec295811d236a21f2003c72b0ef2001c43190b500a5001e0298337000222840038171010a020c043868d006e0abc03982c10ea21ddc1ae833b06320b3c6e89159061d014e003884e8013071c0014001800224cc00081710012002e042808711e246c448240098112021c3b487c90c0e223c10988a08003001c04480870002002442b816300cd00260428089010e149c00491710e521c943e4905b232e46c4477400982e2228404488e712020ccc0cd8345015a04fa000c089010e00248cb87d30fa21f24396876d0f32002c033800100a5019e0038171010a021c42991b110a9002e00588a102e223d40bb88fe8017022404391970fa61db44508085236229d40bb88e8801305c44508007010a021c42b88ef120224ac8d887690eda1e5c409933f111e4044484800902ee2442004c089010614b499d40018c16002c0048001010a022404183370a5a056419e843f030205fc24e81c7024e0eaa029c1711142058447f86cb0a5e4ada003c8a102e2001c033831900ce014c0428089010633b40b38dd880cf014c03380890106021c1a78081012e22ac46383431d2e33e447882af1d7a0a4c849409780ce014c040834f010a0224041808723620cfc3b4876d1bc633e461b87511026061c0c28d451c3a02cca7580ed012d02ce042808723621db4409854301662374a62936511b102ce2a18085010e46c43b688130ed21d443b3875f067e05b434080b31176463c9b288b881670b3405980010106021c039810f038a157c26b8124821f48ac4994081810a22bc47388ff11960cc41a2906d0eda204c7fc94ed0a864d9447d405380ce021402985430102043c45788e711960cc4836908729d5043e04080530a86019c0428083010e025c43491b126b61da4340875101db01cc4714097810a021c0b988aa81031a3404092db02520b3ca65839b1075014e03380ed010e014c08780970106336c0c28e09029e239c0e78832829f021c0878053012e020c66d8187029e4b6c1a788cb068a3a6a0a7c067021e025c041808700a6336c0c28e09029e0cfc0be414f917622bc0e7882c821f019c0428087021e22ec45788ab23621d943b98e111059043e08780890106021c0a788e711e201cc3a68f770f6647bc477414f80ce03b40878085010e0cc419487650ee61da43e487510eda05a40a7817882fb0214043833106521da43a8808300e600da0bcc083010e24cc039890082d30224043855f06be24148cb8900829f0224043860f0c0a193c35b410f80a6025c0a7810f027e059e0c392da821f053c087813e829f0d0c84d413f91960cfc463410f8106021c18c8cd280a7025c033808309321bf47ed824d019a05a428a8fa30d161a343448153072a223c0878053027e1b0c66485b519ed04fe6808d0b194e13c4123410f80ce061c06c40a38c4600da04bc067012e1bf4033809709320214126824f01a200bc10692231b72223c1ca810f027e40b40428deb014615140c1413fa05a1264042813f0b6a1b0c6e2413fa05a02143618de0821f38046e485b51be503b60428083010e23fc53a88bb23621da43a88073125d028e0428089010e23fc53a88bb125646c4307924f0c05019e07680a3021e14d40408fff0326173c033842d02f1043e040820f260e186c7c7816704ee043c28a842d00d61a845aa820120cd043e044808319f2343c36186c1021e18840a78904821f021404388ef26b62402076c0ed0a6a028c0428083010e06440ca813f195a4f240878cb0827f03b40c881950146)) (q (ReplayFast.packedGroup 6 0xac0a582eb0b360b047d0802703e218aa015c1430bf6001416f8567020e01fc30c802100ea009e8af8c62801f006c00c81430bf6007c18c83f9001e0b7c2b38005020e01fc30c802100ea3192007c3f9003600640a1801d003e0c64167814b001e14e42fc8227043e166c2c8869127ae364a007c01f003600640a1801d06320b3c007853b227e17e4113821f0b221a446c9400f803e006c00c81430bf60c6416780050bf201fca1e82eb044e087c2cd85910d2231940df862b08da0c0400785e5188e030c835401d800a00740f48da70049007600d8019003e007489985fb063212c40a180050b363e32012c01b003208747128e2729420fd4715401d803600641678025003a17ea012c01f0632006c2b384b0803f006c00c8409226644aa00dc01f00320b3c002801b0d221614012831906024a242ce91fd072600840138ba109c20aec08588a300d207e4105402780360064348801f000a009418081fb251100962c28691059e47f480382cf072618a427082bb225622642ce948d057e046a00dd39f003e00640028025004e006c17e802b05be00e2015d39f004a007c013801b05fa0064002803d00560b1201ec5970073008423c8c2100860a52015c02500360b3c172939f003e009c9de89a9000a534c182821f0b3e284c1b591390c59006e9cf8025003e009c00d8f04804f006418c85bb079e26a408492da804b17e42ce94ca803f007c18c802b0bf200ac012801f0632006416780050d22009c9aa803928de08d42df8057059e00142e98d928073001434882fb04d6161483285e4804f009c00c801f004a00ac01c82cf0d22179c18c8005072647f401088a3052e01a438080630c3a0cec03a8037151e2cac5d2403980ae1a440028039052204ca01cc0570d220b3c09584e100720c54a46858a80731a4416785bf0cd900ae0158691004a007c01385b70b0a185c230402b804a007c18c802115a211e461080391ec1009e0eb80258446167c00f83190b3a0b7c9cf8019000a0b14012836b1f1a12c2012c019000a0b1489c8084803f0b3c170939f003216742ca8f04803700d413f4019804e006400d838d102e0b3c0028025003e523457a920f0061007e00d838d000a0b3c40b8019004e007c01e83eb004a0c54187804f0ba24e9c2ec831911aa176c01580ff142500ae1c683eb000a51ac751401f804a0e3440b82cf000a21b402c801e804b0e3440b82cf000a009400b802b295a4c7413583150ba2364a015c38d102e0b3c002802b007b034413583e7198900ae1c6802b26ad009e00d838d102e0b3c013937300e213f49c240278036009c2c2931c804f006c00c8147004e0e34015c58507d5009e1c68817059e0014062803d0405006600d8019004e00ac494802b273e0e3440b82cf00a601c427e866c80e352b4067814c80a7009c1c682cf000a01c402980730a7e3fdc09784e7295a4c74135806280e700146b981e907d62c5c1f440538056009c1c68817256620eca65807300a6085c0494053871a009c015883b2566185c029800526aa2ee4812818b08d2520c1f3820b205a013a039c2cf207203e418a8bb90466042c161407180060e3440b82cf000a0f5c622866d17420b7c2708bb900e2042c160407180060f5c62282df071a205c167866d09c2008418c8ba100560014038821700e901c6706800280a700ac30692b2807b2bd400fc05729964d5200dc01f005e00b41678029072e006c2c58399188e0fbc05f807d1e7e0bb400f82cf010644ea01cc5eb006d007e0008053003e00f42b5807305fa0bec1748089019a02ec0678197036201f41f5830b01c216ac038809100720a043aa8743012e08ba048c005058d0226029801f007a01cc17e8817059e0224048922d0a0d02460448053000a01cca46831909a2024441d9354812f322c23a8c928123014c00f803d00e60c6493182df000a17e4a878021211e01d401c408980e600141f480d106a5021e29d857680e7205c167807307d20fb41e680cf05a6172c2de8f4080e7007c0298319007a013c1f385f8809f01cc1f5403d863200145da82ec803f205c1678483220e44c4043801f009e01cc01e80c3046e51bc27e8147231a450401882a7096a3e8c11080a50c4901ce1678fb90b9613f4a37403d810e120c25c910700a644c404380050906528400f8319059e00f406981490aaa51bc2eb8072807b1dbc01e404f800a013c0619128809f001402782c080e706a40568f5c809f001400f9131220e021c167804f270a13f4a378237058d013e00281af2262441c24182cf0b1a1744a378147029200c443082210df201fa00fc005010e4454002948d2262441c167801f045a1634932401f80a6021c00f8483000a0bf417d9131220e0c6440b82cf0032013c0398089000602442ea827a81230cec7e48ce5012200d4529409199ca27045298bad148102260028053010e0b3c241801f102e441c89882fb05fa013c03990b129420b7c17e808480e704b471e9423031a15044bc404f802e0064a4681b7214605ac29a807323e2414ca44401f803e06dc938800501220bf404b401f800a52348989107059e02a400f8089009e0b7c0348207242202aa044c319000a441c054801f291a125c018805126a9007e241800522620c6400c801f242a03cc22c8d11011243a49ca40a9a26217342e194812429) (ReplayFast.packedGroup 6 0x449c1e483b70b3a03144414029811208a43458041098a04c4095819924ae19b416880450052436a044c3a504521a2c0b281410be2161435c825d08c21682026c10d009a0082042c671006901360798564808f040405680350202011c001812101a1011e383811d03c21b3c026837f27964c5c0f0853b031e4ccc4928047000631142a881b4809b4f2c98b80f10d9e14ec0f080db031e06e4044890b02a2013425680eb238a005c2a88153010901365ba8101009902b608e8865000902ae2a2834304e1014e029803680ef101c03b40a9894201da031c063281100ae015833f0c9a195c07a40a5801e03a2033c3650219013e5c58002802b005402780d10a5a035405580670d6a02a400180d9064e0292054c4c7001e46341b8400186861dcc000835e809f02ac0278b4100ce28c402740678156013c00a84c700ce222c0a2950480cf005404d8015009e02a405584c70bfe01dc086852d00ce09d43ed87c50192008200ac015015502a6067852d01a50296054852d014902ae068852b006900568e7800f074a0f0c8e78005062600541a7807501d20962027c0ad0042188407381c5239e0014007804f01fa4c2408780aa815b033c29380ac821f149c02f404f800a043a006c00d009d043e006813881ef003407b405d801a0172086c00d15a1010e0068042821300340ef4107801a0a3207fc00d02dd03f6006917281f3003414b405b801a016a03ac00d00e903ce0068c2081db003459640e9801a2cea073c00d17d903960068bfa81c300345b340d9801a2d6a06bc00d162103560068be881a700345fb40d1801a275a067c00d1475030e0068b62817f003456540b7801a2c62059c00d164502b60068c1c815700345b540a9801a2e52052c00d141102760068a7c813700345564097801a2c7a04ac00d158502460068a5280e70034547406f801a29a2033c00d1459017e00689f6806b003455c40278be601e2010c00d15a9007e55381fd1751003600f80e700e610bc01391cf001a156c03981a1013a039c23d401f801a156c0e280e700de28fc01a806f001a29c48c487ef0dbe039c51f801f00ce009c3598335230229cc01086170a823c5c1dd8a77013a00dc2018a78804300348c487f10f761fbc36f8021043e017c013855b14de00dc24f8907246e150c04a8a7680df007c03380e7001a01bc359832f0662291c8c08a49012e291401b91890fe21eec3f786df0042087c02f8027001a156c24f8907246e150c0488095a39a2a9c29a8094812f46243f786df01ce009c30b85411e2e0eec526809d006e100c527406f8cea039c006855b038a0274287869a80cf039c006855b038a10bc4e08035806a246200fc16d003e039c217401f801a156c0e2801f01ce246451f80358c2600da00fc037001a007c2ad81c5123200d478b8026803f00342ad81c5003e024433a83b2803f003433b85e9003e3e7201ac0e7161d007e073850e801b007c00680e7006e4b3404d8ac6801b01bc01380370042087c11380e70cde09543f487cb001a21c45208a6b03b2184c1988a830f7a14a454094e31e2e2a2c2158c391511003612a87f30ef600dc0738035001a02443d78a76806b09543f38f770fde1b7c01a933f0c464b4451f401f804e00dc00f80e70cea292c309809700ce273c0d0833910fd019e01b801f01ce292c309807300cd025e5258613239e019e0e294b91231007e073801f013a0084113898900ce2dd40f0931705be4c0a033c675004e143458784aa803f1b3c0138037003e008410f88d110ca035c16f83d11129007e04e801e80bf089c010401f806e1b3c02f8a490c26025c52f8abf110240343f38f77258a03a46118d95035611cc15882ab003d017e01b900d0fd21b3c001866f0042029417494bd02764004297805f1fd6166c6c582df14f228fc9d980d91846019c12b8d7e814b1b3c4c48b0f012e297452d8a5510bd025e01b800d062e03549284093a59a2c82048c0e7149902263678b60805f00bc0494083a2423fa2035c3ad00d501fe10d8bb880e70c0c0134071a0222af2034c0111c41018e16783170935018634686a880b3004470940578d121b2c0cf40538bd601da028c00f0029013e3388ab900834f1c007403d865e20e201cc1c71f1249ac85a400186861d743b9880b1fa23fa4020835d184e3d4c14780e50a960002015c2af27b1009e002800f00dd00966cb8abd114a09bc1e2400d8b0a1a4401a8021001e0b3c073821f1e7a17cc00d831705be00346c94001800240da00fc0010a9d0076000877c803744ac2c285f3003e50d49cb85a10d720acc35e801b006a1dbc78b8691004a08d401583e107ba415c2eb803d004e00e4183801d107500f61ee805117ba00c408b94b280731ae44d5837d215203e485f402b846e17cc2c280610ff9009e03a826d1d5e3a147588eb919be10e42fe8bf4804b17cc2c2801b22561dbc348937525120f7441d401f8d2244ac15083b100361dbc1e0887b23fa161441d8115021a4f6c001401d821a0b8a00dc5f31e09006609484de801f01dc00f8319000a2ed400d800f18fe006c00c81430bf6007c18c8005003a0b7c08386b90d7a06bc8af8021256e01d200ec01f063200149aa800f003600640a185fb003a0014175859b05823e848af862b004a056c6a5400f803600640a185fb003a007c18c8005001e))) (q (q (ReplayFast.packedGroup 6 0xbc11c8097009601f403580710d7218c423385dd1d9e0b942b08185048901ae030804b0d76021202bc06b0a31003e02e8063001e0184025807d00161aec35c805d00f61614059824110760b7c02b85b880ef01640498a46801f004c02e806300c201dc7698105090e120c00785de80ef01740318cc3008a018403b801f006e02a404e407798ca3b3403b8ed4816700d48654093855e00da042d0ef0109015e08c8fe680a3017c0284017802e024a003c057000d02c60608006815b084c00340a7802e0a6a052c0172789027e00b8fe2813b005c9664099802e026204dc0b1000d025e00b8214812b005c1294091802e1912046c017048d022e00b831a8113005c6b94085802e3d62040c01715b101fe00b8e8880fb005c9d1407ba862001a03cc01720a501d67ec800680e750640034071802e4102037c017041101ae00b8ddc80cf437c00340638d4e001a030c6cb000d017e345800680bb1a24003405b802e2a1202cc0171505015600b8a80809f005c4e3404d802e0d3a025c01703d1012600b8a8a808f17c40034045802e0b02021c017150d010600b8a88806b17dc0034033802e2902018c01714d500b616f800a805700cc0034029800e50640384027802e004c1a7401f802e004c1a7801e804700a4010c0510015007e84f8f208037005c52b4019800e1864365800b00a2088c0884013800e0c64005401181520e7a007c007047e1c8c3338df08017001c005800f0066001c00582cf0022532c8038129001e1a3400d84de8023001c008800b001e0b3c346801929fa004a00cc165000d0046003800b0452003a005c021003e00640088003069e001c97e82830015007e003801f25fa1b62010c0191dbd007e00385ab003e00640808027000e040400c8011004600842d580191dbe001c00f839502020b9c1aa83f1036e0e5c28f40278c660b9c76f402381023b7a010c01f0b5608fc48f401f802e0d3c00f4005800a0d3a00fc017002203349e28003003201640224019800e0404003909f059e0cec346830f000e003c167868d003653f42fb822900c21ae472092db0032370200ac017213d004600a80170022427a00ac015002f0404003401580220d3c76f4011a65a001a006c967000e49bc0078005069e014489981a724c601ec03e8cc311ee00a43458017017a02ec0b582e50cd6008ca24800d192e33544e0400d92ee08244f78ad902420722004c2df04f5001e00380290012244c9e38313064601440714009800e4f1c020800900ea0b0418f94cd014a002600393c70009001e00f800d004200dc00f8009000a0c5c00d810d0c4619f476c94090022001c02d8015015a1ef492490b901de1f6419d85430d76191c15483791f56452c3f685188043007c0048005062e0044003805b015a179c01a80490055007e01b80b9013a009c1a28009002200840868003000a007c986800700b60054056804b24922034338875f077e0392013c009002200840868003000a007c003805b015a017c0618b8b01c1008601b86230059001e0038037004218840138009023e0c5ca0380050022006c23c8e9302120152013c037004218840038009000a00b4086801f803e009a016c67d013a005400880ad012200d403783310ce21ba2003c021005a00c40238007019a3fba018c02d006e188404e801500120014056800300620cc41218f1708f230fc0264031802202cc05b834d012d001e01b8621005a05b404e801100120d640218047009e00c49cb800709324e948168e551a2e3a0c4008ed6809f00dc310809d0022002437e82a508f20a8c031804f01da027c037404f9d4a3c84121805c808f00b40048011013a00dc3108043000a0934018847922aa18c41f085f3264900c600880311d56090c0764043802212549af824d20d600c600a801100123c1c75583170486017407f402d80121b3c29d81e100424c4c01b8009008e00543108031005a0252018c0370c42027400a8011001202b405b810701ca027c198867f018642e418b811f185900b633f91ed23d100ae04a804f01a1005600481c5018a00142328014802300240028037015a004404d802b00de1a04016822306ca156403c810d017e179c311849f29a20d1404e402d812a00d4004803706ca156408680bf0c460d34001402b8012088ca034011810a00ac215801100fe14cc02180670116088c018802d09a653ba018c0311ad2135494640678012004403f861b04460af2021c61b04421802015c0370022005400480ad0056008404e83330f821f2461c806680570344008c61b001200147c780a70a820044035808d016a108a008c8cf06ea0dcc83182df0111002601a801101a201cc05690830ee6010c19b800906bd00460398011065e0272008c0c9018a00ac0398037002202b401a800f0ce21ef4405809d267e160c086402b80e600ac06480ad016e035c07b80750ce23e4a015c07300420cd401b862100560272064c09d006e008408580f900e60244310802a80230274008807281731884010401180de02e400880c5813614a401a4011859a0cbc1a780e9015a000c18f8c310f7a3eec3ae81c100221a046918c568173042c03a8037065e1c0c01040ad806e182c010408987f609ea022ce1318d2315c0ad90351a8100a601480b9000900a601480410db500a63458041011200a412e91a50206) (ReplayFast.packedGroup 5 0x1a0416682f30dc61d7c40987751aea4e1c4e8800700fd002e0048001023a31140098027002a01a4004c0370026000408e800f00420abc00e801720c2433c253804d002a002400f864319fe39ac726826303e6002a004c01300020474867804d001a4184154800f0012104c03c850b1b2e0094053802f04e5005e00e803700420abc154801300020474050863b0c86007c07d801700520d0c0658a3c802f1dbc0098bab1272324c0ab8016805300749a68000803b004c00e40218012070401b8013002a0d843b88f771aea031c531401d80d6019c773400f8012004c007883d05c90066000811d0196008c03b8045002601bc0268ebe802f360c31d8db2802351840aa91e4801700fca2a4001802e02b401b80130002002c03a8011009a0054793401180460714029801514ee0104562832f00210006000801700e60062000c023000201640218013002a477c015805a8003007453a802b0026008c1978ab1038a29844438abb059a00e48f487a30001007600e802b0046004c0108b3301562e5a010c02300762aba00ec1cf003a3f74010401d839e004c01b80670d760074266804b0a86319c3da87bf1eee1dec6138e7f270e2cda010c023038a004c0268037011a19c40e78a73065e00f43c98363157a0024711401d801234cc26682d8802f008c01b8013008a005c010800500e6071400a801d144600a40088a4a80530abc6178d26803b008c02c801b006200cc0218ca90091005e00b8033006e005c009801b0046184c015805b0cfe016425f813b005201b48f483390f421eac7bb87ad0e3613d427b815d02be15142a5854d00ca037c0ea872f003a0d1c31386c68053008c02c81c50a52026c02a4017804600ac00980371446005c30982af005a014498882f5005207148b2867117f101460158a5e805b008c01b8017055e184c5118045002600b4028806d14b9014601181c5013602c423c805101463b5a028c023038a02c42ad80510a522d5a028c023156202c45af402d80460abc309802b0686020c3288d270a420714030809b0226014200bc023144600ac0098037005a027c0538a3d0ce200e433f83430156381c00b853500c2026c5878137013100b6511802b008a004c01b805d15be1a04016405d806e004c0228a230cfe00b6011804d01020d747608d3f185e49743b9802d0c4218dc3de925b162a14a458640518046013409d8d81011601bc294806c8097017c20b851880474f1c011402f811e00243a5829f0c6a025406e915b01120184043400b80a2002a007c2f700150026023800b001e017403180610d72012c04b802f03120022017c01300ba018c03080a5001e)) (q (ReplayFast.packedGroup 2 0x16c29a84cd1b1e05548f185430095002e009800c8013001c009800100320024005800d80e602446c7400b80460484027811d038a010c008805b0a6a133402b4009800200640908007009e047400e800c800f004c00a80010032048401b80090026002c4cd8135023a001c006c535031d001e00989c3138a) (q (ReplayFast.packedGroup 1 0x40238013002a001400180af1e51000e000804708f100060018013009a008c003800100320484009804f0036005434080091336002c0e280430022) (ReplayFast.packedGroup 0 0x1006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30016 : (runProg 6 (evenMask 217) (s30016,get4 s30016 0) p30016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h90 h93 h94 h108 h109 h114 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30016 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4972 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z5772,Z1830,Z1830⟩,⟨(R Z2741 u61 61),Z7396,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z194,(R (R Z4153 u20 20) u84 84),Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5116 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6861,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7628 u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4455 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨Z2233,Z7008,Z2233,Z2233⟩,⟨Z3385,(R Z7762 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z677,(R (R Z4813 u76 76) u93 93),Z677,Z677⟩,⟨(R Z1658 u94 94),(R (R Z5517 u93 93) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2518 57),Z7239,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3974 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z907 90),Z5010,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1866 u108 108),(R Z5864 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2827 63),(R (R Z7457 u44 44) u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z290,(R (R Z4183 u20 20) u84 84),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6911,Z2047,Z2047⟩,⟨Z3104,(R (R Z7669 u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨Z453,Z4594,Z453,Z453⟩,⟨Z1461,(R Z5295 u120 120),Z1461,Z1461⟩,⟨Z2348,Z7053,Z2348,Z2348⟩,⟨Z3446,(R (R Z7787 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4847 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5556 u93 93) u120 120),Z1712,Z1712⟩,⟨(R (R u114 Z2607 114) u122 122),Z7275,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5060 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1949,(R (R Z6727 u44 44) u108 108),Z1949,Z1949⟩,⟨Z2891,Z7513,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z324 71),(R Z4243 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 Z3229 63),Z7703,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z515,(R Z4739 u76 76),Z515,Z515⟩,⟨Z1559,Z5433,Z1559,Z1559⟩,⟨(R u126 Z2394 126),(R Z7128 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R Z4904 u20 20) u84 84),Z758,Z758⟩,⟨(R u114 Z1754 114),(R Z5660 u120 120),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2644,Z7308,Z2644,Z2644⟩,Z3767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4130 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,(R (R Z5095 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1971,Z6830,Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4358 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5219 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2171,Z6983,Z2171,Z2171⟩,⟨Z3337,(R Z7739 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z599,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z599,Z599⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5470 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z7176,Z2463,Z2463⟩,⟨Z3579,(R (R Z7851 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z800,Z4926,Z800,Z800⟩,⟨Z1797,(R Z5714 u120 120),Z1797,Z1797⟩,⟨Z2663,Z7363,Z2663,Z2663⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4977 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u44 44),(R Z5784 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2772,Z7431,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R (R Z6870 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R (R Z7639 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4499 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5256,Z1384,Z1384⟩,⟨(R Z2239 u108 108),Z7019,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3413,(R Z7767 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z689,(R (R Z4819 u76 76) u93 93),Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5523 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7254 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨(R Z1870 u108 108),(R (R Z6217 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z2836 63),Z7472,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z294,Z4196,Z294,Z294⟩,⟨Z1182,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2056,Z6918,Z2056,Z2056⟩,⟨(R Z3119 u122 122),(R (R Z7683 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z472 90),Z4614,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1471 u61 61),(R (R Z5307 u117 117) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2365 62),(R (R Z7064 u44 44) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3455,(R (R Z7793 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R Z4857 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u50 50),Z5587,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7281,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4039 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z5064 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1953,(R (R Z6760 u44 44) u108 108),Z1953,Z1953⟩,⟨(R Z2902 u64 64),Z7531,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4316 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6962,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7717,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4748 u76 76) u120 120),Z538,Z538⟩,⟨Z1584,Z5443,Z1584,Z1584⟩,⟨(R u63 Z2411 63),Z7147,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3522,(R (R Z7827 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z771,(R (R Z4909 u20 20) u84 84),Z771,Z771⟩,⟨(R u114 Z1758 114),Z5670,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2648,Z7329,Z2648,Z2648⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R Z5100 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1975,(R Z6839 u28 28),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R (R Z7601 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4379 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5224 u93 93),Z1341,Z1341⟩,⟨(R (R Z2186 u108 108) u122 122),Z6991,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3352,(R Z7743 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4770 u76 76) u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1639,(R Z5491 u120 120),Z1639,Z1639⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7192 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3594⟩,⟨⟨(R Z807 u76 76),(R Z4934 u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1813,Z5723,Z1813,Z1813⟩,⟨Z2671,Z7367,Z2671,Z2671⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z4992,Z864,Z864⟩,⟨Z1850,Z5809,Z1850,Z1850⟩,⟨(R u62 Z2786 62),Z7443,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R Z6879 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R Z7650 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4539 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨(R u109 Z2334 109),(R (R Z7027 u44 44) u108 108),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3424,Z7775,Z3424,Z3424⟩⟩,⟨⟨(R Z702 u94 94),(R Z4836 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5535 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2590 114),Z7262,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3992 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5039 u120 120),Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z6533 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7483 u44 44) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,Z4208,Z298,Z298⟩,⟨Z1198,(R (R Z5150 u20 20) u84 84),Z1198,Z1198⟩,⟨(R Z2077 u120 120),Z6923,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3191 62),(R Z7691 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4702,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1509 62),(R Z5420 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7077,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3470,Z7801,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R Z4874 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1741 114),(R Z5614 u120 120),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2623,(R (R Z7288 u44 44) u108 108),Z2623,Z2623⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4052 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1960,(R (R Z6789 u44 44) u108 108),Z1960,Z1960⟩,⟨(R u57 Z2937 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4328,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5185 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2125 121),Z6970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7726,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5452,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u109 Z2428 109),(R (R Z7159 u44 44) u108 108),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3531,Z7842,Z3531,Z3531⟩⟩,⟨⟨Z779,(R (R Z4916 u20 20) u84 84),Z779,Z779⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨Z2655,(R Z7343 u28 28),Z2655,Z2655⟩,Z3808⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4140 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1121,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7612,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4411 u93 93) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5232 u93 93) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2207,Z2207⟩,⟨Z3372,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R Z4780 u76 76) u117 117),Z654,Z654⟩,⟨Z1649,Z5501,Z1649,Z1649⟩,⟨Z2490,Z7200,Z2490,Z2490⟩,Z3614⟩,⟨⟨Z811,Z4955,Z811,Z811⟩,⟨Z1817,(R Z5744 u120 120),Z1817,Z1817⟩,⟨(R u114 Z2694 114),Z7378,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3939,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z890 u20 20) u26 26) u50 50),Z5002,(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z1857,(R Z5843 u117 117),Z1857,Z1857⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7452 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z269,(R (R (R Z4178 u20 20) u84 84) u120 120),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,(R (R Z6897 u44 44) u108 108),Z2036,Z2036⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7656 u44 44) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),Z5275,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7035,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3437,Z7780,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z4842 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5544 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2598 114),Z7267,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4000 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5051 u117 117) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R (R Z6637 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2884,Z7503,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),Z4219,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R (R Z5155 u20 20) u84 84),Z1206,Z1206⟩,⟨(R Z2081 u120 120),Z6934,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7696 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z499,(R Z4722 u120 120),Z499,Z499⟩,⟨(R u62 Z1520 62),(R (R Z5428 u93 93) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2388 126),(R (R Z7103 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,(R (R Z7812 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4894 u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨Z2634,Z7295,Z2634,Z2634⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5090 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1965,(R Z6808 u28 28),Z1965,Z1965⟩,⟨(R u57 Z2945 57),(R (R Z7563 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4335,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1316 90),(R Z5208 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2157 u44 44),(R (R Z6978 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3326,Z7730,Z3326,Z3326⟩⟩,⟨⟨Z551,(R (R (R Z4758 u20 20) u76 76) u84 84),Z551,Z551⟩,⟨Z1606,(R Z5461 u120 120),Z1606,Z1606⟩,⟨(R Z2452 u127 127),(R (R Z7168 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩,⟨⟨Z784,Z4922,Z784,Z784⟩,⟨Z1791,(R Z5703 u117 117),Z1791,Z1791⟩,⟨Z2659,(R Z7356 u28 28),Z2659,Z2659⟩,Z3827⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4147 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R (R Z7623 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4434,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5237,Z1370,Z1370⟩,⟨Z2226,Z7003,Z2226,Z2226⟩,⟨Z3378,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z669,(R Z4800 u76 76),Z669,Z669⟩,⟨(R Z1653 u94 94),(R Z5511 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2502 u108 108),(R (R Z7223 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3618⟩,⟨⟨(R u1 Z825 1),(R Z4966 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5757 u117 117),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7388 u44 44) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z4974 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5779 u117 117),Z1831,Z1831⟩,⟨(R Z2743 u61 61),(R (R Z7407 u44 44) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4154 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R (R Z7629 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4458 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z5247,Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R Z7012 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3386,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z679,(R (R Z4814 u76 76) u93 93),Z679,Z679⟩,⟨Z1659,(R (R Z5518 u93 93) u120 120),Z1659,Z1659⟩,⟨(R Z2530 u50 50),(R (R Z7244 u44 44) u108 108),(R Z2530 u50 50),(R Z2530 u50 50)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3976 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 (R u90 Z908 90) 114),Z5014,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1867,(R Z5866 u120 120),Z1867,Z1867⟩,⟨(R u63 Z2830 63),Z7459,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z291,(R (R Z4184 u20 20) u84 84),Z291,Z291⟩,⟨(R u71 Z1174 71),(R (R Z5139 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,Z6912,Z2048,Z2048⟩,⟨Z3106,(R (R Z7674 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z461 u26 26),(R Z4608 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1464,Z5296,Z1464,Z1464⟩,⟨(R u62 Z2360 62),Z7055,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z7789,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z4852 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5557 u93 93),Z1723,Z1723⟩,⟨(R (R u114 Z2608 114) u122 122),Z7276,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5061 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1950,(R (R Z6744 u44 44) u108 108),Z1950,Z1950⟩,⟨Z2897,(R (R Z7518 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z325 71),(R Z4244 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5163 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2099 57),Z6950,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z3231 63),Z7704,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z518,(R Z4740 u76 76),Z518,Z518⟩,⟨(R u63 Z1560 63),Z5434,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2401,Z2401⟩,⟨Z3505,(R (R Z7823 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z764,(R (R Z4906 u20 20) u84 84),Z764,Z764⟩,⟨(R u114 Z1755 114),Z5661,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2645,Z7309,Z2645,Z2645⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4131 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,(R (R Z5097 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1972,Z6832,Z1972,Z1972⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4359 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2180,Z6987,Z2180,Z2180⟩,⟨Z3339,(R Z7740 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),Z5471,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7179,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3589⟩,⟨⟨Z804,Z4927,Z804,Z804⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨Z2664,Z7364,Z2664,Z2664⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4987 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,(R Z5786 u120 120),Z1845,Z1845⟩,⟨(R u62 Z2774 62),Z7439,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4164 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R (R Z6874 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z7641,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R Z2240 u108 108),Z7021,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3415,(R Z7768 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z691,(R (R Z4821 u76 76) u93 93),Z691,Z691⟩,⟨(R u1 Z1675 1),(R Z5525 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),(R Z7255 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z5025 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R (R Z6333 u44 44) u108 108),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7479 u44 44) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4199 u93 93),Z295,Z295⟩,⟨Z1186,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1186,Z1186⟩,⟨Z2061,Z6919,Z2061,Z2061⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7684 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4659 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1472 u61 61),(R Z5308 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2367 62),Z7070,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,Z7796,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R Z4861 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1736 u50 50),Z5608,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2613,(R (R Z7283 u44 44) u108 108),Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R (R Z5066 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z6764,Z1954,Z1954⟩,⟨(R Z2904 u64 64),(R (R Z7535 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5176 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6965,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),Z7722,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4749 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1585,Z5444,Z1585,Z1585⟩,⟨(R u63 Z2418 63),(R (R Z7148 u44 44) u108 108),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3524,(R (R Z7828 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z774,(R (R Z4910 u20 20) u84 84),Z774,Z774⟩,⟨Z1760,(R Z5677 u120 120),Z1760,Z1760⟩,⟨Z2649,Z7332,Z2649,Z2649⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1114,Z1114⟩,⟨Z1976,(R Z6840 u28 28),Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z7603,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4386 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,(R Z5225 u93 93),Z1352,Z1352⟩,⟨(R Z2187 u122 122),(R Z6993 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3353,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),(R Z4773 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨Z2482,Z7193,Z2482,Z2482⟩,Z3595⟩,⟨⟨Z808,Z4935,Z808,Z808⟩,⟨Z1814,(R Z5735 u120 120),Z1814,Z1814⟩,⟨Z2672,Z7369,Z2672,Z2672⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4995,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1851,(R (R Z5811 u117 117) u120 120),Z1851,Z1851⟩,⟨(R u62 Z2787 62),(R Z7444 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z247,(R (R (R Z4175 u20 20) u84 84) u117 117),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5128 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R Z6880 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),(R Z7651 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z5272,Z1392,Z1392⟩,⟨(R u109 Z2336 109),(R (R Z7031 u44 44) u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3425,Z7777,Z3425,Z3425⟩⟩,⟨⟨(R Z703 u94 94),(R Z4838 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2592 114),Z7263,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3653⟩⟩,⟨⟨⟨Z35,(R (R Z3995 u76 76) u93 93),Z35,Z35⟩,⟨Z954,Z5040,Z954,Z954⟩,⟨Z1924,(R (R (R Z6553 u28 28) u44 44) u108 108),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7484 u44 44) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4214,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1202,(R (R Z5152 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2078,Z6925,Z2078,Z2078⟩,⟨(R u62 Z3192 62),(R Z7692 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4711 u117 117) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1510 62),(R Z5421 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7078 u44 44) u108 108),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3471,(R (R Z7804 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4885 u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5618,Z1743,Z1743⟩,⟨Z2629,(R (R Z7289 u44 44) u108 108),Z2629,Z2629⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4067 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5071 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1961,Z6794,Z1961,Z1961⟩,⟨(R u57 Z2939 57),(R (R Z7557 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4330,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6972 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3318,(R (R Z7727 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z545,(R (R (R Z4755 u20 20) u76 76) u84 84),Z545,Z545⟩,⟨(R (R Z1603 u93 93) u127 127),Z5454,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u109 Z2429 109),(R (R Z7163 u44 44) u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3545,(R (R Z7843 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z780,(R (R (R Z4917 u20 20) u84 84) u117 117),Z780,Z780⟩,⟨Z1773,(R Z5698 u117 117),Z1773,Z1773⟩,⟨Z2656,Z7346,Z2656,Z2656⟩,Z3809⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4142 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R (R (R Z5106 u20 20) u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6845 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R (R Z7614 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R Z4416 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R Z5233 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2210 u44 44),(R Z6999 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R Z7752 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z657,(R (R Z4781 u76 76) u120 120),Z657,Z657⟩,⟨Z1650,(R (R Z5503 u117 117) u120 120),Z1650,Z1650⟩,⟨Z2495,(R Z7205 u28 28),Z2495,Z2495⟩,Z3615⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5747 u117 117) u120 120),Z1818,Z1818⟩,⟨(R u114 Z2695 114),Z7380,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z895 90),Z5005,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1860,(R (R Z5847 u117 117) u120 120),Z1860,Z1860⟩,⟨(R u126 Z2818 126),Z7453,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R (R (R Z4179 u20 20) u84 84) u120 120),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6901,Z2041,Z2041⟩,⟨(R (R Z3093 u28 28) u64 64),Z7657,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R Z4578 u120 120),Z436,Z436⟩,⟨Z1427,(R Z5281 u117 117),Z1427,Z1427⟩,⟨(R (R u109 Z2345 109) u125 125),Z7036,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3439,Z7781,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),(R Z4844 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2599 114),(R (R Z7268 u44 44) u108 108),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z5054 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R (R Z6673 u44 44) u108 108),Z1936,Z1936⟩,⟨Z2885,(R (R Z7508 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z320 71),Z4227,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),(R (R Z5158 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2082 u120 120),Z6937,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3202 126),Z7697,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z503,(R (R (R Z4733 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨Z1553,(R Z5429 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z7107,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3495,(R (R Z7813 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1750 114),Z5654,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2640,Z7298,Z2640,Z2640⟩,Z3762⟩⟩,⟨⟨⟨Z87,(R (R Z4122 u20 20) u84 84),Z87,Z87⟩,⟨Z1082,(R (R Z5091 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1966,(R (R Z6814 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z7566,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4342,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1317 90),Z5209,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2159 u44 44),Z6979,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3328,Z7732,Z3328,Z3328⟩⟩,⟨⟨Z557,(R (R (R Z4759 u20 20) u76 76) u84 84),Z557,Z557⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨Z2454,(R (R Z7169 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3572,Z7848,Z3572,Z3572⟩⟩,⟨⟨Z787,(R Z4923 u93 93),Z787,Z787⟩,⟨Z1793,(R Z5705 u120 120),Z1793,Z1793⟩,⟨Z2660,(R Z7357 u28 28),Z2660,Z2660⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4150 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7625,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4435,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,Z5242,Z1372,Z1372⟩,⟨Z2228,Z7004,Z2228,Z2228⟩,⟨Z3380,(R Z7757 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z673,(R Z4802 u76 76),Z673,Z673⟩,⟨(R Z1654 u94 94),(R Z5512 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2503 u108 108),(R Z7228 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3619⟩,⟨⟨(R u1 Z827 1),(R Z4967 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,Z5759,Z1824,Z1824⟩,⟨Z2732,Z7390,Z2732,Z2732⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4975 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5780 u120 120),Z1834,Z1834⟩,⟨(R Z2744 u61 61),(R Z7413 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4156 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5118 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z6865 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z7633 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4459 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1377,(R Z5254 u117 117),Z1377,Z1377⟩,⟨(R Z2237 u108 108),Z7016,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3388,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z680,(R (R Z4815 u76 76) u93 93),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5519 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7248 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z909 114),(R Z5017 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1868 u108 108),(R (R Z5869 u117 117) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2833 63),(R (R Z7464 u44 44) u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z292,Z4194,Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,(R (R Z6913 u44 44) u108 108),Z2053,Z2053⟩,⟨Z3115,(R (R Z7678 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z462,(R Z4610 u120 120),Z462,Z462⟩,⟨(R Z1469 u61 61),(R Z5303 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2362 62),Z7056,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R (R Z7791 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z4854 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,(R (R Z5568 u93 93) u117 117),Z1730,Z1730⟩,⟨(R (R u114 Z2610 114) u122 122),Z7278,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5062 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1951,Z6751,Z1951,Z1951⟩,⟨(R Z2899 u64 64),Z7520,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R (R Z5173 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2112 121),(R (R Z6955 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7708 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R Z4742 u76 76),Z519,Z519⟩,⟨(R u63 Z1566 63),Z5438,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),Z7139,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3519,Z7825,Z3519,Z3519⟩⟩,⟨⟨Z765,(R (R (R Z4907 u20 20) u84 84) u93 93),Z765,Z765⟩,⟨Z1756,Z5663,Z1756,Z1756⟩,⟨Z2646,Z7323,Z2646,Z2646⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4132 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1103,Z1103⟩,⟨Z1973,(R (R Z6835 u44 44) u108 108),Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z7597,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4362,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5222 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6988 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3341,(R Z7741 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1637,Z5476,Z1637,Z1637⟩,⟨(R (R Z2477 u44 44) u64 64),Z7181,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R Z805 u76 76),Z4928,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1805,Z5720,Z1805,Z1805⟩,⟨Z2665,Z7365,Z2665,Z2665⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,⟨(R u62 Z2780 62),(R (R Z7440 u44 44) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4170 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6876,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7647 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4527,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R Z5264 u117 117),Z1389,Z1389⟩,⟨Z2241,(R (R Z7023 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3417,(R (R Z7772 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5529 u93 93) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R Z7256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3983 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z5027,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u109 Z1902 109),(R Z6453 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7481,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4200 u93 93),Z296,Z296⟩,⟨Z1191,(R (R Z5146 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2067,Z6920,Z2067,Z2067⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7688 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4660 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1473 u61 61),(R Z5310 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2368 62),Z7073,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z7798,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4864 u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,Z5612,Z1739,Z1739⟩,⟨Z2619,Z7285,Z2619,Z2619⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4050 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5068 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1956,(R (R Z6775 u44 44) u108 108),Z1956,Z1956⟩,⟨(R u57 Z2933 57),Z7537,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4320,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z6967 u44 44) u108 108),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 Z3303 126),(R (R Z7723 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1600 u93 93),Z5445,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2420 63),Z7153,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3527,Z7832,Z3527,Z3527⟩⟩,⟨⟨Z775,(R (R Z4911 u20 20) u84 84),Z775,Z775⟩,⟨Z1768,Z5678,Z1768,Z1768⟩,⟨Z2651,Z7338,Z2651,Z2651⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4138 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1115,Z1115⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7604,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4387 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5230 u93 93),Z1358,Z1358⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6995 u28 28),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3355,(R Z7746 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z4774 u76 76),Z652,Z652⟩,⟨Z1641,(R Z5499 u117 117),Z1641,Z1641⟩,⟨Z2488,Z7195,Z2488,Z2488⟩,Z3596⟩,⟨⟨(R Z809 u76 76),(R Z4952 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨Z2674,Z7370,Z2674,Z2674⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3895 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4999 u120 120),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1854,(R Z5812 u117 117),Z1854,Z1854⟩,⟨(R u62 Z2792 62),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z267,(R (R (R Z4176 u20 20) u84 84) u117 117),Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z5129 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,⟨(R Z3069 u127 127),Z7652,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4542 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5273 u117 117),Z1393,Z1393⟩,⟨(R u109 Z2339 109),(R (R Z7032 u44 44) u108 108),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3427,(R (R Z7778 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z704 u94 94),(R Z4839 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5540 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2593 114),Z7265,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3996 u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5047 u117 117),Z958,Z958⟩,⟨Z1925,(R Z6557 u28 28),Z1925,Z1925⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7485 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u120 120),Z6926,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3193 62),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z493,(R (R Z4712 u117 117) u120 120),Z493,Z493⟩,⟨(R u62 Z1515 62),(R Z5422 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7083,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3472,(R (R Z7808 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4886 u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1744 114),(R Z5635 u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2632,Z7292,Z2632,Z2632⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1077,Z1077⟩,⟨Z1962,(R (R Z6802 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u57 Z2940 57),(R (R Z7561 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4332,Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6973,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3319,(R (R Z7728 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z547,(R (R (R Z4756 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨(R Z1604 u127 127),Z5457,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,Z7165,Z2434,Z2434⟩,⟨Z3546,(R (R Z7844 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z782,(R (R (R Z4918 u20 20) u84 84) u120 120),Z782,Z782⟩,⟨Z1787,(R Z5699 u120 120),Z1787,Z1787⟩,⟨Z2657,Z7348,Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4144 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6846 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7621,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4427,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1366 u28 28),Z5235,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2212 u44 44),Z7001,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,(R Z7753 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4782 u76 76),Z663,Z663⟩,⟨Z1651,(R Z5509 u93 93),Z1651,Z1651⟩,⟨Z2500,(R (R Z7211 u44 44) u108 108),Z2500,Z2500⟩,Z3616⟩,⟨⟨(R u1 Z817 1),Z4959,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5748 u117 117),Z1819,Z1819⟩,⟨Z2700,Z7383,Z2700,Z2700⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3963 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z897 114),(R Z5008 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1863,(R Z5850 u120 120),Z1863,Z1863⟩,⟨Z2825,Z7455,Z2825,Z2825⟩⟩,⟨⟨Z287,(R (R (R Z4180 u20 20) u84 84) u120 120),Z287,Z287⟩,⟨(R u71 Z1169 71),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,(R Z6907 u28 28),Z2042,Z2042⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7659,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,(R Z4579 u120 120),Z440,Z440⟩,⟨(R u90 Z1433 90),(R Z5282 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7037,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3443,Z7782,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4845 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R Z5548 u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2602 114),Z7273,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5058 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R (R Z6693 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2888,Z7510,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5160 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2083,Z6939,Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z7699,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z512,(R Z4734 u76 76),Z512,Z512⟩,⟨Z1554,Z5431,Z1554,Z1554⟩,⟨(R u126 Z2391 126),(R (R Z7114 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R (R Z7819 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4899 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1752 114),Z5656,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2642,Z7300,Z2642,Z2642⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4123 u20 20) u84 84),Z88,Z88⟩,⟨Z1088,(R (R Z5092 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1968,(R (R Z6825 u44 44) u108 108),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z7587,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4343,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1322 90),Z5212,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2160 u44 44),Z6980,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3333,(R Z7734 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5466,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2456,Z7172,Z2456,Z2456⟩,⟨Z3574,(R (R Z7849 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z794,Z4924,Z794,Z794⟩,⟨Z1794,Z5710,Z1794,Z1794⟩,⟨Z2661,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2661,Z2661⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4151 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7626,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4436,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5243 u117 117),Z1373,Z1373⟩,⟨Z2230,(R (R Z7005 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3382,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z675,(R (R Z4809 u76 76) u117 117),Z675,Z675⟩,⟨(R Z1655 u94 94),(R Z5514 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2505 u108 108),(R (R Z7234 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R Z4968 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z5770 u117 117),Z1825,Z1825⟩,⟨Z2735,Z7391,Z2735,Z2735⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4976 u93 93) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R (R Z5783 u117 117) u120 120),Z1837,Z1837⟩,⟨(R Z2745 u61 61),Z7421,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4161 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6867,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7634,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4462,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1378,(R Z5255 u120 120),Z1378,Z1378⟩,⟨(R Z2238 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3390,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z4817 u76 76) u93 93),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5521 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 (R u90 Z910 90) 114),(R Z5018 u120 120),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨(R Z1869 u108 108),(R (R Z6013 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2834 63),(R (R Z7470 u44 44) u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z293,Z4195,Z293,Z293⟩,⟨Z1177,(R (R Z5143 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2055,Z6916,Z2055,Z2055⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7682 u44 44) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4611 u120 120),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1470 u61 61),(R Z5304 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2364 62),Z7059,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R (R Z7792 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4856 u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R Z5569 u93 93) u120 120),Z1734,Z1734⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z7279 u44 44) u108 108),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4038 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5063 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1952,Z6757,Z1952,Z1952⟩,⟨(R Z2900 u64 64),(R (R (R Z7527 u28 28) u44 44) u108 108),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4315 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6957,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7714 u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4747 u76 76) u117 117),Z535,Z535⟩,⟨(R u63 Z1571 63),Z5441,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2409 63),(R (R Z7141 u44 44) u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3521,Z7826,Z3521,Z3521⟩⟩,⟨⟨Z770,(R (R Z4908 u20 20) u84 84),Z770,Z770⟩,⟨(R u114 Z1757 114),Z5665,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2647,Z7325,Z2647,Z2647⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1105,Z1105⟩,⟨Z1974,Z6838,Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7598,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4371 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5223 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6990,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3351,(R Z7742 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z629 109),(R Z4769 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1638,Z5479,Z1638,Z1638⟩,⟨(R (R Z2479 u44 44) u64 64),Z7185,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3593⟩,⟨⟨(R Z806 u76 76),(R Z4933 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1808,(R Z5722 u120 120),Z1808,Z1808⟩,⟨Z2666,(R (R Z7366 u44 44) u108 108),Z2666,Z2666⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z4991,Z859,Z859⟩,⟨Z1848,(R Z5807 u117 117),Z1848,Z1848⟩,⟨(R u62 Z2781 62),Z7442,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z6878 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4528,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5265 u120 120),Z1390,Z1390⟩,⟨(R u109 Z2325 109),Z7026,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z7774,Z3422,Z3422⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4824 u76 76) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5533 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2589 114),(R (R Z7261 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z5038 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1908 109),Z6497,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7482,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z297,Z4203,Z297,Z297⟩,⟨Z1197,(R (R Z5148 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2074,Z6921,Z2074,Z2074⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7689 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4663 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1504 62),(R Z5419 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7075,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3469,(R (R Z7799 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4872 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,(R Z5613 u117 117),Z1740,Z1740⟩,⟨Z2620,(R (R Z7287 u44 44) u108 108),Z2620,Z2620⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4051 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,Z6788,Z1957,Z1957⟩,⟨(R u57 Z2935 57),Z7538,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4326,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2123 121),Z6968,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),Z7724,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5451 u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2423 u45 45),(R (R Z7154 u44 44) u108 108),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3528,(R (R Z7838 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z777,(R (R Z4914 u20 20) u84 84),Z777,Z777⟩,⟨Z1770,(R Z5690 u120 120),Z1770,Z1770⟩,⟨Z2652,(R (R Z7339 u44 44) u108 108),Z2652,Z2652⟩,Z3806⟩⟩,⟨⟨⟨Z156,(R (R Z4139 u20 20) u84 84),Z156,Z156⟩,⟨Z1118,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z6843 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7608 u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4407 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),(R (R Z5231 u93 93) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2189,(R Z6996 u28 28),Z2189,Z2189⟩,⟨Z3357,(R Z7749 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z653,(R Z4777 u76 76),Z653,Z653⟩,⟨Z1642,(R Z5500 u120 120),Z1642,Z1642⟩,⟨Z2489,(R (R Z7198 u44 44) u108 108),Z2489,Z2489⟩,Z3613⟩,⟨⟨(R Z810 u76 76),Z4953,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1816,(R Z5743 u117 117),Z1816,Z1816⟩,⟨Z2683,Z7377,Z2683,Z2683⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z5000,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1856,(R Z5814 u120 120),Z1856,Z1856⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7450 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z268,(R (R (R Z4177 u20 20) u84 84) u120 120),Z268,Z268⟩,⟨(R u71 Z1163 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6892,Z2035,Z2035⟩,⟨Z3071,Z7654,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R Z4543 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),(R Z5274 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7033 u44 44) u108 108),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3428,Z7779,Z3428,Z3428⟩⟩,⟨⟨Z705,(R Z4840 u76 76),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5542 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2596 114),Z7266,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5048 u120 120),Z961,Z961⟩,⟨Z1928,Z6577,Z1928,Z1928⟩,⟨Z2879,Z7488,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z318 71),Z4218,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2080 u120 120),(R (R Z6928 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7695 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,(R Z4716 u117 117),Z496,Z496⟩,⟨(R u62 Z1516 62),(R Z5426 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),Z7084,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7810,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R Z4887 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1746 114),Z5636,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2633,Z7294,Z2633,Z2633⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4107 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,(R (R Z5089 u20 20) u84 84),Z1078,Z1078⟩,⟨Z1963,Z6806,Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R (R Z7562 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6976,Z2136,Z2136⟩,⟨Z3321,(R (R Z7729 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z548,(R (R (R Z4757 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),Z5459,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 Z2440 109),(R (R Z7167 u44 44) u108 108),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3547,(R (R Z7845 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z783,(R (R Z4919 u20 20) u84 84),Z783,Z783⟩,⟨Z1788,(R (R Z5702 u117 117) u120 120),Z1788,Z1788⟩,⟨Z2658,(R Z7355 u28 28),Z2658,Z2658⟩,Z3826⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4146 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z6852 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7622,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4428,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,Z5236,Z1369,Z1369⟩,⟨(R Z2213 u44 44),Z7002,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,(R Z7754 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z664,(R (R Z4799 u76 76) u93 93),Z664,Z664⟩,⟨Z1652,(R Z5510 u93 93),Z1652,Z1652⟩,⟨(R Z2501 u108 108),(R Z7217 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3617⟩,⟨⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5750 u120 120),Z1821,Z1821⟩,⟨(R u114 Z2706 114),(R (R Z7384 u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 (R u90 Z899 90) 114),(R Z5009 u120 120),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨(R Z1865 u108 108),(R (R Z5863 u117 117) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2826,Z7456,Z2826,Z2826⟩⟩,⟨⟨Z288,(R (R Z4182 u20 20) u84 84),Z288,Z288⟩,⟨(R u71 Z1171 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6909,Z2044,Z2044⟩,⟨Z3102,(R (R Z7663 u44 44) u108 108),Z3102,Z3102⟩⟩,⟨⟨Z444,Z4582,Z444,Z444⟩,⟨(R (R Z1445 u76 76) u84 84),Z5283,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z7049 u44 44) u108 108),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3445,(R (R Z7783 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4846 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z5549 u93 93),Z1706,Z1706⟩,⟨(R u114 Z2605 114),(R (R Z7274 u44 44) u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4014 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1948,(R (R Z6697 u44 44) u108 108),Z1948,Z1948⟩,⟨Z2890,(R Z7512 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5161 u20 20) u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z6941,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7701 u44 44) u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z514,(R Z4736 u76 76),Z514,Z514⟩,⟨(R u63 Z1557 63),Z5432,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2393 126),Z7119,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z7821,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4901 u76 76) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R Z5659 u117 117),Z1753,Z1753⟩,⟨Z2643,(R (R Z7303 u44 44) u108 108),Z2643,Z2643⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4124 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,(R (R Z5093 u20 20) u84 84),Z1100,Z1100⟩,⟨Z1969,(R Z6829 u28 28),Z1969,Z1969⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7588 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4356 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),Z5213,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2162 u44 44),(R Z6982 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3335,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5468,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2458,Z7173,Z2458,Z2458⟩,⟨Z3575,(R (R Z7850 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z798,Z4925,Z798,Z798⟩,⟨Z1796,(R Z5713 u117 117),Z1796,Z1796⟩,⟨Z2662,(R Z7360 u28 28),Z2662,Z2662⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4152 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R (R Z6859 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7627 u44 44) u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R Z5244 u120 120),Z1374,Z1374⟩,⟨Z2232,Z7007,Z2232,Z2232⟩,⟨Z3384,(R Z7761 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z676,(R Z4811 u76 76),Z676,Z676⟩,⟨(R Z1656 u94 94),(R Z5516 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2506 u108 108),Z7236,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3632⟩,⟨⟨(R u65 Z843 65),(R Z4969 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R Z5771 u120 120),Z1828,Z1828⟩,⟨(R Z2740 u61 61),(R (R Z7393 u44 44) u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30016 ok30016)
