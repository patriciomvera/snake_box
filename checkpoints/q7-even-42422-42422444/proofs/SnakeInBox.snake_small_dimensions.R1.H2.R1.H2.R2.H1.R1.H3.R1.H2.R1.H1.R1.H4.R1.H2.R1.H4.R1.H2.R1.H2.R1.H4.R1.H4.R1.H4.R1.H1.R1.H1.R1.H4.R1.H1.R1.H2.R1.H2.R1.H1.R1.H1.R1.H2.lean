import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 828759098391920660) (lf 90117)) (node (lf 53330676293657) (lf 123151745187864) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457193447558) (lf 1026937269984591924) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143526599) (lf 1103478675124649996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 3416479) (lf 8191246163922941165590) (lf 352267)) (node (lf 12416589961) (lf 1117021358502264856) (lf 12416589961) (lf 12416589961)) (node (lf 14966972615) (lf 1026920777310191670) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 6124994647185017716744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456905) (lf 9328754740) (lf 7305676355290286866468) (lf 11879456905)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 1080992560946430016) (lf 8120901719) (lf 8120901719)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 1026937272333533268) (lf 7674728336952530599984) (lf 10330573011789929414664)) (node (lf 104465551409306) (lf 1080958476085805100) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144037465621479582) (lf 1053967664244621398) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277079) (lf 7969732107153134878732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3391835) (lf 7453376399873705295892) (lf 1204359)) (node (lf 2886000675) (lf 125351036977176) (lf 2886000675) (lf 2886000675)) (node (lf 729157) (lf 1035947767908483124) (lf 729157) (lf 729157)) (node (lf 8121098343) (lf 1103500666968145956) (lf 8121098343) (lf 8121098343))) (node (node (lf 95118293049477) (lf 100064618266648) (lf 8191120065332397817882) (lf 95118293049477)) (node (lf 15772000427) (lf 954848888547082268) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 9372062982216054931510) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 6493947543058389352456) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161207443) (lf 128652189450292) (lf 8781532974780047196196) (lf 14161207443)) (node (lf 16174686353) (lf 94563100688428) (lf 16174686353) (lf 16174686353)) (node (lf 136354476007636) (lf 139646433149004) (lf 136354476007636) (lf 136354476007636)) (node (lf 16376496348) (lf 8191246156226359771144) (lf 16376496348) (lf 16376496348))) (node (node (lf 1286173) (lf 1144034160575987723) (lf 1071964475802632260) (lf 1286173)) (node (lf 12819292335) (lf 8634103141776224976940) (lf 12819292335) (lf 12819292335)) (node (lf 123710025212065) (lf 8634103167064992415834) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 909828289194442764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 7674566193072293806102) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 1008922871206674456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314768067) (lf 1053968763756265524) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 1103496271203270726) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 81605370723245044590002182) (lf 85765396856843) (lf 7305676353091263610912) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 85767007764508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1080980466318344256) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 1080963973643681803) (lf 7305766428382346068006) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 981901273039814740) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 774704900767711256) (lf 7674737351848366751806) (lf 720662262378037388)) (node (lf 13356277955) (lf 981884780365135924) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 9372026976508780085344) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 8191264172823892541452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3342703) (lf 909828289865531414) (lf 73735)) (node (lf 11745419427) (lf 1035947767908483096) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 1035927976698970166) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 8781280757807751200776) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 1026915282369413164) (lf 7453367399271520305184) (lf 1187857)) (node (lf 7449485359) (lf 954848888681562140) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1144034160575987776) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019663920054450) (lf 828755799051681800) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86871553228934) (lf 136347495432203) (lf 7305703380186586021930) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 94563771973676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 8855473099850629562452) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 7674521151578461880332) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 94563100622872) (lf 7969930296323065118788) (lf 10805829787)) (node (lf 6778691653) (lf 131948912050228) (lf 6778691653) (lf 6778691653)) (node (lf 125909316706469) (lf 9372063008604333998182) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 7231844334202947633172) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 891813891221798932) (lf 155659)) (node (lf 87046201075363972919787536) (lf 131948911951896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973270597) (lf 1117009263874179124) (lf 5973270597) (lf 5973270597)) (node (lf 135805726941351) (lf 1103496267310956556) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 3441023) (lf 8191291199919214952470) (lf 1400971)) (node (lf 101166211170440) (lf 774704902110019612) (lf 101166211170440) (lf 101166211170440)) (node (lf 6510223437) (lf 8412724203990356328502) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485287) (lf 7010438362724686807048) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027202705) (lf 119852807651339) (lf 7231916400593078714404) (lf 14027202705)) (node (lf 62125695688749) (lf 9371954881531346681884) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769429) (lf 1144046255204073536) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 7305766411889671651336) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404098780955983101962) (lf 126452897726550) (lf 8191246178216592326704) (lf 10404098780955983101962)) (node (lf 434221) (lf 8412697176895033917484) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 1053968763756265558) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 7305676342096147333132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3211615) (lf 7674755343157132083220) (lf 1335435)) (node (lf 11476967587) (lf 136347495432216) (lf 11476967587) (lf 11476967587)) (node (lf 5973352457) (lf 1144034160575987764) (lf 5973352457) (lf 5973352457)) (node (lf 925797) (lf 1103512761730449446) (lf 925797) (lf 925797))) (node (node (lf 774704907479523466) (lf 116557561364504) (lf 972878684917268506) (lf 774704907479523466)) (node (lf 1417261) (lf 1026906483658752028) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 123151745384512) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 7674539163777948139528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 136348502523956) (lf 8191291207615796346916) (lf 1220629)) (node (lf 3691405347) (lf 1008900880973856812) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1144037459110920268) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640414) (lf 7969930263337716285448) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888187405) (lf 1117015861950873696) (lf 1071965575314260038) (lf 18143888187405)) (node (lf 17114325151) (lf 8634112148975479734316) (lf 17114325151) (lf 17114325151)) (node (lf 123709890961617) (lf 9371981937213971415130) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 7305766414088694906892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 6493992586751244533782) (lf 9463472261)) (node (lf 125905692565667) (lf 1080980466318344216) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173196812426) (lf 1080992560946430004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407411962027) (lf 5460866824533992112136) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 85771235622940) (lf 8781442900588476366880) (lf 1433745)) (node (lf 130304007577765) (lf 1008892084880932892) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 123151745466432) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 8191093033839028895752) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 116557561364544) (lf 7674728331454972461094) (lf 116558232961156)) (node (lf 105015777091763) (lf 94563100786732) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 1080980466318360660) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489035404) (lf 85767007469592) (lf 7674755366246876266558) (lf 990879889489035404)) (node (lf 13624729795) (lf 1053942375476805684) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 5903633724897170210836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3424627) (lf 1071957876451164182) (lf 1122439)) (node (lf 15503646887) (lf 1053965465221333016) (lf 15503646887) (lf 15503646887)) (node (lf 6375989323) (lf 1144014369366474806) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 6124985639985762959368) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 7674737335355692335136) (lf 5435957261)) (node (lf 4228243495) (lf 8634031075386093895708) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1080987063388209216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 8781415865796572561416) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 116557292929100) (lf 972878685991010346) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 1116987273641558060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 9150639019429028773972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1026915279751708696) (lf 7674755370644922777670) (lf 10671579287)) (node (lf 125358554259650) (lf 5771984948) (lf 125358554259650) (lf 125358554259650)) (node (lf 1099004218327990436) (lf 1103458883646619656) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 7969714097152671875092) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 1071957876316946452) (lf 548899)) (node (lf 1008894837821505680) (lf 1008906378532012056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 663623) (lf 125351037157428) (lf 663623) (lf 663623)) (node (lf 1108016365720846502) (lf 1103489670912180246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 9059893259) (lf 7231844337501482516506) (lf 42334217805837)) (node (lf 58826892337187) (lf 8412490002516081475612) (lf 58826892337187) (lf 58826892337187)) (node (lf 132506252353743) (lf 8486529194683838267446) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485231) (lf 7674521149379438624776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 125351036878859) (lf 7969786163542802956324) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 9371972895929856196636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 1080980466318344268) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905708437720) (lf 7305793433487435923464) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671595675) (lf 131948912230411) (lf 891817192172601406) (lf 10671595675)) (node (lf 35738356211759) (lf 9150566939844758159404) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 1144042956669141078) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 8191120057635816423436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3375457) (lf 7969930269934786052116) (lf 1597603)) (node (lf 12013854883) (lf 123151745384472) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1080987063388209204) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1103500667370799146) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 123151744958475) (lf 7969885237237047148570) (lf 385041)) (node (lf 24741897609229) (lf 1116978477548339228) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 136347495530560) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 7010483398720960593928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190542357) (lf 100064618348598) (lf 855785095410728998) (lf 46731190542357)) (node (lf 1466531) (lf 1080958476085526572) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275482) (lf 1117018059967332428) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310388927) (lf 5534689831825006821388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223397517) (lf 1117018060974129252) (lf 999913478834339920) (lf 88521223397517)) (node (lf 4362592289) (lf 9150638997438796218412) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764496) (lf 8486529217773582450784) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326247) (lf 7674728317161321299980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 7305658333195195957270) (lf 10000375941)) (node (lf 125905692565637) (lf 123151745466392) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1144046255204073524) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690218) (lf 6051162634893771505672) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 94561490010123) (lf 909828290536620064) (lf 1695883)) (node (lf 1062946280693907620) (lf 1080949679992602652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 131948912230464) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 828753600028393480) (lf 2007251) (lf 2007251))) (node (node (lf 47830836387863) (lf 125353386082368) (lf 7969885243834116915238) (lf 47830836387863)) (node (lf 101717107859607) (lf 1008900880973955116) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 9150566961834990714964) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 5903633720499123699724) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 8191327250706466537534) (lf 4228128799)) (node (lf 15235375299) (lf 5100798004) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 9371999957110039068772) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 7674521155976508391444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3375481) (lf 8191210135125922136086) (lf 1122313)) (node (lf 12416508069) (lf 1035953265466703896) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 1026920777310109750) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 7305577260705321746440) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 7674755349754201849888) (lf 3288604689)) (node (lf 11879702695) (lf 981870486714236956) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1053967664244621376) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7674638242969750470664) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 125353386082380) (lf 8191291210914331230250) (lf 48930482233367)) (node (lf 12819259563) (lf 8265096202707324796972) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862875) (lf 9372062998708729348180) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 7231844329804901122060) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 1116987273641295896) (lf 7969930297422576746566) (lf 14966579351)) (node (lf 1026937276495052932) (lf 126450682921012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913024039) (lf 134702523547656) (lf 6913024039) (lf 6913024039)) (node (lf 3342663) (lf 6493992585651732906004) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 7453367392674450538516) (lf 1204357)) (node (lf 123156108116112) (lf 116553870213144) (lf 123156108116112) (lf 123156108116112)) (node (lf 581641) (lf 136347495612468) (lf 581641) (lf 581641)) (node (lf 9076870067985174806694) (lf 1103475378200330276) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136196747268) (lf 85771235328024) (lf 7453223280784909303834) (lf 81000834017453136196747268)) (node (lf 11745468587) (lf 9150359765465805717532) (lf 11745468587) (lf 11745468587)) (node (lf 131955422773392) (lf 8855473083357955145782) (lf 131955422773392) (lf 131955422773392)) (node (lf 9372026984762366017710) (lf 5903651732698609958920) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 126453166161972) (lf 7674701308757696561188) (lf 12013707411)) (node (lf 16174686383) (lf 9371999917527620468764) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 123151745466444) (lf 8120901657) (lf 8120901657)) (node (lf 136905573990584) (lf 8191237149027105013768) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14698127515) (lf 1026940568519524363) (lf 909834889216999492) (lf 14698127515)) (node (lf 11732417495893667069982) (lf 8855446056262632734764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 8412724223781565628506) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211553) (lf 7453277316283856453644) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 828750302432985110) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 136347495530520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1053967664244621364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 134704671424600) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647179) (lf 131950455947288) (lf 7674584212968361459744) (lf 647179)) (node (lf 3020201997) (lf 7822239228152575868956) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 1008922871206674496) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919390896) (lf 7674566185375712411656) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83417800140907063963435012) (lf 1008906378532012043) (lf 936849888703545382) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 819749695282135084) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 1144042956669141068) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204243271870) (lf 6124985642184786214924) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 121506572230797) (lf 1080992560946429963) (lf 7305793463174249873470) (lf 121506572230797)) (node (lf 1597507) (lf 100059853537332) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 9371981940512506298464) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260715) (lf 7674737324360576057356) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 7969786155846221561878) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 131948912230424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 100061330014262) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177963) (lf 7231754255613330292744) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 94567328645164) (lf 7305766425083811184672) (lf 1433759)) (node (lf 1433647) (lf 1026906483658948636) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1026940568519524416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023603) (lf 7674593206973476683784) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 126453166161984) (lf 8781587019075087368230) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1080958476085624876) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 8855464092651374805076) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 828744804203675660) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1116978477548142616) (lf 8781541999571487998020) (lf 6375596059)) (node (lf 5704818755) (lf 123151745286196) (lf 5704818755) (lf 5704818755)) (node (lf 55531981545509) (lf 9150639029324633423974) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 7453178241490100633620) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 7969876227838769135638) (lf 79174032212100)) (node (lf 12416508041) (lf 1053968763756265496) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 8412670160794827784246) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 8191020976244990836744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715085) (lf 9060220980) (lf 6272640672762163413028) (lf 10805715085)) (node (lf 12819226795) (lf 1144000075715493916) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 1053968763756265536) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 882806691161735176) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945329673) (lf 131948912148491) (lf 7305766433879904206896) (lf 48929945329673)) (node (lf 12752142506) (lf 9371900847131911159852) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 1026943867054456918) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227925) (lf 8191075021639542636556) (lf 3227925) (lf 3227925))) (node (node (lf 18143888220177) (lf 5100699672) (lf 8781650087062056714310) (lf 18143888220177)) (node (lf 98531217821735768159698950) (lf 139646433067060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 1103500665089097736) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 7674593213570546450452) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 7674638249566820237332) (lf 155653)) (node (lf 87045020344130017658339344) (lf 125351036878872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126457663250566) (lf 1035944469373550644) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407143526567) (lf 134702523580428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 3359103) (lf 8781541974282720559126) (lf 614411)) (node (lf 828759099600830600) (lf 1144042956669141016) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714439) (lf 1116992771199778870) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 6272568599774962565128) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 116553870114827) (lf 7453250307880231714852) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 8486511165991677591580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401625) (lf 1117021358502264896) (lf 5973401625) (lf 5973401625)) (node (lf 16712130743) (lf 999900281473581064) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421454856) (lf 1053958868151468043) (lf 8191237171017337569328) (lf 10330573015638421454856)) (node (lf 532533) (lf 1116987273641639980) (lf 532533) (lf 532533)) (node (lf 9371954918371161129118) (lf 1080989262411497558) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3440987) (lf 7674737328758622568468) (lf 1335431)) (node (lf 3422871587) (lf 126450682822680) (lf 3422871587) (lf 3422871587)) (node (lf 5973254153) (lf 1053962166686400564) (lf 5973254153) (lf 5973254153)) (node (lf 925799) (lf 134702523793446) (lf 925799) (lf 925799))) (node (node (lf 6346382602072256233604) (lf 9060220952) (lf 7453277323980437848090) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 85767678754844) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 116553870311488) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 7231817306008113594376) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 131950455947316) (lf 7674737337554715590692) (lf 12013756563)) (node (lf 1080961229026328720) (lf 954857684640104492) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16644776148) (lf 1035947767908483148) (lf 16644776148) (lf 16644776148)) (node (lf 2089087) (lf 8781541966586139164680) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 936857586492899398) (lf 18143888236565)) (node (lf 12819292319) (lf 8855464070661142249516) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179345) (lf 9150612001129799385178) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 936849886958714892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 7969714098252183502870) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1026937269984591896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 981897982089117834) (lf 1080990361923141684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407546245291) (lf 1103500669249847366) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187979) (lf 85771235524636) (lf 7305703374689027883040) (lf 1187979)) (node (lf 130303739125925) (lf 954848888547180572) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237843) (lf 1117009263874179136) (lf 121510599237843) (lf 121510599237843)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 85771907383428) (lf 5100797963) (lf 7674701309857208188966) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 1008922871206690900) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084564) (lf 85765396856856) (lf 7969885257028256448574) (lf 990879889489084564)) (node (lf 13624713411) (lf 1008906378532012084) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 8781559983183671934988) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3482023) (lf 936849887629803542) (lf 188423)) (node (lf 15503515811) (lf 1144034160575987736) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1053942375476887606) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 5534689829625983565832) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 7674728328156437577760) (lf 1140957193)) (node (lf 3154468903) (lf 8043735265026314502172) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1026943867054456896) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 7305676339897124077576) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 136348770959424) (lf 7674638261661448142890) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 981879282807177260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 9150621005030519259220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 6125012663782550487052) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 954857684640038936) (lf 8191291225207982391364) (lf 10805829783)) (node (lf 55531042086981) (lf 136347495432244) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 9150666053121420951658) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506497) (lf 7305631310497920057364) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 936849887495585812) (lf 286731)) (node (lf 123705863954589) (lf 136347495333912) (lf 123705863954589) (lf 123705863954589)) (node (lf 581701) (lf 1144030862041055284) (lf 581701) (lf 581701)) (node (lf 131407143297191) (lf 1103472078591655956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 3473791) (lf 8781587010278994346006) (lf 1663115)) (node (lf 101166882275464) (lf 774704902915325980) (lf 101166882275464) (lf 101166882275464)) (node (lf 7583965261) (lf 8486511180285328752694) (lf 7583965261) (lf 7583965261)) (node (lf 131407411994831) (lf 7231799291609604079624) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7674638256168252833928) (lf 119856096297012) (lf 7305703376888051138596) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 8486529180390187106332) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 1144050653250650176) (lf 53332287332377) (lf 53332287332377)) (node (lf 2039929) (lf 7674701293364533772296) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 126453166162006) (lf 8191291214212866113584) (lf 85232590831888008332066826)) (node (lf 434205) (lf 8486484153190006341676) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 1080990361923141718) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3277151) (lf 7969903248337021779988) (lf 1597579)) (node (lf 12013838499) (lf 139646432968728) (lf 12013838499) (lf 12013838499)) (node (lf 663561) (lf 1026943867054456884) (lf 663561) (lf 663561)) (node (lf 991333) (lf 1103478677137915946) (lf 991333) (lf 991333))) (node (node (lf 774704907278172292) (lf 9060401176) (lf 7674701303260138422298) (lf 774704907278172292)) (node (lf 26941055131685) (lf 1035913683047710748) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 125351037075520) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 6125039683181291503624) (lf 7583965233) (lf 7583965233))) (node (node (lf 46730922074131) (lf 136347495333899) (lf 828755801064947750) (lf 46730922074131)) (node (lf 1499315) (lf 1026915279751774252) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 1035953265466703948) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640382) (lf 8191291192222633558024) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830101) (lf 1144037459110920203) (lf 936859785516154954) (lf 2214830101)) (node (lf 140200551833775) (lf 8855473077860397006892) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890961569) (lf 9371999951612480929882) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 7453340366678639755276) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 7231862349700968775702) (lf 10000343173)) (node (lf 11611185285) (lf 1117009263874179096) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 1117021358502264884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 5534653800828964536328) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 85767007469579) (lf 855785095008075808) (lf 1695889)) (node (lf 130304007577741) (lf 1026906483658850332) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 125351037157440) (lf 121510599237829) (lf 121510599237829)) (node (lf 1666396739890462770) (lf 8781388844198808289288) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558702747780) (lf 9060401216) (lf 8781532975879558823974) (lf 116558702747780)) (node (lf 101717107957911) (lf 954857684640202796) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 1117009263874195540) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326211) (lf 7969660049559096819724) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 954848888546885656) (lf 7969930293024530235454) (lf 1302559)) (node (lf 14161600707) (lf 1080963973643681844) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 6493929535256949604372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3473779) (lf 7305766419586253045782) (lf 1237127)) (node (lf 127005875298467) (lf 1080987063388209176) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 954863182198439990) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 6493920521460625080328) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 1080958476085461003) (lf 7969885240535582031904) (lf 2214731785)) (node (lf 7449468967) (lf 8855392004271011168284) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1117015860944044096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 7231916385199915925512) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 9060401228) (lf 7453367404769078444074) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1144008871808434220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424395685918) (lf 9371999948313946046548) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1035922479140667416) (lf 7969903275824812474438) (lf 12819095707)) (node (lf 116561454579844) (lf 119852807847988) (lf 116561454579844) (lf 116561454579844)) (node (lf 9003074083391570215076) (lf 1103463281693196296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 8191075026037589147668) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7453340371076686266388) (lf 77978150488493595035746308)) (node (lf 123156108132508) (lf 1026920777309929496) (lf 123156108132508) (lf 123156108132508)) (node (lf 5436399625) (lf 126450683002932) (lf 5436399625) (lf 5436399625)) (node (lf 1071983720075411622) (lf 1103490770423824406) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 9060401163) (lf 7305631313796454940698) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 8486276978811053899804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353681) (lf 8855464076158700388406) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 7969669054559328321544) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 125353654517812) (lf 936849888569327652) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 8855473069064303984668) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120967257) (lf 1117009263874179148) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437688) (lf 7453367386077380771848) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407194837147) (lf 136348502523990) (lf 936853188446388286) (lf 120407194837147)) (node (lf 69823350956087) (lf 9371927868729675431980) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315920) (lf 1117024657037197398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293467) (lf 8781415867995595816972) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 8191291198819703324692) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 125351037075480) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1117015860944044084) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 134703329247300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 125353386082328) (lf 7674755346455666966554) (lf 647185)) (node (lf 3020251149) (lf 1144000075715215388) (lf 3020251149) (lf 3020251149)) (node (lf 981901281160872082) (lf 139646433067072) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132507057660081) (lf 7231844327605877866504) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46730922074117) (lf 100060658843659) (lf 882806693175001126) (lf 46730922074117)) (node (lf 1466515) (lf 1116987273641361452) (lf 1466515) (lf 1466515)) (node (lf 1558297154224209946) (lf 1144039658134208588) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204310257855) (lf 5682263784414951669772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506840682651) (lf 1117018061242564708) (lf 1071971072872398928) (lf 121506840682651)) (node (lf 35738356162593) (lf 9371999926323713490988) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 8634103170363527299168) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 7969876222341210996748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 7674593214670058078230) (lf 11074117765)) (node (lf 1026915284114751620) (lf 125351037157400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1144050653250650164) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 6124949611188743929864) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 94567328546860) (lf 936849888300892192) (lf 1302663)) (node (lf 1062946280693907596) (lf 1116978477548437532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 136347495612480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007219) (lf 7231871349203642138632) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 125351036977163) (lf 8191246172719034187814) (lf 47832447000599)) (node (lf 135802102669463) (lf 1026915279751872556) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 9371927890719907987540) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1035913683047514136) (lf 7674737355146901635140) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 116553870213172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 9150666049822886068324) (lf 15772442787) (lf 15772442787)) (node (lf 3506487) (lf 7969669061156398088212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677860873) (lf 3408249) (lf 7305793441184017317910) (lf 1677860873)) (node (lf 11208532105) (lf 1080989262411497496) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1035927976699068470) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 7453151213295266594824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 1144008871808172043) (lf 8191291205416773091360) (lf 5436088337)) (node (lf 12819243183) (lf 1008892084881113116) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 1080989262411497536) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 7969786148149640167432) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346057) (lf 125351037075467) (lf 936849889374634032) (lf 48929945346057)) (node (lf 12819259547) (lf 8634031084182186917932) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195679) (lf 1026940568519524438) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 7305631306099873546252) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 1144008871808172056) (lf 8191291226307494019142) (lf 14966841503)) (node (lf 125358554259588) (lf 128649974612020) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449927751) (lf 1103489669972656136) (lf 7449927751) (lf 7449927751)) (node (lf 3375433) (lf 7231862348601457147924) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7674728321559367811092) (lf 1335429)) (node (lf 1335331) (lf 5771886616) (lf 1335331) (lf 1335331)) (node (lf 5973352517) (lf 139646433148980) (lf 5973352517) (lf 5973352517)) (node (lf 7584145509) (lf 1103478676735262756) (lf 7584145509) (lf 7584145509))) (node (node (lf 86321394720901) (lf 94567328481304) (lf 828753601236353050) (lf 86321394720901)) (node (lf 129204361732267) (lf 819740897712701468) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670224) (lf 8855491097756464660534) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 6051225685288554807304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 128649974415367) (lf 7305793448880598712356) (lf 14161191059)) (node (lf 11879686289) (lf 9150666010240467468316) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 126450683002956) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007277) (lf 7453376393276635529224) (lf 2007277) (lf 2007277))) (node (node (lf 14698143899) (lf 1053962166686400523) (lf 936856486981271620) (lf 14698143899)) (node (lf 11732696719620923834398) (lf 9150593961442522431532) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401054597152) (lf 8486511200076538052698) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 7969786150348663422988) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7010483406417541988374) (lf 2483101701)) (node (lf 1351717) (lf 139646433067032) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1080989262411497524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 1103490773510832196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385031) (lf 136348502523928) (lf 828753601639006240) (lf 385031)) (node (lf 97318390292645) (lf 8264961085922410414108) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 1026937269984591936) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507124760752) (lf 7969714090555602108424) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83418980732527781374738436) (lf 1035927978913873974) (lf 972878685722574886) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 7822239236948668891180) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733373595) (lf 1117024657037197388) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204243140798) (lf 6272559594774731063308) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223348365) (lf 1117021359777448042) (lf 7674728344649111994430) (lf 88521223348365)) (node (lf 4765294659) (lf 100060658843700) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 9150639026026098540640) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 7969885229540465754124) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 855785094336987158) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 136347495612440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 981884780365217846) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726117) (lf 7305541231908302716936) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 94563100622859) (lf 7674701306558673305632) (lf 1695903)) (node (lf 3288719403) (lf 1080949679992700956) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 1035947767908483136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 128649974513675) (lf 8191327237512327004198) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 1116987273641459756) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 9150611997831264501844) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7231799293808627335180) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1144000075715018776) (lf 7674755369545411149892) (lf 4228112407)) (node (lf 55531042021443) (lf 125351036977204) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778560549) (lf 9371999958209550696550) (lf 6778560549) (lf 6778560549)) (node (lf 3277119) (lf 7674539170375017906196) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 3506553) (lf 7453376400973216923670) (lf 1138699)) (node (lf 12416589989) (lf 1080990361923141656) (lf 12416589989) (lf 12416589989)) (node (lf 13893198023) (lf 8486457137089800208438) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 8781316786604770230280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 4295393291) (lf 828753601907441700) (lf 11879456909)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 1080990361923141696) (lf 6510288983) (lf 6510288983)) (node (lf 7986798647) (lf 891813890416492552) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 136348770959436) (lf 7674701315354766327856) (lf 48930482233353)) (node (lf 12752142490) (lf 981879282807259180) (lf 12752142490) (lf 12752142490)) (node (lf 140202699612319) (lf 1035951066443415638) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 7231862344203410636812) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 116553870114840) (lf 7969930299621600002122) (lf 35736342732825)) (node (lf 127007486173379) (lf 116554004594740) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808365607) (lf 1103463281961631756) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 6494019607249497178132) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 855785094202769428) (lf 286725)) (node (lf 87046200935750735069642768) (lf 126450682724376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 1053958868151468084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 1103489670241091596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 3383707) (lf 7674755344256643710998) (lf 1155211)) (node (lf 101166882275492) (lf 1117024657037197336) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040845519) (lf 1144014369366655030) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 6493929528659879837704) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879587985) (lf 116557561364532) (lf 7674611236765148987428) (lf 11879587985)) (node (lf 1450033) (lf 8634085118581622439964) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 1144042956669141056) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783975) (lf 1071957875511640072) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573015638421438472) (lf 123154362794070) (lf 7674737344151785357360) (lf 10330573015638421438472)) (node (lf 532525) (lf 1144008871808516140) (lf 532525) (lf 532525)) (node (lf 1144037465621381278) (lf 1117018059967332438) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408153) (lf 8191102043237306908684) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3473755) (lf 7969885233938512265236) (lf 1597575)) (node (lf 6644097059) (lf 128649974513688) (lf 6644097059) (lf 6644097059)) (node (lf 565257) (lf 1080983764853276724) (lf 565257) (lf 565257)) (node (lf 991335) (lf 1103489671985922086) (lf 991335) (lf 991335))) (node (node (lf 702640716170477700) (lf 9060319256) (lf 882806692369694746) (lf 702640716170477700)) (node (lf 15771984035) (lf 981870486713958428) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 5771984960) (lf 6107603027) (lf 6107603027)) (node (lf 7584211025) (lf 7305604282303086018568) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 131948911951883) (lf 8191246171619522560036) (lf 14161240211)) (node (lf 1466419) (lf 94563771777068) (lf 1466419) (lf 1466419)) (node (lf 16644833497) (lf 1144034160575987788) (lf 16644833497) (lf 16644833497)) (node (lf 69826975096895) (lf 7674755336560062316552) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 18143888236557) (lf 1053965465221333003) (lf 972886383511928902) (lf 18143888236557)) (node (lf 17114325175) (lf 9150611975841031946284) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179297) (lf 9371972930014716657754) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 972878683977744396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 8191075027137100775446) (lf 4630683653)) (node (lf 11611185315) (lf 1035944469373550616) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 1117019159478976564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307900137643) (lf 1103512763877933126) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187975) (lf 85770967187484) (lf 7674638256163890004000) (lf 1187975)) (node (lf 130303739125901) (lf 85767678853148) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 1144030862041055296) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 116557292929088) (lf 8781505954281794551846) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 8855256905078282829868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 1026937269984608340) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084556) (lf 819740897712504856) (lf 8191246185913173721150) (lf 990879889489084556)) (node (lf 14161584323) (lf 1026920777309929524) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 8634112179761805312100) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 8191291194421656813580) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3359091) (lf 972878684648833046) (lf 319495)) (node (lf 12282355879) (lf 1026943867054456856) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 1080963973643763766) (lf 7449747535) (lf 7449747535)) (node (lf 1080994218402152620) (lf 5682263782215928414216) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2214731789) (lf 1053936879865249836) (lf 8191237162221244547104) (lf 2214731789)) (node (lf 4228243499) (lf 8412670146501176623132) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 1035951066443415616) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269))) (node (node (lf 100066162565254) (lf 139646432968711) (lf 7969786166841337839658) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 1008900880974053420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 9371981933915436531796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 6272586616372495335436) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 981879282806915096) (lf 8781587035567761784900) (lf 12819112095)) (node (lf 125908377182403) (lf 139646432968756) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 9372063010803357253738) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522881) (lf 7453205263087864905748) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 972878684514615316) (lf 548875)) (node (lf 123705863938193) (lf 139646432870424) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294601) (lf 119852807929908) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 1103478675661520916) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3506559) (lf 8191327228716233981974) (lf 1155085)) (node (lf 101166882259080) (lf 7822194192156302082076) (lf 101166882259080) (lf 101166882259080)) (node (lf 62128917192781) (lf 9150593966940080570422) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 7305586267904576503816) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 123154362794036) (lf 7453277329477995986980) (lf 1204243)) (node (lf 62125695672337) (lf 8855464061865049227292) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901717) (lf 1035944469373550668) (lf 8120901717) (lf 8120901717)) (node (lf 206716307161176) (lf 7969849198544423469064) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10404368998033204142090) (lf 128649974693899) (lf 8191327243009885143088) (lf 10404368998033204142090)) (node (lf 368669) (lf 8634058105779951190060) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 1144040757645852758) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 7674611223571009454092) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3318163) (lf 8191264177221939052564) (lf 1335443)) (node (lf 15235063971) (lf 116553870311448) (lf 15235063971) (lf 15235063971)) (node (lf 729097) (lf 1035951066443415604) (lf 729097) (lf 729097)) (node (lf 991345) (lf 1103489672254357546) (lf 991345) (lf 991345))) (node (node (lf 139275) (lf 119855827861528) (lf 7674728324857902694426) (lf 139275)) (node (lf 26941055131661) (lf 1053928081825628188) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 126450682921024) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 6493974564656153624584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801122323) (lf 136348770959412) (lf 828759099599880230) (lf 46732801122323)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1053967664244621388) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884563509310) (lf 8191327221019652587528) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946329101) (lf 1080989262411497483) (lf 972888582535184458) (lf 1946329101)) (node (lf 140200551833759) (lf 9371981911925203976236) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890896033) (lf 9150666044325327929434) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 7674701295563557027852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 7674584207470803320854) (lf 11074084997)) (node (lf 15369347237) (lf 1144030862041055256) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 1144042956669141044) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 5682227753418909384712) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 954848892238331932) (lf 882806692772347936) (lf 1302667)) (node (lf 130303739076749) (lf 1035913683047809052) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 126450683002944) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023669) (lf 6272640657369000624136) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 119852807749643) (lf 7453376409769309945894) (lf 1237015)) (node (lf 105015777091751) (lf 94563771875372) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 8265123246295321624660) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 85767678558232) (lf 8191291221909447508030) (lf 2214846491)) (node (lf 15235342531) (lf 1116992771199516724) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 8855491123045232099428) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3506547) (lf 7674701301061115166742) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1117015860944044056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 100061330112566) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 828743704423596040) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 1080958477897957420) (lf 8191246169420499304480) (lf 3288473609)) (node (lf 7449600047) (lf 9150539909450900865052) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 1144037459110920256) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 7305703361494888349704) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 119852807847947) (lf 7674737340853250474026) (lf 48929945346069)) (node (lf 16711622839) (lf 954857684774584364) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 9150666041026793046100) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 7674539165976971395084) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1053936877918584856) (lf 8191264204709729747014) (lf 14966579355)) (node (lf 125357547602052) (lf 123151745384500) (lf 125357547602052) (lf 125357547602052)) (node (lf 1099008066820014244) (lf 1103464381204840456) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260743) (lf 8781370836397368541204) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7674701299961603538964) (lf 1106053)) (node (lf 1008894837821505680) (lf 1080963973643681816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 729159) (lf 128649974693940) (lf 729159) (lf 729159)) (node (lf 1108012517094375590) (lf 1103489671583268896) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000833945388945089052676) (lf 85763786211335) (lf 7453205266386399789082) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8633850931400998748188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430990) (lf 9150611981338590085174) (lf 131956429430990) (lf 131956429430990)) (node (lf 140203773452463) (lf 8191029983444245594120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 126452897726516) (lf 972878685588357156) (lf 10134659219)) (node (lf 11879702701) (lf 9371981903129110954012) (lf 11879702701) (lf 11879702701)) (node (lf 6510288921) (lf 1144030862041055308) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521802424) (lf 7674728314962298044424) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537361555) (lf 139646433148939) (lf 972881985465417790) (lf 10537361555)) (node (lf 69823216672815) (lf 8486511174787770613804) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 1144046255204073558) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326235) (lf 828759097855049740) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3440993) (lf 8781587009179482718228) (lf 1089541)) (node (lf 12013887651) (lf 126450682920984) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1144037459110920244) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 134703463465030) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 126452897726488) (lf 6272631663363885400096) (lf 253963)) (node (lf 26941055082509) (lf 819740898383806492) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 116554004594752) (lf 1744981) (lf 1744981)) (node (lf 132507124990160) (lf 7305631303900850290696) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801155093) (lf 954863182198259723) (lf 891813892429758502) (lf 46732801155093)) (node (lf 3557072917) (lf 1144008871808237612) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1117019159478976588) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140203773386943) (lf 5903624713299868942348) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 1080990363735162982) (lf 999917876880851032) (lf 86322065875085)) (node (lf 4362477601) (lf 9150666019036560490540) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714698912) (lf 9150612004428334268512) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 8191237151226128269324) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 6494019608349008805910) (lf 13221601413)) (node (lf 1368103) (lf 126450683002904) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 100060658925622) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1062978719843958954) (lf 6272523563778688778248) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 819749699509993516) (lf 972878685319921696) (lf 1433735)) (node (lf 1062944631225090188) (lf 1144000075715313692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 139646433148992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023651) (lf 7305658325498614562824) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 126452897726528) (lf 8781559997477323096102) (lf 47832446984211)) (node (lf 105015642841255) (lf 1035922479140831276) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1053928081825431576) (lf 7969885260326791331908) (lf 2080595991)) (node (lf 1613893) (lf 5771886644) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 9372026978707803340900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 7231817312605183361044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 7453367393773962166294) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 1117018059967332376) (lf 12416589991) (lf 12416589991)) (node (lf 14027448519) (lf 1080963973643862070) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 7674512142180183867400) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436219409) (lf 100059182432267) (lf 8781587015776552484896) (lf 5436219409)) (node (lf 16040468655) (lf 1026906483659030556) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 1117018059967332416) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 8781442887394336833544) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 125353654517836) (lf 972878686393663536) (lf 18143619751945)) (node (lf 12819194011) (lf 8855392013067104190508) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862863) (lf 1035947767908483158) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 7453205258689818394636) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 100059182432280) (lf 8781587036667273412678) (lf 1318945)) (node (lf 1630279) (lf 131948912148532) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1103490769484300296) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 7674584206371291693076) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 7969876226739257507860) (lf 1597573)) (node (lf 2617548835) (lf 119852807749656) (lf 2617548835) (lf 2617548835)) (node (lf 663621) (lf 1008926169741606964) (lf 663621) (lf 663621)) (node (lf 8121016421) (lf 1103489671851704356) (lf 8121016421) (lf 8121016421))) (node (node (lf 95117487743109) (lf 9060122648) (lf 7453250302382673575962) (lf 95117487743109)) (node (lf 11611234467) (lf 85766202359836) (lf 11611234467) (lf 11611234467)) (node (lf 1080987069898670224) (lf 9150639002936354357302) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762365821102) (lf 6125012661583527231496) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 128651921014836) (lf 7674728330355460833316) (lf 10403111059)) (node (lf 16174686381) (lf 819749693805723692) (lf 16174686381) (lf 16174686381)) (node (lf 136354476007636) (lf 131948912230476) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007261) (lf 7674737322161552801800) (lf 2007261) (lf 2007261))) (node (node (lf 14698111123) (lf 1080983764853276683) (lf 972885284000301124) (lf 14698111123)) (node (lf 96114251527134608588390430) (lf 9371954890327439704108) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212121) (lf 9150593986731289870426) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 882806691430170636) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7231844335302459260950) (lf 4630585349)) (node (lf 55528894341157) (lf 116554004594712) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 1117018059967332404) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355938164155175485482) (lf 1103496271069052996) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647199) (lf 139647037456408) (lf 7305658338692754096160) (lf 647199)) (node (lf 97318390292621) (lf 8412535038512355262492) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 1035944469373550656) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132506990543024) (lf 8191075019440519381000) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 83418980840616371454885892) (lf 1035927979182309430) (lf 999900283486847014) (lf 83418980840616371454885892)) (node (lf 34638307581975) (lf 8043600165833586163756) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1144046255204073548) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203706269886) (lf 6493920523659648335884) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 121506840682645) (lf 1117024658312331376) (lf 8191237178713918963774) (lf 121506840682645)) (node (lf 5033730115) (lf 954863182198259764) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 9371999954911015813216) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8191246158425383026700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 882806692101259286) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 139646433148952) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 1008906378532094006) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 7453115184498247565320) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 94567328825388) (lf 7969849211738563002400) (lf 1695919)) (node (lf 3288719399) (lf 1116978477548535836) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1080983764853276736) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 8781397851398063046664) (lf 1859763) (lf 1859763))) (node (node (lf 100615985488019) (lf 131950455947328) (lf 8781650069469870669862) (lf 100615985488019)) (node (lf 135802505322647) (lf 1144008871808335916) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 9371972926716181774420) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 7305586270103599759372) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 94561490010136) (lf 7969903274725300846660) (lf 6375596055)) (node (lf 5704884293) (lf 126450682822708) (lf 5704884293) (lf 5704884293)) (node (lf 1603336999258325028) (lf 9150666050922397696102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 6493974571253223391252) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106507) (lf 3187075) (lf 7674737329858134196246) (lf 106507)) (node (lf 11879620745) (lf 1144040757645852696) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 8855392018564662329398) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 5903633718300100444168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 9328656436) (lf 7010528450110397169700) (lf 14026940557)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1117019159478976576) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 909828288926007304) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054144109948558278664) (lf 139646433067019) (lf 7969849220534656024624) (lf 84628054144109948558278664)) (node (lf 12752076954) (lf 1008900880974135340) (lf 12752076954) (lf 12752076954)) (node (lf 1144037465621479630) (lf 1080987063388209238) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211543) (lf 7305649320498383061004) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 5771788312) (lf 8191291228506517274698) (lf 53328528777241)) (node (lf 113263053914246) (lf 981901273039798324) (lf 113263053914246) (lf 113263053914246)) (node (lf 56631493189671) (lf 1103472078054785036) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260747) (lf 828755799856988180) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 882806691967041556) (lf 548869)) (node (lf 87046201075363972919820304) (lf 128649974415384) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436399685) (lf 1080980466318344244) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941383) (lf 1103490769752735756) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 3408255) (lf 7969930271034297679894) (lf 1269899)) (node (lf 96768164659336) (lf 774704901304713244) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712209) (lf 9150566945342316298294) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 828744803935240200) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027071633) (lf 5771788299) (lf 7969759141945038684196) (lf 14027071633)) (node (lf 35737416622125) (lf 8855446047466539712540) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288981) (lf 1117024657037197376) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 7231979435594699227144) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 125353386082390) (lf 7969885249331675054128) (lf 1269787)) (node (lf 532509) (lf 8265123224305089069100) (lf 532509) (lf 532509)) (node (lf 1144036915530023070) (lf 1144039658134208598) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424537) (lf 7010528436916257636364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3490139) (lf 8191246162823429537812) (lf 1204363)) (node (lf 11208532131) (lf 131948912050200) (lf 11208532131) (lf 11208532131)) (node (lf 729169) (lf 1117012562409111604) (lf 729169) (lf 729169)) (node (lf 8121098341) (lf 1103490771497566246) (lf 8121098341) (lf 8121098341))) (node (node (lf 774698310208405636) (lf 116557292929048) (lf 936849887898239002) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 1008892084880834588) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 119852807848000) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 7453178234893030866952) (lf 7584210993) (lf 7584210993))) (node (node (lf 7748434236364146507923) (lf 131950724382772) (lf 7674755351953225105444) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 981879282806980652) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007636) (lf 1117015860944044108) (lf 136354476007636) (lf 136354476007636)) (node (lf 69826438225983) (lf 8191264170624869285896) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 1080987063388209163) (lf 999907981276201030) (lf 15944730714125)) (node (lf 17114325167) (lf 9371972904725949218860) (lf 17114325167) (lf 17114325167)) (node (lf 123710025113761) (lf 8634112174264247173210) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7231979437793722482700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 6272631657866327261206) (lf 4630814725)) (node (lf 15369281699) (lf 1053958868151468056) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173398212746) (lf 1144040757645852724) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407411962059) (lf 1103500669920936016) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 85766202163211) (lf 7969786161343779700768) (lf 1302673)) (node (lf 97318390243469) (lf 981870486714056732) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 119852807929920) (lf 119311307530389) (lf 119311307530389)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 116558702747794) (lf 116553870213131) (lf 7305793449980110340134) (lf 116558702747794)) (node (lf 11437512784544503480342) (lf 9371765739143089799212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253867162) (lf 1053958868151484500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 85766202163224) (lf 8781541996272953114686) (lf 990878240020267148)) (node (lf 15235326147) (lf 1035927976698888244) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 8855473108646722584676) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 8781650055176219508748) (lf 3326257) (lf 3326257)))) (node (node (node (lf 581639) (lf 3391859) (lf 999900282413105174) (lf 581639)) (node (lf 15503581351) (lf 1035951066443415576) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 1116992771199598646) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 5903624711100845686792) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1053936877918584843) (lf 7453376406470775062560) (lf 3288473613)) (node (lf 7449468971) (lf 8486457122796149047324) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 1053965465221333056) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007253) (lf 8191120055436793167880) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 139646432968715) (lf 936849888971980842) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 1080958476085723180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364418639) (lf 8855491114249139077204) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 7231817308207136849932) (lf 3293453) (lf 3293453))) (node (node (lf 14966595743) (lf 1008900880973791256) (lf 8781623064364780814404) (lf 14966595743)) (node (lf 125908377182341) (lf 116553870311476) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260004) (lf 9372063014101892137072) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 999900282278887444) (lf 286739)) (node (lf 88521290514576) (lf 954863182198259736) (lf 88521290514576) (lf 88521290514576)) (node (lf 5973352519) (lf 123151745466420) (lf 5973352519) (lf 5973352519)) (node (lf 1108016365720846534) (lf 1103489670777962516) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217707533) (lf 3539327) (lf 6272613645666841002010) (lf 42334217707533)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 9371954895824997842998) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485263) (lf 7453160220494521352200) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 123154631229492) (lf 7674638258362913259556) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 9150611967044938924060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385241) (lf 1053958868151468108) (lf 5973385241) (lf 5973385241)) (node (lf 136905775325369) (lf 8781505937789120135176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10404368998033136959498) (lf 131950455947350) (lf 882809992917844030) (lf 10404368998033136959498)) (node (lf 1564735) (lf 8855419034664868462636) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1117021358502264918) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 7969759128750899150860) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3342687) (lf 8781559987581718446100) (lf 1597587)) (node (lf 11476983971) (lf 5771984920) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473105837752328) (lf 1053965465221333044) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1621361844068073572) (lf 1103490771766001706) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 253969) (lf 123154362794008) (lf 7674737332057157451802) (lf 253969)) (node (lf 3020251173) (lf 1080949679992504348) (lf 3020251173) (lf 3020251173)) (node (lf 14698569923) (lf 128649974612032) (lf 14698569923) (lf 14698569923)) (node (lf 132507192107185) (lf 828750301493461000) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004497941) (lf 139646432870411) (lf 7969786164642314584102) (lf 29139004497941)) (node (lf 12282388627) (lf 1053936877918650412) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 1080989262411497548) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204310388959) (lf 8781623031379431981064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397525) (lf 1080989264223535204) (lf 972891881070067792) (lf 88521223397525)) (node (lf 1144019320927797406) (lf 8855491092258906521644) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709622460577) (lf 9372063002007264231514) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 7305793435686459179020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 828753600967917590) (lf 13221568645)) (node (lf 15369281669) (lf 119852807929880) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 1117024657037197364) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690250) (lf 5903588682303826657288) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 981870490002604060) (lf 891813892027105312) (lf 1433739)) (node (lf 792728653582860428) (lf 1053928081825726492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 128649974693952) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 6494001586253917896712) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 123151745286155) (lf 7674737338654227218470) (lf 30238650343447)) (node (lf 105015777091735) (lf 981879282807078956) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 8855419056655101018196) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 1008892084880637976) (lf 8781587032269226901566) (lf 2214846487)) (node (lf 14161633475) (lf 1144014369366392884) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 7231799298206673846292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3252619) (lf 7969849206241004863510) (lf 1630343)) (node (lf 11879637157) (lf 1144037459110920216) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 1008906378532192310) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 7231790284410349322248) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 8781541979780278698016) (lf 5435957257)) (node (lf 11879702699) (lf 9371900838335818137628) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 1035953265466703936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 7453277314084833198088) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 123151745384459) (lf 7969903260431649685546) (lf 18143619768329)) (node (lf 16644513974) (lf 8043735273822407524396) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195727) (lf 9372026969911710318676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 6272613637970259607564) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 1080958476085461016) (lf 8781560015069509140550) (lf 12819095703)) (node (lf 1026937276495052932) (lf 125351037075508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1103469878763061256) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 6272631656766815633428) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7305793440084505690132) (lf 1138821)) (node (lf 123156108132496) (lf 5100797976) (lf 123156108132496) (lf 123156108132496)) (node (lf 5973270537) (lf 131948912230452) (lf 5973270537) (lf 5973270537)) (node (lf 1108016365720617126) (lf 1103490771094913056) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 85770966892568) (lf 7674566195271317061658) (lf 81000834017446539126980612)) (node (lf 10994736874783047434250) (lf 8855211860285916020764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159329751184) (lf 9371972910223507357750) (lf 123159329751184) (lf 123159329751184)) (node (lf 9372026984762366017742) (lf 8781325793804024987656) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 126450682724363) (lf 7231979450987862016036) (lf 10403094675)) (node (lf 132503030849709) (lf 9150638988642703196188) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 119852807929932) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521802424) (lf 7969876220142187741192) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 891820490707484740) (lf 120407060603027)) (node (lf 69823216672799) (lf 8634085127377715462188) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457250336) (lf 1144050653250650198) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 7305703363693911605260) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3473761) (lf 6493974572352735019030) (lf 872488965)) (node (lf 15235113123) (lf 131948912148504) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1035953265466703924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 134704134553680) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 126453166161944) (lf 7305649331493499338784) (lf 385035)) (node (lf 3288702989) (lf 819740899189112860) (lf 3288702989) (lf 3288702989)) (node (lf 48933972254741) (lf 981901273039798336) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990128) (lf 7453205256490795139080) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801187861) (lf 1008906381149601846) (lf 909828290939273254) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 819749694476828716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 1117021358502264908) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204243271902) (lf 6051198665889813790732) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506572230805) (lf 1117019160754192486) (lf 1071975470918910040) (lf 121506572230805)) (node (lf 1441187619047604256) (lf 9372026947921477763116) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976446263456) (lf 9371972933313251541088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244331) (lf 7453376395475658784780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 7674638250666331865110) (lf 11074183301)) (node (lf 56628540203047) (lf 128649974693912) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 954863182198341686) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071985919098699946) (lf 6493884492663606050824) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 94562295316491) (lf 1071957877122252832) (lf 1695879)) (node (lf 1062946280693858444) (lf 1008892084881031196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1008926169741606976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023635) (lf 7453232278088559411208) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 126450682822667) (lf 8191291208715307974694) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1053936877918748716) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 8486529211176512684116) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1080949679992307736) (lf 8191246189211708604484) (lf 4228112411)) (node (lf 5167947843) (lf 119852807749684) (lf 5167947843) (lf 5167947843)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 7305604288900155785236) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9731907717) (lf 3449251) (lf 7674728322658879438870) (lf 9731907717)) (node (lf 11879637129) (lf 1144039658134208536) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 1116992771199696950) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 7969660047360073564168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 100064886702132) (lf 8191327234213792120864) (lf 9731940489)) (node (lf 11745452199) (lf 1116978477548617756) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 1144039658134208576) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233365) (lf 128649974611979) (lf 7231979457584931782704) (lf 48930482233365)) (node (lf 12013887643) (lf 9150539918246993887276) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862815) (lf 1117012562409111638) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 7674566187574735667212) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749209) (lf 4295393304) (lf 8191327255104513048646) (lf 35736342749209)) (node (lf 6912925767) (lf 136347495530548) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 1103496267042521096) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 828753600833699860) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8191237155624174780436) (lf 1138823)) (node (lf 2885984291) (lf 123151745286168) (lf 2885984291) (lf 2885984291)) (node (lf 5436383241) (lf 1026940568519524404) (lf 5436383241) (lf 5436383241)) (node (lf 843877) (lf 1103490771363348516) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 9328558104) (lf 7674611231267590848538) (lf 95118293082253)) (node (lf 129204227498147) (lf 85767007666204) (lf 129204227498147) (lf 129204227498147)) (node (lf 131956429430928) (lf 9150666024534118629430) (lf 131956429430928) (lf 131956429430928)) (node (lf 9372026984762097385646) (lf 6272586614173472079880) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 128649974415371) (lf 8191237164420267802660) (lf 12013723795)) (node (lf 132503030833297) (lf 94562295382060) (lf 132503030833297) (lf 132503030833297)) (node (lf 15034163412) (lf 136347495612492) (lf 15034163412) (lf 15034163412)) (node (lf 1941725) (lf 7969885227341442498568) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 1117012563684425818) (lf 999906881764573252) (lf 8043492070650799079562)) (node (lf 11732696719070564040734) (lf 8486529189186280128556) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025212113) (lf 9371954915616207143002) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293473) (lf 891813890684928012) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 7305631311597431685142) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 981901273039798296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 1144039658134208564) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245347) (lf 1103500669115629636) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647215) (lf 85770967089180) (lf 7674593220167616217120) (lf 647215)) (node (lf 130304007577771) (lf 8633895967397272535068) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531270608053633044) (lf 1053958868151468096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974947) (lf 8781370829800298774536) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 1053942375476805643) (lf 1071957877524906022) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 8264961094718503436332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 1144050653250650188) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 828743704692031500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 121506840682637) (lf 1144046255204073483) (lf 8781532989073698357310) (lf 121506840682637)) (node (lf 5033746499) (lf 100061329932340) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 9150666047623862812768) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 7674755338759085572108) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3309935) (lf 891813891356016662) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1008926169741606936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1026920777310011446) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 7674476113383164837896) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 7305793446681575456800) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1144000075715411996) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1117012562409111616) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 6494019600652427411464) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 131948912050187) (lf 7231916403891613597738) (lf 819742003734659206)) (node (lf 135801968320663) (lf 954857684640301100) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 8634112170965712289876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 94562295316504) (lf 8191264203610218119236) (lf 6375858207)) (node (lf 6778626117) (lf 128649974513716) (lf 6778626117) (lf 6778626117)) (node (lf 130307497681093) (lf 9372026979807314968678) (lf 130307497681093) (lf 130307497681093)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3219847) (lf 7969885235038023893014) (lf 221195)) (node (lf 12416491657) (lf 1080992560946429976) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 6051207670890045292552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715081) (lf 5100699659) (lf 7231889378995314442276) (lf 10805715081)) (node (lf 16040452263) (lf 9371927859933582409756) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1144040757645852736) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 936849886690279432) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573015638421454868) (lf 116557292945492) (lf 7305793455477668479024) (lf 10330573015638421454868)) (node (lf 11946770586) (lf 1053936877918928940) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926708908190) (lf 1117015860944044118) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 7453223273088327909388) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 119852807651352) (lf 8191327260602071187536) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 1008922871206674484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 1103475376589717516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7674611227969055965204) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p39819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67e043819e880301bc200440380de100a9b3c7010e2149161e49244a6cb013c91b520980da48229b1c30125c54bde97b8074a6c301fc08881a303114d7e2e88032a6bb04540b1c06b02c54b3e07692cea6b7196435e47b783c6059603581648f6b03e4052c0850149057e03581e302bd096e03287b704b61ed27f2cfe5034a068c7a34fe59eea069c7f2535985be03c41d9830ea56b4ad43da52f383ae019419e92f280f301240348078a6af16bc10943ff804200bc1ff53558b5e12729a9c5ab0e414d460f385a504214d3e2d28212880b01bc202534d8b4a4d2e0f385848e4b1c9438653498cba0b4a9a3c6790e794bee08384988fbb20b43ee47afa5f61eba3d5c7ab10de1f629a2c6d70e751ffe3ef87fe8f1721f43c547bf80fa039c15a80410125096e437887f0f461eac3df823f04b6186c188474780261d1c3d75343821e05a40ab5341810e07b499a533f83c6037a99ec03107e1488e0279222a6770bec3505339890218623b7c06504b503063b780c0a66f042423a80dea66b0424999c47701bd4cc618c80dea65f0ecc101532d81024b52995c78d0fd14c561df9314a55b4ab4060529785c64a5a994c10926494c9e3f487f990fe1fe2992c08905de037a223c08b088d0c7e18f80dea55f030495781588897022c225532380da0bc406f532188ee161a98fc33d25494c7619e92d4a6371d643db47738ee6030298cc727073d4c5e030816f02b14c56319843a8ed31da40605299a532096a433c88110ce1b2a989c05702854c3e030930ea6231d643e0530f807601d2986c16f01d60b74952530b80c24a52984c3b306254a9603092b9105a1ebc12c800f000a4a9295cc0610eba1e0c95c52ada55a09723edc85d0fb54c1e3bf878ea54f004c06092a70e811eee41687baa60b0bd4350530381ba1272980c06b03e2058297fc22905a51fc63ef87f0a5fb1f7497dc82d0f251dae3b580c0a55303049548188a5f30bd435a52f7a5ae080a97ac7590ec54bce0898156a5e3129c2ae8530a5df15746db429381020a4a976c7bb105a1d9a966c08501f60b1c9664ae995d2281c602813115592ba6976812f026a2ba2976ca47026e27523a3c82d0e8d1d3e3a78812a5d7127c2ca52e9910e2086440882090eb21dc43a47718ee20302973c81d10762232406c88110194b9637a85610e59220e4428883251d1dde3bb887f0ead4b8e23c80dea5c312142c152c581ee4b1296fc06b03de0d3c0af52dd81fe083a3d9c87d0f654b6e11085ff04bd4b6643787aaa5af1e6c3acc86f0eb14b3e03292cea5ab018c06092af02b54b4e08385af042d4b463da92b506214b3e01c80748ec321fc3b047bd8f7a0c42966c05301454afe040806504424afc14a87a9259721fc3da52ada55a1eaa964c065257d4b1e07382b506214b16042804901454b0e5498aab047a2c2a960c0490096071a3b6c76d01811fae43787eaa57f088412d52bd877e138c1fc52bb809648da95cc0750006055a95bc761256b21fc3df52b381164ac623980de8f8b1f14060477f90de1dfa957c77f255b21bc3b647c58ede491c0ab47498e921f123bdc87d0ef54aae031803b01d605bc94ac07501824a543aa479190ba1e423d3c87d0f4d1e3643f878ca5531e34953c87f0ed51ff63c8885d0ff91eb63cb82048f031e0442e87aca54b055c03a92a38ef621f43aa52a18f324a7e43f8776a53b1d243d7529b910e21464408850a5331ebc06087490ee14a5e11082588f7b03043de929590fa1da203cc0f700f11f5633f87388ea31d443ea4233846208cc370529389764a46409870d0e9f1d3c43d47538ea6220a947c6eb0e591f2644087c88ea71d4c438870ca51b041c10a528b8df20fdc274528981ba1612389c6e30e251c463718710a50f1bac3865285901e12ea941c6f70e594a0641885948f9b22143e6527f8b2649f64068881106549ee2538530a4f3054c1a1486990d21b2a407c877101d49de37f8738a4eb202c40fc885103d1d363a687d1068549ce365882310ee21a2938c4e924df202c40bc885102d49b61bd837d06620a9a935c02d005e1752934c23705f60a9a933c6fd09fe49960a984eaa4c70bdc15352618daa1b3c28d8710a4bf164c24fc87510ee20d224ac4950196127a92ec4f524b7128c25c5259803200bc1f5525786f60dfc044822905f20a9a92ac481247148b61e4922ca4a7022c23d83c90895494608a8142a49f493c79484111e3d493e21384151e394936188924b8f4e21f43de47d790fa1f5a1fec06f07f949263f6924790ba1e02116c0d101ae00ca115c22b045a1b82922c06f08f60ff2921c069020e01e2920c0ff03c6083a91fc6b50d7a0bd491ec48501bd48ee08d84b2a473079c2bf47178e021c5a91bc0ff043301a403c42138432031c10947198dc61c6291ac5a7246711dc24e5231820a0c8a917c2f50d3d48b6045847b088548ae2d68720a453167c390522181160f0c910522788ea160603783c107fd15f62c080db0af94896034847507fd488e034810300f148862398442a43f11d41fe48419102210290ec4330a69486e3059208a433046c09281c2a42f1cac90ac8712427221444152118dde1414386520f824a067a906c6f10e19482e25584ad0065482611782f704d9481e2ae84a70a5d481628085131991480e66984fb19d54806245848f1a4d) (q (ReplayFast.packedGroup 6 0x520641d885287e7197c35e43e987d200741f9547f80aa51f61e183eaa8f71c4436a85e6a8f320944038458a8ef157c2ca54758aa212a426a547387c61162a38c4a3101a12e2a37c4a909b151b63728720a8d706640e35469900620caa33d4570c71519619383930685518e40784b8a8c31b6c2f385e500b60f141f5545f85420dfa949c4f7252518e63358638a8bb1714327545b8da61c82a2cc55328a1515e4278800a8ab20342b094539066164aa28c1990a8d513e24f870ca89b157c2995285894a4a14411544b8cba1c82a24c2010b35511e2e485c7006551162548544a8871b5c2a2431f862e0c7aa20c6cd0e4150fe343868501be50e4a1ec4930b6950ee34380dea873083410580dea86f215c404848b08ad50d6367864ea8670a8432854318b8a179a4abc2a106f1245e48b838312ad50be4038824a85b08a4153542b810601f4a13542981060204a0d5427891a115aa12c73306f5508e97894219046507e43a870ca83b11dc24980dea83716fc31d47ef894a14d23f5c0650fde1fac94e876d00161dba9d4c08501f2037a101c2032752024aa0cc05501494f1e08393c68a7f12040f094050a7e08342bf541783ce041c999524980c6138c436924902b550560d4809287330b7c1d98398a827172c327541185be0ecc3b887dd0731503e2ab81c8a1c33dd422990e0a81b503475b80e31ee9503607580e51cb9502e02480a4a8130bd4358940788f21a6aa02c53f241d500e2e5869ca803024c9d48204a7ff0ecc0e892f6a7fb076c19e815687b7196c1ed52d18556087c968474381ba1262120d22b042504f63bc87a30e86090409e53fb83ca085a9f2c16327ca487a9fcc5a90e414fde358849ca6bf174c9af53f58a5215fa8f6c4770b09181e303846308da47a2303d1fd08c247b2300c6010c0e1b829f9c5ef08054fc63578322a7df014405253ed8dce1c829f5c5590e414ece0ec93b2a7d30bcc19153e783ca083a9f2c34b06a64f8e1e683cb0dc14aa604082e525514bce19e92f30f0209629f0d2bd07d54f7e0df8720a66f0b2c0535241a66e49029eec843104614ba9edc6850e6d4f66252852ea7af0f0490f53d58b4e085a3d6c77b0f594f4e2e285e4a7a319649e7c6790ca54cfe035933ea79b1acc39053cb81c600dc03a53c981ba125a9e3c5a704294f160898188a787075c0c453c1875e0cac1bf53bf8cc20b529dec2f303e64cd291ec1f324794eee0808218a7731a7c34e93b78b9619529dac67b01bd4ece2369202a763016c1f5536383de01ac9b153af82c24eb601783fca757081404a93a98ec21e629d3d2bd07dd4e06242938086af0d741ab86e0a74b120420253a385ba17d43538672a47b0c0491e53a18902100a1edc5c50ca909061ed8240a73f1de43b1539d8b9618529cdc6590ca94e660818496a72f04540b052d7a5ae08129cac3c1272712041fe53818e6a4e029c8c159248e1d129c7c475092d4e361e083fca717178c390538987820faa9c3c03107d94e163718720a49b0b742fa86a7249a1dba9c1c7690f594e06180869ea6ff00b4129537d896e04ea9bdc34f26f307bc0b253778e6a161a9bac2cd0e414dce1158252a6e31b8c1b7536f809a08629b6c47508094dae08a8166a6d30c049a1c48301bd4cde10b8557038d4b4616d92d105294c5e39a8301075d4c5640e86caa61b1d6403a530981fa029a96dc3c107dd4afe98d8074a57b0f1c1e286e0a55b20e42c952ab829215640e25299820e125a902c3dd09711ed602881bb0f690da63d492cb052d0d861b086d906d1480e0329298910b019495648818096086243fc1cf255521f616f930890ef020c98a486f80ce4b6a436c469257921ae902920290d3073c9a1486380de4cda430c1cf262d217e0e7930c90bb0b8c95f407580c201d20c4c07f031109660328258812f01f404b409980fa026214ac0810529062e03f818a831f01fc0c7409380fa024a21cc08308710fe603383f8831b01fc0c6425f80ca097a12ec06504b9056e031815a82b3018c0ac415780c6055a21bc083086d025603e80949093123422a429781020a5a21dc0830875210e43b8868903721dc40d47d190ee1f423c3c8770f0d20ee43b884290072204401474390de1d0a3fbc86f10911e8e43787a28ef321bc3bc476990fa1da23f3c87d0fed1f963f387e48f971f9c3e547898fce1e2241cc83b1071209e41d8826903b20ec40e48139076204a404c83b101121564318854900f218c40347f590c61fd2422c86310891d2e442874a909f221442747df8fbe2182426c7df109920be3ef882e905b20b442f484b905a212a3d2c82d0f4920ae42e882a8f3b21743ce474190fe1d023d0c87f0f411b2e43686ca90cb21ac365474b90ca1b2a009c74b00251d163a280128e871d0c00947418e82004a97bc0eb00c24bda94bc065252d4d860e69360a5bb079496e5269811249a2931c08924c549562d292548e2f1b8c38b521f80de487a91ac1072469110e04584428157021405540a7810a029a2f3c6e50bcd486e036921a888b022c222444981161122136c06d04d90a9e04482a689ab1b9c26a416780d6059a051c085014502a604280a882c301ac0b045e58dca17922f6c6e50bd917a637285e88bd71b942f544db8dce136a26bc6e709ad134e37384d289b31b9c26c47158dc61c52907c087241d) (ReplayFast.packedGroup 6 0x85c822559d82aa252c4c280d3018a085c455820102e643da38ac15500d21c5478181550e2a01bc8da8417234d1c5606b80d30e2a4ab637f858482ab0554ace92acab4b568cad28e6d00d601a4ad3c1691d0d569603595a300d23abaad1d5a302de05d47e655a39fbe05ac81c55a184be1e040ad559f9d2205a473a559d81ae034c2c2559b82d6418a956c0d3018a085c44e8069255a564479552ada55a01bc0b79599883243b2ac8c0c501ae125a956c06f00d61064840515d9e06419c0b5900e92bb25748a985f322b925762fb85f523f12556a4f883092a31cb449dd2ad111924de381871282ab055444e49158aa606640e14155922a0554ac1836d126224dc10086ff01ae0314037806b00d226140a98e911d1a12741fb8777134524deac1836d122a24c40aa893712aa01bc03580691296054cac849378dfe56243bb89510c522572498c937040224c248ac15501a6031437f9583042e0db406b806f00da01a47558eb91d6a17dc48a893b0eee127248ac6ff01a6031410b815500d23af40378eb500da3aac2fb806b1cfa0cf475887350c2e2452451d57d24cd05560aa851e913b228c1c1889cab2f05bc0ba8fd0922b25541c1891482ab0314ac1836d01ae125c0aa5595930a08044a5477780de01b433f861682ab12d406980c5042e01bc0358419084a41f487491d301d605bc26788af11462284455902303fe055401c813b0eee01d2ac9d58907dd56461fb8e8cab1f5624459558d8aa61c82ac5c8b507ee22aaac4c06f00da561e2e18614ab0b10348cd55838dfe1c4aac0c6f9262a4a2aabfc4a32516164cabec81710610e660e88398aaf70b74901557986560deaabbc1e902c155d610e957385d61dbaab8c55909a5135e00e8025005600c490584d6aadf120c202556d8d16172c307556b8196032439a86a0aad30f0c22155678e0e1ce23c9c2ad0f260624001800f25d91e4e3c987910f761d94149800501255596295818ea633077c1769318a5db0b6c976556383aa044c0ad556180c607743b8555f87a21b82aaec0c501860f0c02c8032aab70b8c12f555980b20fb2186c0830c660884901876f10ba1ec418687df0ce5555e23f864707a21112aaad4392a89554e42a8824aaa305841b54ae5aaa2554c4e8813515c9554e0978137148555465018aa902623002aa7c6ff0e21553633f954b8e0a1cdaaa4c70306da1c523e5c3e10982204440a88450f9617743638336aa8b155c2da46c58abe551436286c12a8f18d494d8728aa8b157c35f953eaa871c7c0e281c300a2029aaa0c809108d51f62f385e500b651f2a9fc55f0a5d54f633485c10c6954ee02a80aaa76f022c04493b6aa733b44899840d226954de89591370c6644faa9ac80b102e13aaa99c1312a311f5638287d4aa6304a425d552f8116021c2a985489eb754bc7b0844d1eb554be227845120ed54b63808712aa570344066808b010e1b5c37f85850a994f3e32c93ceaa530f8ca93c6cb2a4b204c25c55238cee1adaa8dc54f2a3523760a988dcaa430934167551f8e3e0b4aa8ec46b0ceb19d44168770aa37022c04385710a9143f62198634a1f343f4823833d21f1544e219852e919b129425d48a98116021c2a8951291332264466889f026e22a2466c131025e241244cc899118604d446652798dfa49e2a8cc4a309f212eaa8bc6fd02a613e409884eb24de12eaa8ac4330c754aae0428027002e021c95581c0aa2712a42a555118e3e07122cbc88d1072165aa87c66105a54f3e0458089279d1d363a68888aa1b21ec906550b8abe14c27b6c1a903463db2a84c8431111541e02a80a6846b08d411b86e0aa0b1b8411b837eaa07481c27e855d2a0320844198594a9ff020416d8770a64f119c1df83f9264e10eaa7ec46b077e17fc1fc54fb82264abaa7cc08308d21da2a7bc2e903be1db2a7ac0e701e2393a2c8c58d0b223caaa79c0fb057a029aa78c6f30e5553be08294ed83ca037aa75c10529d3079c06f54e78906100a441c88310e153965d894e3870a340aa70c4a50a61534ea698cdea9bf2ddca6ec3851985536e2df85dca9b352f406f808706fd25c61ee83e112e1535e227844d1e85535665f838516e5534e1c28b90a9a32f241c18c62a1073d2c0b98f30a0a34ba429846c3820e03e47a44347a10617d4828433f867e1b0c1a354cf85560a4aa66c63325a1532e01b844f012953262958436a5db0ab497654c78852107c83c54c580ae0522976c09325da0a4a9e2c1d52789025e0208096a9872364469c38311a553069868762a5eb4bd404954bf8b4e125a9bec04526f952f604482f901bd52ee08781131e654abe03192aea60f07540c4930702b14c6e98d8292a9730ab4a5bc221052552d602d8032a967173438486e08f571eac1ce54b18196032439a869ca56b0b6c18792b50525025e22782b5012e4ade95b8310a95f07a408e8166a90711eca4154ad8c6e52ae1c7828f06f11afe413888d104a215433586350d7e1ca2a54c3732781529e16580fb014d52961958378a94752742b094a19016527e9098728a93b128c27984baa92b128ca4a549b8ac24b94a4cc595292f20e4446549589e64b9425d9493901e2222a48c5550e41052e2aa84d2828f052c00c8146a91f19ac395548d85f20ebaa45c56f0889522625484d2a90f146ca3a54858cb21c82a41c3c90809))) (q (ReplayFast.packedGroup 6 0x1ac8398021002a16bc86f816f116622ec28d814891671894316862b116a22e445995e78cbe577e2e185e49143138c45547158b161c5420c8069004a00541f584cf0996572c45095e71ce9576626595f8930b263cada87208e2b01bc0348715130a56c6811842b1ce141160d880a4930b57642c547158b1656442d495f28b2305bc7f1458b8b16009401080150b22155c2aa83eb130a051438a50258dde1c324c2c021002a05140378069130a39c42119016930b105c2048e6e8b2356442c8471580de01a473b9025081a40722c8c58b044a01bc01280152b622614aef95ef0b221c548f8841f208a475238ac06f00d61c54211842923a641f426884df12fd577e06980c5037a08424c2c021002a155c2aa81448b170894af695df2bde01bc034855b00d63c7478f8e8d0b16137c2d88984abdb57dc20c95f700de01acaf695ff885a41faaf6d5f72b2201bcaf6817302de390c87595fd245557b6afb82252bf601bcaf655fdabca5782001c0ed05ba1da49578755000601d2afdc4df115557de03780692bee3c7c6fc840b2bce3c5aafbd5f72bca57dcafcd5cb0e4157de03780692beb10542108f10abe7572caf355b180de56c4af990250852408aaf9c417082640c2ad8c06f00d256c473855f1abe2105c20991aeabe3469421491a2abdf01bc0348419249d57a6271898f0c5a264aaf0c425085a47522c8c55b00de01ac0348eb51e3e164474684df1309268e4d195df8832577a4d1c06f00d2493a112c9a30832089230bc2212405089611289a300de409c30b822513465784037859f2bd257b672184252bce4752af5c5f52ae94b2617192c8abd310b44d155e78e42579606b80c52b6a1262af1c0c501ae1262af0c06f085a47daaefc06f204d268e112806f00d2493c30b82251346035c062806f00d21264aef8415084237d478895b52451577e06280d70932167c0348df900de3c7c39095b52bbb102c78b55db802a4c24aebc6610e41572e01280150dce1b941f7504589a20faa4d1c06900de3c8420a8f2c844b185c112806f00d2009400a90452b96168c790840b13463c62ae5c225208a575cae555d9899e26a24c0cf2508a2397a4b8c1992af125a64b8896907be2602aebc069004a0054208840b13463c52ae5d045044a01bc0348025002a3c7420e89a31e21411621282250c2e41142d195c7099e01bc215841923a5571e0108015029153ee8f185af21c941160378021002a10648eb84cf029126a6012801507d5268e26783ea8c2f53ecae384190c2e05544d490450c4a268a822c0d701a603140378069130a41142c28777093a493aae3d4fb00de01a4ae595c71e3d572eaeb80d7018a01bcae391d5083e572aaebd5d70449571e30b81552b8e26a2aebc0d7018a01bc0348025002a125c1f584cf2bae109c8138f1cabaf035c0628497004a00541f584cf00de01a478f9027885610b48f8422580de01a41128e71204e10ac8115027844a185c81355c78a022612813c06900de39c481380d701a6031421690250b4605544d4849d0c4a571c4d1422588320892ae8c5a3092d08960348e79044a05544a585251ced0896034806b1cc6574473395d51cee168c4508e7484470894111874aabab05c4ae9c4e1115557462d285a72b6339dc2078e748c2f035c06280690b1256e430b95b1092e39d2ad8c5890c2e56e403780692b62564478e558f91761c3431286e9116a18acac755bb8b86179aad8c0d7018a185c24b95b902aa01a4ad895bb1e5156c603495b902aa56c4ae7c40b1e2957363fc87a8ab930ba498f46178c2e56e406b80c500de106421684252b92572e24b91f0ab93055403795b12b22474a30bc4190c2d571e3bb85848c2f56e406b80c500de571a309c6170daa184aae3c4972045571606980c5042d570e82e816f219957069e6828aa73f031400a80a4a12706a49cf4f699ed2424c0d38f729ed306a40d18f68ab7310acadc55bf80de01ac81f816b1fc556f63758728ab730554adc95bb8a2613ec4c955b980de104403494fb1e3d56de10e957aab6b009400a865f07d956c626785268eef1c143bb54fb82aa149274cc0d7004a5652732c3bf086d26c60ea94fa9253154439048ef91de24a411e89b09c9f393c7338e49034a3992727d5b11c9e069c74c55b18352068c726401380261fc41fc559d907216529cfc095273e04eaacac659088954d6ad48efa926301bc03484111df522860378069082239c244ec36d126d12f637e84a32a6a12f20aac0d3018a227410b81552b3a2284389842b2b625654ad9815306da24c2ad9c06f00d601a42088e8cab6301bc03484111d6956be32f85e4ab5b128c94555ab80de56ac209841f202d56ae03780691ce2101c73755a580d601a4ad255a98826107c8cb559d80de01a4956c41108563c828adc1350981095e987875504ae1da238ac50709ea26120aac71511420554388508d871e0daa4a5c94b0a0614544c2494b915e13ec45548a181ae034c956471582aa01b4ace915b00d642344a590450e2a035406980c5042e43dc0b7836d11420cf48e8954f075d56760aa894b2b3a4114035806f082e4202acec94b02aa41140b984fb115d4116037806b00d23cb474a84e11e41252e4c29045129622ac06980c500d2080410b8ebca8071854a018616a08b26144a5959d1156034c062806b0402) (q (ReplayFast.packedGroup 6 0x1d54a5f88ad23ed22e60128015116b4884459d47507d522b60ee94f8914f01bc03595fe8ac708940a880a32be6158a449c1dd02ad22461c283108ac7035406980c500de01b402f889302d6043c44895c5041e16940d0842b229e46148f982dd01da4b3c0ee87550ef61e2c3b481590ac6062c4568199215d224e037806b11251c56051815100de5784af988968d6716bc24b44e581ae0314915849681ab035427286b281ab01bc38a95f301aa225e21295ec81ab03540628025002a56d4191866307d91c5603795fd204d1ace037812901ae031401280150d66409caf0849707d60fb42d684d50db609ec2f346b3a6a65712272c06f2b960f5e2128e3a81470544112806f09ca433c05190c307ae01bc70b80d7018a10b421590eb21d21c5424b43d780de01ac81f810f00da42f409495bf0072017c01280151ee601f407188970d661d8c04a827b216e4c3c10e87570e824a7c1eb813b21be12d41f546b380de3dcc07181292b7e1aca44bc06f1ee6038c035903f00da42f409495bf00723da444b90d9114b076cae4489780de0dd48608897056209ec85b489780da01bc85e822105c6038c95f829281470894037806b09ca40fc087806d217a04a40a895bf259e0b743aa87b30ef64ff486c889701463dcc7b4837529724302051c22502a213940378897034204a4adf806d217a4b3c3ae874905ba03b4062801501460aa41c3830e912f01bc035903f021e04a4adf806d217a4b3c3ab929f007204ec25a89a9084a437a449c42b20f9139644b84e490f3162443c44e5912613940a8822500d601bc83e81cf021e05d40758039134601d496b87570b124a7c09d84b50a3d224e2728151044a05d407580c500de01b40358015034206a40d18897229e41f47dc90af039e028c1548893259a0af4891916d261e0874171931a912701ac037907d00da453c8c28893259e4c7c3aa91c10f660dd4a5b916c912f10ac0a8489380de0b7417482e322f20dd48b0456b839e03ac96b44e58ad6073c035806f03a642047098151044a05d409495910b3e1394ae381c9112d15ae06b80c50ad6125a359c039261915ae0a8822502ea03ac01c86b30ad51c562d495c68d674c343cd456b8b120544112817501d60814272c0d303420084037822502a213947b4819f0a9e06a42b595e5084a3eba2b5c06f1c0e1c82272c1a1273d05460378069044a01ac6fa8efb1d1a043c0a884e51e3e15ac75a8169039e05643bf879b0e2a224c78e85a9114a039435948a58b521624034806f00d63a340e781691bea08140d486b291271624034806f00d63a340e7810f02d205643bf879b018a005407988a7040921e62c795b88b1706a407280948ad75714034806f00d63a3408784e51e3e16242d785a51e3a3c8443c88931326162c2b58eed0c56189431689871312263c13d85c32b6a179a2b5c06900de01ac74681dd08c601b476a80d501a6017c16e80f525aa1dcc19c833d105e3c242b58723075d162e037806909ca3c7c2d7858a89cb01a4037806b1d1a05b4455415180d201bc2728f1d02a2109c78f47f38ef21e3a3edc025002a15541f5415180d201bc2728f1d0e2a08940358e8d021e37d401280150fe6054c0b481511d6a16ac2d28f210e421f6c33183ed0b151f6e231806d00de01a476a80d5018a22943ed82dd05d63bb49f88f228fb722cc036806f00d23b5406a805f004603043b687910fb64b6494b8ee3054e19143218f1b1e46559498c8ea506ea3c22459c0d500de01a4011808101063b8c78d8645054d2296062806f00d2005407480a71cb521e628d88788fe71c543f9855500d201bc2728f1d1bea1c84452848b117256d474c8f11089a3c6a453c1a10352029472d4879804a00541f5858a8e4b06a49d544e58e2a01a4037806b1d1a0894094894b1d6a05a44bf85a31e421394034806f0b463c8427884870e4a22ec28d87f3914e01bc0348025002a22941f583dd1e211c96037806d1166189431683d5116a22e421786130eee1fcc3fa8667117a484c43c87250e5525fe034806f00d63a3478f84df0a0213d479088bb114e167c38886d709a925a601f80e52125252e034806f00d63a342d385af1e42137c78f4715844a01a4037806b1d1a034c062894b1e3e14940aa95911e3a1c5410b8eb48e2b05a42c788ae844b035c0628225092e1c5480b858b80de01a4186d5cf12d23c42112d0170e2a162c0378069044a0c347888eb50b5e25a620e8f1c861b01a42058eb30b5e573a112d5f9202e1c542c5822500de01a44bf95ab12d20c3478846b3ab8e396a186c06900de107478e81d30e42035403780690046578c35986590cc21ab474c8eed054e3c8c78d82dd1dc611c42fa830c92d3162c38a90172b5608940fa95f90ab601bc03696030b6a25a428d96010bee138c4c489930c2618b4356898eab8f035c06295db093125a6112855b03ea162c38a90172b56580c2da80692b8e39bc06b80c50932197c4b455ab804200542d485550aae0514ad55603a02e25fc39055cf8822573aad5c0692b5639d24bfc0690042005437381491bd525ae4bf83dd12d55806035806908163a2aafcd0170e2a01bc03680691daa102c76955f7867a217a96bc16f25ae01d280bc425202d57ce2d79590a02f106438a806f202e57b621591d2a02f035c062849700de1c5420c858b202e) (ReplayFast.packedGroup 6 0x220e441870cabb31704338863cabab08a42f555d387c24972949c1372525573e2a386d10e414a4e3779292ab972abc1c38be0ab8f18e433595c590aa222c39555bf95660e1c5f255b98a4616c2ad9c1e101bd56ae50d83f71445569612685eaab3709342f65593849a0b5aac8c1fd1441563e17d86baab172f6cab9c38715515596aad838b07062b0aaadcaa1070e2f4a462caad070e2f7a45fc8c5117d545e10089c2a9ff0bec35b54f98dfe1ceaa7bc1e10429518ea318852918b0e2c1c188c4a9eb0e0c1c58acea9df0bec34e48f980be037a45fc8bf070e23e23c9c2df0f2550060729400a553075c954472581ca1c92976c0e725d952fe03294f6a9471bd4a51524983ba49221cfc2e5073d4bce17492f2a973040c44042258cba0892a5bc4192b9d517620c95e08d8b19ac362545183b25592a1bc2f329dd50c62519516a60f044c9835415807e505243ec0f110f921de233887690df0b9c437486d80ce21b2953c553254d46162a891848d3307b434c48a783da229a2c5c03f0b15502e0f18160a80b0474abb53fd81da53d29f8c39325054c5e0f99316a78f079c9e3539f8cbe50c299bc0fd266d21a60318868a4d3196ca2e512383da50124cdc64924d1247e330865911d6247c06580a9014e498c00e8448923f198432c88eb088e1114931801d015523ae47592d7014d237e48f899b11be196432e9122a6a7014c129531b888e1114254931987861362986c447088a0f3ca2852f585021aea96bc01b003a4b3e15380dd08894afe38f87370e7a1b5c1ba8546a54f06642a452638e3e424e0cc854720f31b7c1bf48eb8192032c15380310889237e4cd88df123d239e24282fb01bd237e1c488e72126020c03e926311d6197c83c88dea4c7424c041807d0cc6198483c89ac91cf26e433088e6a49f12342c9499b923e266c32e917987060e2446b499ba2f20e0c4ad498d81062634903899aa3d71b641bc5187a1b21d3c908517987060e248bc866311ad45e61c19093010601f40409179286e18ea8c2c199117945e62df8952a2db1c4c308860f09024e3413885e8a2470e2447550d9826a5462849c3831285409e37a8728924b5084903491f810601f481389250cb2197c48f88ff122241e6a14885710120f7c22c50278c52244433188d1070a23ea80bc6d70e213ebe36e86149d33171432d85e69c2f05bcae44e1381fa02a26e4c47f05f6192c34d49a9890a07cc39a858293470884aad499387c6536a4c7c38b071a2cca4c4c55509a9261e08481050b6d261631486230c5a37224b5c96b249d25fe1bf82bb24ad25ae20c9026914300dc450494b843a0ba412c493181ee502a45ec4a90a8d22ee37092bd115f173c01948ab845e498a450c0e325ea01d234cc47d0a82160a34bc5572bad158e113826c89cb1a5c06e8698844b0a84168415180fe044c0ea92a6827b011409e40d589f213fc2828d5481a7013c10c406b8bfe55ca02fc0d501a6017c0358225082e103483c841302a2421a112c06b00d2105474940d580be106403480d300d60354ac8822481ab017c20c80d500d601a4069805f1bda4fe4af2960081ab01ac03480d301aa0896ad98e9081a7017c20c822500be034c272856302d201a4ae795f308163aca2b1c0d300be158c45085248ac71394069805f00d2573c45585a309c6102c78c44e7894a12e2272c94b01a6158c02f8225117613940b589a909ce01a449895b52bca3ae429285a52bd23caa273c70f2b96132c28d815509c6139c4c386291309139e06b80c500da01a4ac48497131217dc76c44e581a6017c27284e70a362282273c56301a61394387805f004a005445e44e59176252c06984f109ce22bcac784e510f522ee06988bb0b12149445d8589044a05a402f88a19142055245ed5932b1522ee1128169115e139e06984f100be01bc0368025002a0fac1f6851b1156562c45d84e309ce184cac486670e0a22f43a9c7530e511c9601f87249297104402f4931abb226a245cc5a327e922b60e4819e914f15040cf48798b12125a3f1c1cf01e24aba3edc7830fba0e623ddc2930f7653fa101c0e504050546ae581508e2b12cc37040d381aa034a272c8390b35034e11280d300be05b4ae940d381a601a42728df900be1c540348ebb00be3ca420388791e2e22bc3ed85b88e2b0544aee44e580be57bc069805f01ae031427284968d6720e43f144e580d2169c4508f2c81a701a402f82250252034c06281691d76139478b84071e52085c2d685a709b63cb4271896a89cb017c034822502d23aecaf780691bf257942724563844a01a42b186b30e2a05ac0b68f008e2b1acc02f806b00d23a1c20b90648d67089409485632b4a01a402f806b0d663a1c20995f32b351ace0348563044a05ac09495a52be61aca2b1c06901aa158c359c9311dfd158e06a805f01ae031403484970ac616bc2d38f011e061374455456380d201ac06a8e8700be3abcaea88ab1e02138c2d18f0282a3579406b80c5092e1f6c39040d58832017a051c1dd09c6056202fc0d502a201bc02f80a301ae031421586b3234503560a8822500d601bc02f905f02d6028caf891a52b22169cafd91a680bf028c0a8822500de03542b1805f085a461a02fc5630e2a028c1128151114e04a40379027117210b40b580ed01ae0314037806d00be45448f582dd259e)))) (q (q (ReplayFast.packedGroup 6 0x5bf459496010abe50844138c45111a5c3a594cb2917b15c46b00855f104e2234b87838319f95c3e33886f30e515c361c48b90ae170e245c3570987122e725d3c389174d5c1e1c48b9296b70e245ad570587122d42b81c3832e030e245a756ff870a2cca594c38516515bf65eb8385164d5beeb7a96f787065bdab7cd3c124d95bde1c48b5cadeb2cd41c28be4ade70e3c1928378ade30e0c67556ef8706338ab76c237088e5976239847f2cb94c36147930c968f58acb53844a93e72d1c5c2815313e55ba60c3837cadcb04c4506566d846e59b2b5dc6cd0d9e183ab36d6a7088d4c360c392bf864a0dfa54ac19f2cda0df211bd2bf046e1984b728a95261a1984b5d530d87164afe11b86612dca2a54591838d1541498e38f9263261a11fc95f56bd870a2f8ab56c38517b5518ea318b32ad270a3ca0d4a95846e1984b729693152a1984b565693ad260e24b4982370cc25b94b7482370cc25af2b74c38b2d252a2e1c58a8aad2708dc33096e50cbe10c4b7496e12dda0f8cb58941b05660abcb4956b187c65ac2b76c38d153d5bae1c28bd0add308dc33096e5150e0e1c58f56e78ac21ca2b72c71f259e498ab71c38d15555b861c68aa8adbf066c1d493450a8d5b7619386fb0e955b6e19086bcadb330f430f8c44adaf1fdc3b652f9a5f21af2982d3050d7957fe41c881d10261bd425185612bfd5b5628f8710ada7036410756d187062aa2b67c32101bd5b361c48b52ad970e145ef56c9870a2caab63c8150f120612b62c153102a5b0e3c4817ea6630c8499856c18dfe1cdab5fc3891511550622c95410bb95a9624386670d69518e595861d16592a661c48a98846f518c11b90932d4a5ad41c496bd87062a22b5aca87070a2a72849c55321255ab61c596acaabf0f3caaf56afab76184c13786baad575a9c22256a38b8219c431a52d7870e5a8a967d2cf25ae23acb574237a8c65aacb5a82372ce25aee1c48a8cad730e0cb5bc389169508dea3192cf046e2a846008553270a18ac60456b58716518cb55838d16455ac64298857107620244c982b908b12a56556838915292a461c48a90ad5b0e3459756abad4a518c967823725ae23ac14784312d5a5ac4b5596b387122d5ab55c38916922d4cb558a88ad632a742a996af833205240e356adad4a518c967823711d60a3c1c184312d5a0e1459756ad870a2cac5908a872d570f8ca0d85530332071c42985470252203c25084bead53153c9c256a788e611fc35a56a5a8c60e1c1c596a3871a2c7a967c02d005e4b3a11bd2d72c561114116823704525a861f585eaad3f014c052569d863a0b42b4dcbe317b618745ee5699803a0292b4bc383154d518ea319671063a5a5616882d30d7a092c07e80a4ad27264caa084588bab0f442ea5463a8c60c74af0844507a251f2b48c38b15d95a3e1c18accad1b0e0c658568b953e5a261c38bd0ad0f153c39055e188e65782b42c4b1033a151ab41c6670d6d5a062b08c14acff11cc2224cf98c3a33e2b3ec3a52cf71c1c39d5463ace25594a31828f2ce210c4462838307162b2c560941b07c6214c42b883b1012264c22c823b011a58fab3cc31d0d7957f66da84f31b09518e147967108625594a3193850a9e2314ac5941b10a6203cafe9679070e2f44b0e8bd4acf32a7c551961d87c6496aa31c4312ce20a3cab2961d118a59e41c38bd117b6518c5ea5679953e2aa4551946387c6506c25184f728c559de19594b2ac47588c6265675879211ec22256738dbe0deab38c5532b9f0664ae7566f87a256961e195a4acdb067c9e0566b8db20dfab34c32b07460de2b33c8c1070e23eab32c383118d29960ff81fb14c9598e045920b09a613541e1813f006559862b2852eacbf587cb0e5319811600cc0a19318acbb0c7435d5591ab222b2ab2dc51914c9596606d83aeacaf07fc4ea56558ac235cab29c6eb283d594608b8142a4e7337c67e8ceb19a6319c2529272a8a72084a29564f805e593600e8148ac970e0c660564987063362b23c38319ed33d61c18cf4ac8b0c9c19b40d7804a035ab21c383197558de2529636ac830e0c66f563f863a0b5ab1ec6f707261caab1dc565181d58e60f2837aac6f1c34439880d104212ec3f78129030e071a06bc0d7089558be1d2962eac6b041c0e25633904e22343945631863e1ae2b17c7070e7d58b63828618ac570f441e185e4ac272ff4b098c04a8431bac28494212c0158a6555838717b9589e2e1860eac4b07a408e819eac470e4c5e45273a40e0c9c2e09272ac431b2425d561f87160e0c569561d95620e1c5f1560dac1a572ab0dc38b162d584eb098c0aac17309c3628c52ab7f582cadf5619871e585e0c3837aa9eb170cb085285a50a5802462d4f511895856379866f0e51584e60386c517fd357e6af8d66ac231c04307560f85020b5ab06c38b07062b426afc66f1abd582e1c5838315a9582633586711ac1581e2af85611a81581609b813513b5580e335867118855806252953eabff12e427484070b2557f628384f5181d57ee37f93daa4eb129493a87eeabf3308c6178c4b189a1294284953f24eb49d425c5441a8824f6a6bdc5651af557ce09b8135138d57c602d83eeabdf0e94abc55ed8db20deaaf4d21327e14a4e2519292abcb1664af1c81f1061578623f86b8abbb142426055db81b2085a6b2c6691ac9) (q (ReplayFast.packedGroup 6 0x11241e183d1003a00c406b812d2dda1564b3184f12df25c3460f8bdb1856280c2af82010b2a127cb5f570d8cc21792b7cc6610bca30fab76cd8110ea111c224802f2d5a036c06e8a9508920f0c1e8844708fe11ccac586610bd60aec35c56ad90ea360422483d1079e00c4223847f01b60374929812d0dce08dc15396ad0c3a5c64afc56af91560de2b56d6ad165524961bf837b05f20a9a43acd8101ae04b41c58447089203742398031003a0f3c1e1887527b61b6449285550b6a59b426c81af06fe510433082a6924b4f6c3748431124a1564b31944109e219841c196a38e1a21cc1c4882116a22d3c9038b4c924b10c41c18ac9158e249456248759b0211241e183cf0062111c23980db01ba04b4373808b10ea57b62aa85b52cda13640d787210cc20a9cb7c48758c5621d2947d677075e57b430748759b0211241e183d1003a00c4223847f08e60e2c06b9253025a5bb42ac966309e20e0cb8686612e1e5c341e183d108625c84375870d10e621ec43a885110725a8c1e884312d5e33646779717251d5abe33096af195a336c2af97238912164ab90c6610bca33dab87c5e519c55c3611b96ccaddb111c23f847324a610c41c18ac915962b54563865f2d5e157c31e8accad970e245aa566d81b61554b3656bf8dd6144c38656b5884e108420a91d2ad3715946bc568d8dba0de2975d2eb0e19263e4c78ab095330e2c54c55598aa212a4269947507865562b0cc5c9048e179a6c0d619025a46146c09619025a461448f566d819611cc10785b4ac6f03c4adb5619825a1b9c3308928abfb154425495d580b6549602b84d8a51f157c4118889289a586494742378cbe58aa096c12d046e5bb4a6a529b8ce25a8c94d94f0968f197c35a4237846e111c5a395fb08920f4423f92532c2204b4218965d2d722ff46058c0317f6159431e54638dc60cac38186e0a61b575415352d787122dda939c4a716d92d1e11b812d168e49cc22383892cba2d2a939c383168d475e1d78378a03f0cac1c0492589fa24925a3c12d046e30248eb812d046e2d1c0968c0b046e30245fe9253088e11245f380dd01b611fc1e883c30c3a300c939901f0aca2fea939c7090c1d475eaa68c030c3a2d1e5a38c00a2430e14591501f98162f4c5de83af07260f7c8de463dad464a6cb87412d846e2d1c0968237203e18f288dc38320975b2c5974cf9864e54a231ec63d025a55348258d0319f233c2825c12d2a9a18f41c18c3918961874620463d825a08dc8258b470c79412e11b901fabf6111a696d525108d18f611b863d172a04b4223844901ba032c018802f003a5bb405382a71a593fce2518d769a5b4f6c37486d901b65534218904b203e1c7c2d8837f09e2061c0cf8d2d1fe65c3493a83e32d19407e80f8d80a0974f6c36c954d0862518c825871f0b620dfc2788187070a2f6c5eb8da117a1412e48f901f8aae510231ec63d046e2d1e32f8b469ef7247c6c0c38307165afa548c38b1521247e96b96b48c7b04b4b3e954d046e10c4223844901ba036c9ed95fb006200bc36c86e90c7a59b438f8661123e0a9c1bf819f1b023dec7f9850909ee0e245be4ff387061874b1b8cda9ef70e0c9394da187c649d26c0cd2d0a1a57f2696c389174a58dc5c448458706277a31ec4472d3659741c29462825b08dc929966d0cc2237c48f865f088e112406e80db08ba11cc23f8031005e00741e883c304a60a9cb9196110292058431e96f323ae21141f0812d047a2e344f68b7f026a159480f412d9fe643fc88f911b1ef6412c88e9121025a04d417380e903ba138c95748459b4234b46c08dc507ba21128ebcc231872310460a83e1108b15941fb91d68c7b08dcb36863d2e4621141c48431046e494cb36871f0cc2247c32f844701ba036c2398449005e0074018863d07a211fcb919611108a5bdc2d884f1054e5c84986566f87162a4a986cb89261a2e7a422c447089211cc92983d108fe584433080dd00620a9c21886610cbe1c7c2d884f12cde2112b91c2372cda1c7c31e844708e656e2b90ca950292071c0c383892e0649d41f18ba787062d225d0c38316b921165fc8c3f166a30a41f188448c7b59b43308237088e112432f83d108fe494c31e9611174e5c545d083890c3e2ea25d0c38917412e9e11b966d08920f44223847f24a618f4b08866101ba00c41538431174e59bcb81930d2e3f0e241c18b54ae3b0e245cf571b8c3e3082b37d6fd261a57e65ee838516592e9e22483d1088e11fc92996110cc2197ca52844907a2111c23f92532c222e9c5d6c389175918f611b966d0cbe1984218863d2de65c44b378c3907c257e231ec2372cda1984223847f08920374b7d80db0e3600c415383d1079e494c31e9719acee0ebc1bc97178db2183a422c4a509725ac4408941b108a0abc4c9571598725c4e30f8c40abab1724aea56a58e525a942c9566facde2e5e1c48b96ae232e341c48c22ade731341c48bb2acdf50841c48bb0abb359bc2244bad8c3e2eb2986c4a50b8219c437996a3261a214c44388432de61caaa52cc3f0c3e311a5cac473088d2d6e1c18b5a8c7b10c4b89863d2c825c44b78463d88625c4c31e83890c4a2e52986c5c1094a208442888670fde4c34aec463da84214241c486eb169e2e2c2e086710e1a21cc4388851242618f4b1e872b051e2cf41c794a4ae27) (ReplayFast.packedGroup 6 0x2fb46178c3518625bfe21996fead5b1b7cb8c491f8db6247c2f4818724ad145e28b8a010a0a303ab05cb31070a2f8248fc4a101ae2e74b56960b123e145e28b84fd13f9247e06b8b9d09425ab4b0597310db61b5c48f85e8ad5b30746078bed185e30d461896ad0866159435f56ad983a2fb490e8c2eab13156429284da923f247cac48923848e248a48fc91f0c425ab46235739ae2a0decb9bc1e50385582e6278c4b184e2fdc219960a9247093c905491f849e248c48f57258c5a3122593c62d1861295e4108a57070a2f7c5e8921d17ad295e5978b21243a2c9a06bc55901ae5c9452b84a9230a06642bc97070a955cd61bd837d01125ca2b99c08701120df2b98c0c3019a085c955572fae5200ccb96c19512495abeaf781952d5d5cae28c850114a15abeaf796af03220582b94c331066600cab93c087010a071ab92c55901ae2e3cb5f8a57095222a48c281990af6134c2ad854b2bde59d447593172e4a1254a7a838307122eb45a48b59169a2d5424683f70cd247d2b92c4f12bde2e3c1c1972516b6316638686f10dde3162b92c87b10720e242c98b49091a2d62475d26d06fa0324475821703895a8e02985e8aaa31564b8c4a5781ae5afc2ac8b8f2aa2553c278838307122eb45a78b4916b25c845a64a2f94ae10cc517555196b6035caa88559171e5afc1c196a309fa145c50d57158386071c07c8216ad475c943788389175a5a8cb8a8b4eae4b316c62a8c5918ca318cb90c48f2c5f10ccb8155518dca0cac1d287072bde0de40c8962f054e08d4aa8967cac5f0e94195837901ba0bec2bf962eae3f0bbc15356af86560e9438396af06d55c6e2428738aaa312b436f86d7074a57bc1bc81ed115655424cdc37913361b82950c13b25420812b8cc52509a5035e2ac80d72e2f12a445491850332152c23e8b8b0b095c1e1e18444976719acade40d78afa035a5c2c6e5066217243704b7d88661b1206bc0d716fa5c1c5d9838909f62e125d9c38917662dac21984892e062e12b87c2710e255c0e2ae9453240d52b62e08671295a53c2a34c45528d2164a06bd70316fa035c5ce838307122eb4b8786c52e2b10cc5a456e9851e5ba2b87cb6708662d9c2af84952e1b12248fe570b8e1209a42e18610ae1310cc31e4b7d96fa5c22b82c65f27092df65be970a972f1b5c262871096fb2e5c5ce838917322d942198b7ca04f159481356b38aca56f298cc6150c222e8624183fc973b15645c7c65f28d9035e04580d708fa1a642c18b8b81b207cc93649f38b865aca06bcbad025a10c42ac918524a62e741c480d7088e112406d847308fe0f3c1e883c329ea1364a31936b17162edc5c98b8513e62dac2ae848d21112e2e5c78b7b26322e2a5c7c55f0d8a18f45d540d787122e841c48b9d230a2eb409680d7172218b45c740d7a30a035c2ac84310d8a2ed4375844900620074b3184f10e1a21cc410920717012e768c28bad025a10c41c48b8717322e745becb7d2dff129c2b286bf0a5d5be62b28728ad7f0e241c18b50ad6753d430a847f05fe1a72b30c4a72cc15a9e381832b2cbb0de41bd88ab03220654aa8561f825207d40e155ed86560e941bc55d987a21792967c553259e424aac5c033066222eaa52c8231036499aa20c3c308914bae2748d819036208a48fc247241504b6045812d0dce360406b891f1b02494c24f8447089211fc1e894a52b16587c24f94a51b02111caf68661185e308c224801d0062035c09692eb189a5764a2052eb97be1bac2af88c50ab2598c27892eb140d562eac595ecac3f312cb089714abdb529424f904aabb3156446254a59b02111cb2e94a4ab1719846c095d8a94b127c5d6c3832d65127e096849f175a155428d85b108e62e5422284a90786052a5d6cd81093e111c22483cf08e611fc5a396a70cc20f44929961128c657ec218961f175a57b4a52971b0abe18f4afc4bad975a562cb8f863d0abe5c0aac5d58b2d7e5bb61c18ce4ad7f4a6c1c99704ac3f5afcb0f96472caa18f4b71c38319dd59562af9654ad7f30fc6158c3726323042af6cc3517b22f0caf68c2cacdb0e4c972561f9b6e338c6d88c892bdb0e4c94d558b8c3e322a98cc5610c79127e09686e70116360406b849f123f15545ca85b5088e112406e80db006200bc00e83cf07864c6426c81af0e421984153892524da4f0436c93da893f127c6c084492b16553448f8c45046e578630f8c3cab17360422483c307a20f3c223847f093e494c09686e70862247c6138c3318a6157c31e8c452bce59dc3078c3d179a1b6460c9207104a209c42a888d283652ac941491f9b02112400e803101ae04b4b5f891eaa075bfc5f1491f893e587a43ac5650abe35fa24fcd81025a21d4223844908e600c41e783c3093e55349ed86d9123e15542da966d09b206bc49286612881247e22484470dce247ca8185590e42198430e95f8aa071874b14491f8dce10c448f85590e42197c5018c2b183e2f6c60882012a05247e1e183d1005e036c0cf891f0cc20dfcaf082bb0bd6562a947d6e31659127e6c0844907860f3c018844708e6036c06e812d0dce022caf688751b02112400e803101ae04b4373849f251e5afe2ac85252cc55ab63758bdd185a3084502855f25d70804975528f88920f441e7802f088e11fc06d80dd24a6067c30e928f2c51127eb5688751b02))) (q (ReplayFast.packedGroup 6 0x141cb9fd27f09cd5cbe411880f09cd5a9637a85612d49587eadd961f0e252e4610180d717225c2628f954ea93b06642a9949cadeb156c1c794f8a57f1c7cb9d929180aa071a933c4a70aba499a5c8c0d72dea154c0cc8b2797222c9c48692bf291a1b7c199854b08fa111400e83c325225cea95fc1990406154c06b8b2706564afca3156f5ad7e080c06b838907065bdcb5c8bad169e157c5a484332c021b1431e882316b22d5440793672bce13c41ea84e6ad4719acb1e561f80b6170c1f583c104e21852b09c6d90e2552361bf948d06f527ce00d802d13e5540e1588458a93b1b7c95fc4b1124a006c4f95291a98a17a25d9c3a52d4d165e177837884074a44a8180d7040606649869291164e154ca4e8597171614245d9855b2c165d0424685932e1a20cc251880d097612e409483d52e765a8c0e34bb38332154c2a385490dbe498c95f4597a93a035c1018199261a4a442a986e51722156c390961303ea5bd482597412c1612342cb8bb2ac272434aa1950d81961612a4ecb2925234a445ad541f875e49b2986c553171d4b3e23e8444a57f0dfc1bd82f926194a4610181990aa6035c5c796bf2d7214241c1838916922d645a6848d0dde1c34a0f8873106a20342cd961f29392f0e1ee925c972306642a992cf0a912dc62ad8592967f170c2f44a57851e4afa487c65f2b7521ee32f85ec8407080c06b890f14ae2cfc43d8bf71812309c62584a52c2521ee10180d714ae2cfc4878b7110f62fac5e083dd241a21cc406925d181921eeba084a507ba21ec2738433102654345e44b718406035c52b8b3f121e2f9c5fe8489180a10ccb818bfa967f243c5f68bc318662ffc9488c1c8407295c0d08b71167e0e241018b9117622da4aeec4a508662e1e283887b87ba12245c3420387060e24284970916c62cf437883dd09121c34439887b1006203441c845b2bba164c2cd803f026a074c10157098a120e0c1c48b49252212945a1961387ba12242198b87897211544038810967f0e245cd8b65167e2e1c286929187ba1bc49484b7181ae2dc41c48b7316de2d7c5bb84330a261224b818b6ca5234a4427355e38f221d1292fc3dd09cd47fe92f870c94af47fc06b890f2bc657bc0c381912e5e59f42ad961316525bf42528a571066164c247960aac272f9c5fe8c052e8a2ffaaf1c0d723fe243c19595e316525bf4b0988232dea412cba084332c01584e40784e707ba5d02af1c0d717ce302c5fe8c0517fe10cc2af84892c265c24af151ffa3fe2d6ab9dc1c3038e03e40535709830e197cb84530da61a0a9ca10c01b00620faa8ffd4212bde061c8ff838907065afc5d68b49169e142421983dd24e95cbe1d2967d2ace1a142bf5719809e0a1ab84cb2724ae179aa10d1ff2dee0e241c196bf175a2d245a784332841542e252950aad5f093c2f651ff81ae5ae28fdcb5b2a05355666183831811303eb5c8b8ba2422f4a5b8c38916e10d0619386f106812c9e36e85c9124927ce0a49738921f243c61985071811243e289850d17fd24360668b8a803f021c00f97348a2f5ca41bc40d58a2e141c2898a4b01aa352a28bc90d0a1a145a486cd430a023552475c3fd0c25177e04380291249145e27a8d7e856f419489d8f0122ea4354afb919482fb52bc0b380d924d9035e2ac82b72e0a05f41f2851707ce035c372890d0dfe1c842ef954f172e518c2788b852e1223aa486c17d0ab20adcb8284950a2e0f9c1f280d70afa5cec4f996ad091e055448f91ff098a133cb93972f170a1c3c8d848eb921e2434b9742b782fa156428b8b8f092a0f9422480d711d6149415b9747091e47ec5938c4b17ee10cc6134b278c5a5d1a475cb271865145e2ac84a9230a06642a5845788fa5c1a15bc5132e7d05f615b85170ab22e3c24a96af01ae5c6425488a9230a06642bd84d309b2156c2a5936b09e204a4218967511d61cd4a7a8c0f2c165d242468593106620d440188510f0e212422b808d038a07d4ba5974d02fa054c60a953d182505f60be840d20f95d36503953d14095d2e5e4953d178d5d265f489f917762fc424781532e91303e24a8c0f17da30c45e18a01185a054c245974987ee41f2b8cc2b70ab2145cb578b8f01ae5d0cb8c891f2e135d1cba0848d2e1a5bf42ae97030b2610cc41a881b2e115d1e60b8bf5184a312421984892e05514e978855d28a55d1621984892bc55c6624a8559183a303c5f68c2f18622f0c500843302a6122c842971902c604fc26c5743888e5c8623e847f2d815c6625584ad0892058c84245178ab2145c25497188a2f035c28b9720ae1330545038bc92e12129c9335741add62c8228bc51718665cfe60c84ff14155c862ac8b8f01ae2ca4b9e8c4b184e313c5fb972118315cf6316960aae2f0e1458e55e38b26578c299570d964a0e145ea57099846494e2ae8c14856f1564b8b82b6a3fb11f42c24fc58c5a188c62249238c2a183c133869c923f145427d89fc856f247c06b85592e0a5cecb5681550afa125449184d9028227cc24791e3081610948f98f2b245a01e410c810123fa3f148c58451056e2c824f9d6ad2e125c34380925313e5248e36d86df0bd2495c0438922ae1b2fd46128c4908665c32b56d6ad1852157460d5709982e2fd46128c4918a2310c2ae9708ad5b15842af8c0c923f1564b568559123e5c62b9dcc1d181e) (q (ReplayFast.packedGroup 6 0x2e3606b855716ad24360c8890c96ff1bd4bdb872896df128c37e81532f5213ac0c3881903862034a984b638dea1bdc6414b4b8aca5ea25a1c28f23f92cf637a8565094e41443944b3b8196161a4a2cca3197e315c65a921d0b7e5eb2472c5311046203cbc642af874e1a1c39c4235a4c608d437f95cf128a498c37f94e3055e537211acb3d046a23944a2cb7717625a4c5b448e5967a08d4a718b3d046a5374b49975c846b08d41c48bad11ca5a4c5d348e587062d2a11ac0d70aae4e1433286e31766498c11a94af0322061c2ef894524e62cec4728b4316fe50fc37e89ed0ab65e8259dc3e91766498cba18b3b2d262c8259dcb3b16da2d7c1ef843313c6054c83a4945a096251425284a7070a32d24a2c0d70aae4e1433292630dc608d40c881871766177c4a296932dd525165b1855b128a50fa5b1c38518ae32d437e978302a6286259ed26329a6498c5d997c507122e3459e8b6f16f62d8c2df83270dfa128ca9457c7a87216e2be2d2632df950fe2ab943f0e6d49ce2529272af8712942538d4aab9f1bfca69526381ae155c2b892a724c6573a41bd5532439035e41b80d6af830e4cbb757bf8c6a554c29957bd8db612ac98c48af8b9a22ba846c8172426129c2b284eb0e5a053484657bb83320deabdcc6f502a64fc4bdbd2e709d520de315883691071bac4415653a5ca594c4445641ac82309aa11c4fd28455ed629284d4ad7b0ebcb58c30105fa184a5adc3270dee210a41bc8372d6220dc5ad96bcaf67157ca8592e925055ec61c18bc4ad632d6c59947e78cfe553435b93bd0d690ace3f3875e855f0e142df8cdf196210cc1f196b10c760abc15947bb85b61eeabd7c0f50d520b843de57adadee208abd5c6fd2a4d31664398c58af531bf4bd057a7996a0e145b657a58cca1c82bd1c38516755d3eba794daaf43054cbc1579f8dfa0c9c3655783af0614c2bccd42f08a9080e37e82029a5b34b44c9577b871e5dba415c0c1105615a2159c2b32a815dbe37a84a70aca4144396572d910e2034a8c5701805a5cb268ccd190aca34a2b5fd4f92f0e15fa594d6bf165120deb8088372d7d5c0641b8b28adef0c9c37e8842a9335264396537f80ae4dfa5abd76f124927ce1c48baa906f035c41b8b5713e534561f08d1496af2d5cb8096f70abe0e0c1c2904b2e1a10cc31e9207165a209c4109367111a20cc27892e507621652b80d77d16af5e642af977b2e022d345ab84330c7a481c5aa882126ce20cc2789722ae030e24825970d0b7e10cc37a84a7240e208c41288271086215444683250c7652ac97249f393e65c02bcec2010a161652bcdc6c10a61582e1c1960aaf175e2c5f056f7870a5bdc59a5799adee2f92bcbc6f50cd625564aa8594af2b1bd437b8c80af271bd437b8bbeaf23157c2b08a4eab8b57148fec5bf0c6d27ce41b91fd0dbe12a44f95505aa0a24928fec553033251642a5890d23f927ce2a9819913e55e3e1c1978aaf1b0f84273578b87122d6241ec78910795dde19883712eed5e2617d9276af0f49dc24294f893e727cc4925785803600b40a457839b0213aabc0c47d0afd51a666c838517114d0eaa98634972301bc9a14b71806212ca41bc83701af035cb644837a93a2e4406b883728d25df41c183df09120e14b7e8b230332154c254918516e25c32a34d4692d720e242ac8b4f16920664254918509120f7c5a68b718a96156c5b8546997a62f5c5e88559095246140cc848907be152c2ad8bd516e310c427d9468906f20dcbbe848907be10cc22a8801103e0e149038383164920de5b88836a8a713eca2956cd886611525b8c3891692277c24484330a2a5c0c5a648378dc62f4c5e8855909120f7c21987210c3e11543328bdd100e4d9caa6883716e15b26b6683832d915b36b668bdaa93b2eb48254b91896a52745c89701ac9a446a3e5c135047a1f2a88dd70117ad2e465c8977d2bba446a5c8cb91175a2f7a5c8cb912bba0e245a4577f83325ce2b49c43307c6139c93a8811030e2154b49837eac9b0e0cb7e549d8332154ca4e976f28b2152c49285790af60ccc222964d2e29211e11e8846aefb0e0cba0577b96920e245e857798aba1652a52c4a7294908d6492837f005a08d2a52c55d294a4bc2ba7c81f107d08d601884b30469211e1f18993108e204c25c84a32e9d5dde93b82fb054d5dbe00d802d2e913ece1ee91e123ba113c7d9570583860714902c05102912e46aee8bd097171be4101c4a32a4d035e1018b9101ae2e2a101c20317222ca2593d50d042d080e101976f17222c9c2839204964f06642a980d7164d48162a997050dca1c84bbb855b2ef20e145908b31240a2c92bbccbd117c22f54902c48d0946164c419880d24095dde2a9819924c6152290bd2170e195dd61ee84c0aee7333c1c28b7e928b0e144a254238dde508abb8c0db092d5dbe06b8b9116525dbc8254b7189e22dc2bb7cb8b2ede5bf28b6c5c322d95dbeaee9740aedb199c2ad96c0aed704840b148a39146164abb4c107042e5d9e06d849aaecb360490357638aba2962b52c833110e5a92bb0c47d088d5d7e5b4975d870a32c2badcb79070a3312baccb6b070a32cababc4f50a1e2942baac4fb0a2a28f2ba9ccb7070a2dbaba8c50728ab515492e574f998e0e145bd574d8a3e1c62ba5c445003a5d260a4973aae8f157cba2c3dd0912) (ReplayFast.packedGroup 6 0x5dc2b50d6eb2de61adaa27c3c30065410e375944e9fd311242e383c30bd53f4e00d80312d4139de8218fe91cee05bc7e9575b821e0562821cebb1d2605d48214ebb82d205ac75d460788d2181aa32c3cf0885423636f86dd21192cee0638b3aa5fb0c04350439f82224f0c97e839ea31b1bdca3249b189c626c287bd0f723a20ecc8c6575988163c7a9b6d36d2ade1aeaba9c5530962065cba99755a59e152aba9c55329ba151c222819704593fcebe18ff31aa1064e0c98546ae9704fc0ca9738ae9319dc93456eb8d7a5bac35b572b8e120cb437057278a265caa1b3c3672e23048437056cf882210ac77d432d865a5b3ab80c05526115bce06480cb0d415bae23c8496ad9f0cbc01956b988ee125ab53c6a10d75485e37592168ea71bac3a9400380ca000aa71d4e32e29581e2b08d769a9b581c6a64d9f9a5210cc6cf56938a0e13ec5fd56638ab2482c019813f09a952ae67595a529555976685862519fd35366a185651a99297ebc88a5f0aca2942b05c5072ea9578e53195cf8aba2972adac0590291569666f855f19d534f62448d3caa631f4444455298aae4e12a81c11902361b825b1c6eb16c5539606580db042d538e0f381c2a9bb154c2a254d587262eeaa69c117038952ae6588cdf2e8a330aa45c4b10a8d50fe2448bf4a83f0e4cbd95265849a0b52931c7b30f2d495e04f82d2a33b19748ce91b78dca56328cec2a10b8a197432a865108fe5694221516b8cba44562ab8720950312bc2224945928a523a486ca810a1e2432828c501182935062868519147932760138b7a971b0e0c5fd4a819a96140c525490d89ea296a477c6fd094e10cc2b282031b0214ba24fd761093d00563158014813718743138c42802b005406b85571a82026c36f86d906620cac26a81410e22094c1b7911511de4144b3191ad056e24345d8823d1895243621994d2856f06642a5409ba3f6035c04d8d41171a005415b901713110ade06b82b7121a2274540490d81ae155c2d985b9121a12442c34b8d8bbe47ea15bc0d7095206644928031056d2a0610581af2919177e06b85570cca4e1226dd74f24390ade2ab91852916152a157c0c9018e0eba0bec2fd0505026e00a86e701ae155c3908d410136136c0be86df0db20cc426a82af0e720a9c356916b06f905f606b85570dce1c8426d954f0bbe5c041bd8379171a05f44558a810dae135426981af06de16e49e69223056d2a061bc85df01ae155c157873b0e720a9c2ba86ad00465f1a26dc6e701ae155c39083a50752553c26d86df0db20ccc1b88b5724ca059c2ba9317088e2a0226dc3a9074e035c2ab86e70e42177c26d8c9d09aa46740d785b30b7256d4a0e519d87520e9c06b8557124a541401187331aa616c264ec4db01ae155c1d283a92e02059c93186e72a9e1c8436b84ab099249942249317233a0dd4540c36f20ca46dc8d691690c6632746c781531501467606b8557124a006cb9d44db81ae155c1d283a92e02059c93185df074e1b9c39084d309b61b5c255844924ca1c441b79065235a467404183bd24ae06bc2dc805f2839495e03181a124ae2494854911504364f1408980472bc549962d886ad0e6d45ae0d785b8a11b0f4cb94505196d208f45fb504b878210026a9c491092653626a0c01501ae146c8fd4d2d8b7e18d268bc28b26de0a1267cc61f1bb932be37a908c8137005406b86e70135080e2b28202981b054c8324ba787062c825c9c2f3075d00563158014971b1c1c1d2965c96bb0e943ea4b4baa9a1f545a583a728392d2eaa6867f0faa15d435d83a72d9d2516a5591fc908f582cbc5423587063142101c4a724c9005611a801523f5026e2ab97a4802b080c5d680d70aae4e143328203002a5ae44a2832b0666211c252809b2e0a0e240c383831695026eb5c84a501ae1b642ab832b0666082c5bd838907061c445a592d3030e026a5a5cb5d169a2cdc5a589de81370cac5c9401581ae1b7c5ab97430db2155c9c28665055e0fa419986dd002a2decb82837303221f5493b94f92f0e4e8435786ad07a6017c06f9729013601dc08540158db21c442ab833316f61b642d28b8d29f200541b997488407412c06b8557270a19941f48203128a0cac19285bf181e211c2528ba72f262ece1f09526974f2fe460d8bcf07c65eaa5c9d41f06321aec18082fb06f9251619986df01ae155c0cc94590a9615bcba5420386560ccc36c83250dbe035c2ab977716ae5d0c1018bf3182a2484602891d17920f8c25186fd2a4e16f462093670faa2e34472c3732e09080e36f8b5706560c942df89450406553c02f84a50db2155c1998b7b171a5c140c3837329f2156c4724b8d84161694a1f4b7b802e0524b934203981a2f041f08202928b16fc5f38bfb177a2c8c5fe86fd0866129c1ef874b22d620fc400894496af15c4a2c4945aa06536a11ac235128a537c5ab94d32ebe5a4ca724b5781ae155c0cc8b56928b2e340c38199128a5c44a6a96f32ee612942b285311046203c27383e32efa32ba4a2cb8d0332211c4a297a72d265df46524945971a061c2538b7b0aca23944a2977b2d4d25162b284a7128a14c4413888d27e25e8a4a2c94517a52deebad96932eb1211e5c98d4116f6345c4238c0c972716fc5c99753113a128c37a964d194e316c67c8bd6972734945c98d5318520f8c251823d1a59))))) (q (q (q (ReplayFast.packedGroup 6 0x5efe21997beb12b172c32858918cb219e4c4886b4b127197c5a39891b0f61adac47c09f05ad4fae37393eab11b0a741bf588b94020e0c50f58898d12183a9c3c01b270d621e076930eb10b0934c41c6630bcd45b68b696c0af9f1214be74f8f83da3e3ac40c6e527be198ca83587f80c2018c0338e8cb0fb018407682db0181145e1bf83330291008e01880290046006c28b5311a6224c3a494c6e7125161eeb6093bd24ed61e62af95bcaf6f1bd4bdb872cb0ef128c37a92e50ac213ccbdb52a1821e073c95058758a9e155c0cf58178ab2605abc8c0492f2161ce0299308b0e301642695271a4b6128c9385513894e544ac37c66b0c6d44362e5910cb0db045c08d8546b0d7156426c58698cee504a7b1c1a903463d8ac33c2e904b96196272869b090a1ceabcdc475080547be2af9213103e5e6c39443438fa2206c1a191558d9213b28a6c5b1020e16ca848c51b0e213dc67b8914d0be645527b8c5f70bea47ba7b3cf67034e068c7b84f679ece06a484847a58f4a3d129cec69d273a1a7a7ebcfd5034a3f823d2cfe3034a3f5a3b3c7a50ecd1f0e180869c840f081c3ce87c2b0c7618c0bd816f20b1618ec318e84b09f11dcc27586382e23bcac30c02d02854fb62aa93ecb0bf044c0ac585d8226062ac2dc7990f1a4d82c2ccf210a563c6ac2bc47d2ad16156294819eb0a70f1c1f65311a6220c3ac28c3ed005e050ac27d3cd02121262c26c2e90ed1612e06380db093161162399706ad5f0064c224fcb83e20592735cfcb2d5e39aac24c08100fe3d92c23c78d0f314ad610f82ab2569611601783ecb08705a479f58418cc61792581cb0313a60804566583f8c522c4ac1eca0113fa1584506583b81fe078c10b5839a11a0de2c1bd715306b078c0e1583380960522c18c0ff042d60be0b28163018e60b600c8218801b0034c15c011240560a62b09827b04e08040ff89ccb04f286c0fe8ac4b04b60946768a2b03fa2b52c12d825161207ec5375825840207fc4ed580b8cb6602ac11c54f0ae2151ac10c80d21b11d3e92d874f2049607e33f860e974f016c1294b49974e2d22b29c4fd2ca5607609884c0b0371b6c2a3854b07a24b3aa84d5090e5960662a99384ad8f5b1c260482988fa110a2b4c56903161e344145817a416134a56bc48b15ad5fd602d8f9a9eff0a3c1588f7ea50713dcbfa92868e9b1bdc3a69282a5630a8c14c80d68e8b078404381072561011e1de80470e89004e05f80bb016e004a999c10300d207cc9995815822207340c5581388e6384c052801d00a6089422258118206603e2d196b8b01b192ca774fcb82ea05bc7e5580b8b8a1942c04c6790d6d601e33c8650917b154445e58058e161492c01c5cb1295600637a874d25c95ffe0cc9672a84b1b6436b8199284a5162bbfc5532efd5ff63258444aff7575c06b57f9894613a2bfbc67924d15fd6a388872afe743dc36e836aa867252c150968c92971974a194747843a1d1c4a557ef82d25fba303c55b0c0d443632c910c856f154c15b559b8cc6566aa0ac0e52829522e2a9948aaf07198cbc154898aa25222bf8c1152815095e032825684b70b7412d551d810654723e2c0630f8950460e89410a2db1c048b657ef839e5d6abf6d11501ad5f362a797ccafd7016492c8144afd31bfc39b830129f15f9e2918e38afcb4964ada57e38e0a1c42bf0c5a30e215f7e32f97dd8fce1f52bedc10309315f6602c83eaafaf15dc2da57d5820e4b8abe9c29906f95f4632f85e6a8771a14a1d57cf85ea53aabe6c5710b694c1698286b4af974034780816b20c95f262af9282af8f015402c81c0af8b0324065869caf5b036406d869caf57197c3729114af53021c045854aaeb35174bac8f169e5b47dc20c8f2c86cb0d94138836aaf4f0a044b557a586321a0c35d54ab8dae1b64093401f810e022406680cf2782007a012c65f0dca0094126831d2b76179c2e294aaaf47170cbd0c70904d24c62bc8c0f7014d5e362e383e50bc91e4e0738792ae9717b42f385c707d55d26496838312c55abe0ba81691d095a8632f83e72d5d597636e86d506c952ae88a96a08eaf1e343ab46098c121b828dac4a5097d43de3848614804b197c37293eb00492976b94974a804b197c372911501ae17142f3824f0bca51f432a80252e0253cc35e40258dca197c88a80d70b8a51f4934867b0cce17942f3824f2e921c8488a80d70caa0fac1e0802524b2154c29395b501aa15f48da96eb0d7a031c083810302c2070473b83752956597452e8a6f14c6157487b54ab81aa149c52f90f70ea652aa8dac27b23695e2e081828aa36b0684190827d264a06440e081e703c6035483291a5236a403478090a902d6138c983574b8ab25d2c01957838b9209242f3577d8192576abbdc1c9038a045ca62560790ea581c6ce572f83ca07027e9c5c91fa5580601981952e69569ebae8582ab472ffc2738c1ca89f0dd40e051a183ca52328bad72f2c013abead18eaf2b4e39b28b2c3e509561362886c6770ca1440e043808906fd3dfe7bf910d055a440a7e9c65f1fa53e968b49175055a3e92888d18f233e1c9c8d05107a8fa49a27cdc08b289d3e3e0f9837a9f033e048b28f9b056244427c0cf8105560ad47c74f819f020ab488357778dae4c62a45c19729155dce2c28548aee308dc222575f85de0bd4328575d818e) (q (ReplayFast.packedGroup 6 0x1ee23ddc419207d1ee600b80270286021404387b908320a4a3dcc8c30f4b0e0c4644363a7f21af2183c0d1019a22a428d857e802724f400941f78bee3c8a009c01303ee0c1c2e19885019e030c191890f04de3a9a183d7330026030c06787a503ee0c8c32f80cd075e0c1c13d8362860f004c0fb8307019e00a41369583136e3b442fb8efa8f4b004c331808501124992183c08501120c1c3319264860f0a0418343639136179a183c089010e0dfcb0988f083ef267c0fb42939ed21e920fbc8d906c6004c4dd88d312c62364067802904da6324066808b00f6009c04480872a9e059c0fb87b911c61eec1498eed1dde3b7c7508ecf1d0a119c171822103aa480a149d87f002663242eb808b00f602240438307055a0c2c1498e9f1dca3a0c31781d508ce5b5a3ddc08b010a01ec04480871caa397472d8e4d1cae394c725822108ce0754abd47b9810a1eec3dc8e5b0bee394a3ddceed0bee3b3a3dcd87f01a2033c045807b0112021c14985f30bee3b3476b8e9d1d023b7415682db08ce075434d86a30f790a4ec3f808b0112021c78d8ee31d4a3b5474682e304420ab40ea811311d20a4c3dd87b9086a1e440c748d9802623f44dd838911b1258eb9980cf019a0eba469c01311a63a9c4dd89bd12c639fc478c92d071223c24b1c96311b2560c1388e609d4f022404389b306fd26f6044808704f20dfcb09896291a7004c2e19733019e03341d787050c2a26ec46982792b0626f2469c0132e66033c06683af0b861c1430a89bb23f6560c13888d31cc302140448e519cc23a9c72882ab1cad3a9e15682b11d853a6e32f86b69cff632406880cf29ea397c32f869c9cbf170c38086152e1e56ea4dec38511e126ee04280892a41004e06180170432004a4d9c6d91f5d267e06180170431262e79b85db1e8525d604580870dae22dca9549598b0a22de2a7854a802722dc0098959113a267a4acc89d136d24f61959102916f004c45b893d0bee25641c18918927b033c014826d0056005c20583ed1da5004e04480872cd6022404389752e66004c066861522060d54b5e48e1834a081246ac02b002e0fb21b1c38312590546384815080270224043801306f9054613486150dba0d8a009c8dd0026560c4dd808b01123b8477e81510c663c120a8c0132b06262c4d94013916e24f44de86e311ba1c142f780cd010a009c044808711aa004c1b6815104e209d4167816711c21cd4b0886db0dba5412470c00f010e238410f8e9b1d9221b473f48e18112021c74f8e831dce21b6436932b28a12356aa7815104ea07de066808503ee395c9fe80f525a6397a0fbc0e701d2039477892d31d5905463829858802726f41df846700ce033404280270112021c0fb8e9f1caa235400987350c263ba41388ec104ea01040b38edf1d060b840a84013811226f40fb80871d3e23540428e55077e119c38285ef00ce03340138ee730b209c4760804102ce3a0c08984e30026054246ac5ef06720d341a786131d061cd408992491dcd07de4de83bf08ce553c27888dd0e0a17bc0fb985891371b7488141f780ce033404280270112021c1a6827104ea059c16781f71d42395c7618e8500820ac40898151113623540a9801283ef02140fb82ad055639420fbc0cd004e059c061889b11b2235447087bb002a07dc0a7820f1cf926f6aa784f111ba0334061808b010a022472e8ee5137a3a9c1388ec704ea010410f82b1059e3bbc44d88d911c24bb40fd8015041e3ada753c08901163b940438ea70bde01ec76b861305c6088439a93b31e4d26f604580851cba0334074940d25a63c9249ec8dd136626ec49e898b8cfe18a44de493d810a0224309827104ea0b3c478893d131618cc730ce551d820ad476f498b9cc23bd415a8eca927b022c04280891cba3dfc77248dd8e0a172cc4448b7916e237449e871f276e262c4dd493d927a41e438298d30e6a5cca83cc93d20f25ea406880cd0b0d41e6044808720f124f60438ea5011624f2c69c0891dc6022c78d8f230c1e18cc2e589ba9317022c78d89b312f6262c1ef8f1091bb1c04389870101123b8c042985904ea09c446e8eed059e3b14155889ab0b3021c044861512eb1b741bf48dd819a009c1b681671d1a0224771808504ea09c477682cf1d8a0aac46e88d4916f00ac00b88b707da021472d808b1e363c44228861f12e9267e30f89b2931700ac00b897b07e210cc454899e927b1524c2c899e916f26dc0668027113a24f445b81671d1a054c4c558d18cc24e12c67c4a708665bdc4298634b19b198ca3658cb8b8a00bc150833312960f6c1bf847f033a110ac64c08901160f6ac63c0fb014963061bb86e0941f630460449f581fe4dba4e2c9f5141e04dc4e258c58dc61b9c291409b813630dc3108c3ab1871b943158625186d63061f18bf6b17f150491c58bd88e61262c5dc383143162e621184291c7962d6c5298b4b16f087416e876eb16b13c4a2e58b38ec2162ac58c3e91c7562be1f48df2ade35bc461956efadde30aac56c589093562ae0ed975a971b2e3465a58a984525fd2c53c6d32205629637286e707d14b6e02792dab1471b9437392da95632bb409a8ab0b1430e0c62256edadda30b2c4fc38318cd627634386b6b1370e4c3a65899af9e1ad2af1c51114a528f64fe89cd026e28f252fca5f2bc629bac4bc70906d5) (ReplayFast.packedGroup 6 0xaac79d921b2655530e9878f36a96f09d479f43138d4e0c4a994d32926154e8e2128f429dc34e347a1425f80de004c06f94bd05b20bf41798f3b1e723cf4110825f0ede1ec43ef93a30c663b847a354b58c1655ba994c03b2651524e16f82ed1e7a3d3c084847926453b7e76f936984f23cfa76fd36929263b7c7a25493a6ca3d4a9b4d3651e864da42108f4aa6d33d3c9b48f431e7217d44fa8f37131655d420e87b11e9221342d798050c5d4da63538fc8a497109420283c11e853b7e91b801d1741097e00985f70bea3d149b48f4e801f076c031833d1dbe1db496a92d9001e097a76fc00900165682188c6a901ea0b6417e82f91e723cec76f8f372592492c18853fd85b20bc41798f391e82088419e93bf84be1e04ab153b9a68608221adc1cf03a23cc41ad8f40a767047cb88539b843e0b8c3b7535988263d229a1c16f1fbd4cf616d94cea65710647a2495983e61cd432589590b0d4ca679f82711e6d4c7e76b8f36820301a408080dea5f3104c20b8f490b463d2a976c1d105be1da2059c0b3017a118422f846308ca3d147a38f4d1e9e022ca4197cf1d9a3cf2966c2dd05c63cf49948f3aa4cb11e439a85a30b0949267638f44a3e74f8c90f50af8792487a83cd2bd296941260368dfb261e01d479b8035044e00f401992bd1e853fc679f83511e613f967b486c29fbf059c7984ee988da3ba47a64fd985be3d027e4cf3d1f5f0a0479f4f7f8bee1dba7b4c413080e39249b28f429b930bec23f864b1b92111422380310a76575c153431185560c427abc3511e7d3d4e2058f429deb0d3479f46178102185a76fc4131dbd2176155885c9dd3119c2308f471e92022c9994ee78d4e17d44168ee5810201fc79d83751e6520b616e806524061dc43de821b044220b41548f3b0ce60dd4318837112493b8623d806f0d4e17d416e94bd1e764b243d887df0ce618c4b3a4edf9c923b5e13f8f3e9da749147a24ecd83ce120403780131d9a505c06f8f4901fe3b3e2158e489d9b182c79c82dd0bde0bec3418f3b0102088490192351e923b2e22f8ec7a48a3d1a761cf3121064c7a760c2711e7d3a9e20b8f4a9d4b11bcaab8f4e9d43072c0b24e9f80d63d1274ec5ff077611bc1fc4e85a6b2081e1d981d1040d0b1e16397009d07027c0e44e7f81be50ec9ed84770d71398619086bd02060a3272bce571e2e104c8f04e57880e10347944e558ac60a32729d20d192d39360b9817902f63f22722ce4505620aac7ab4e459ea60ab48244a8d859e3dea526c90b1499278e4f18e45151a04d45434e45825e04c459149e393c6270409b89dc8327154c0c94e298c16539a713c4a716f5385eae18ef895cf535c80d49bd937a40a42288f48937b114c2268f46936b15d49ed49af9cae0b524d4c9a90bea17dc72249a99c5217cc713491980aa628a489c37f03d60de244bc9d315ce04d455541458dc605540a286592452225a485d6052dca2aca480c6dd0c920dfa47ec583137a037a476c6592ebe19f435b489788ee5d742c2418da926139a0a2c6590d6a1af433b93a1031a051444b84cb2709225e32c86b50cee4e8435e818d0dc61c842ce851e828b196435a867727420514a5b86590d7a1ad433b93a1028a0a04205841123350636bd38718828b196435e818d028919ee20e91f0831b040410c8281009e465c20e91a2828b017c32c86b50cf64be435e801329d605544b581451e3a3ad420e8f11031a4e123fed47d07d1063631884cb0b3a14dc78d845f0afa14a42a9853907d23a9474c81cd00b64b341f58e5b0772069421d87fd0319051602f86590d6a19ec97c86bd002653ac33b81550dc6225c21590e901d61c84265859d11da453c0a285831352072c0f891c11c2e41f20a2c0eb0a52154c29c925907d242bc74c81cd00b64b347dc8037034a06343c7875900ea05d40a290228a6f14dcc2b48ed84de3a6444e826d11c7006c99e48a99e5610648f941558cb2553c9e7867931225b0435a855b0b46055244cc08b01124e6a3d2c6db0dae607a009c0130f4a394a009c8e32556238c3d2801311da22a4461889911fa393444f870b03f63f7c49e836e91db24043d288e30026009c00b80890286244c476861d221a2462480c7a511c6009c00b98c9028623b648588c31202248421988ec8f4b0e2c3d248ed811602140438fe5135e42540d48f6a8f4b238c042808711da07043d248ed91c6009c00b88ec935f022c04280871fca3f62476d2ab0285238e00988e31ca639544d78625136a170cc42838911d926be4718e55002618ac4d74e558c5a004a729c0130c5a249a471c0cd0186085c4718e531cae39540428089277d395e00b80291c95238e72980170052395c47182529caf021404482cf1cab530c1c4838511f9394e32f86e5019a030c88a820e9c9b22a401380170291392e18e825296f710cc9a1852e937b0344066808b010e5dca4ddc42b084a406a4b1c2b1055a3fc2009c963002526de18e86b692c7034401583fc91e319749db48e98db21b7430748e3810a0224a87401fa772194a009c013003e5d22464d0cb02de416a44dc16b20091ee606780cd0112021c49e83af06f9007e3dc92ab019a030c0158017042e227444d88c9003d23662e084a72db9234e20c88969193553c2d294f89137155c06780cd004e0ebc37f909116f51ee606680c3041e))) (q (ReplayFast.packedGroup 6 0x1fc0318771253a17fc13d95751e6d4a961ae8f4508de07e479881d5017e01fc7508f390bfe22127abc4770b4615fa753c35d1e8a07e4798807f03aa043405f92d509c23d2c2718f4d00c61dac3c693c3034250449a78f349d430d747a28f3f04f24dda74fc2f305f23cf479d95a10c2d25669b48f3892033d04a5e8f3a8f5f07e47988021004e21349de81091e824c8c19e8f3887ff0dd479d435da75a11d47a480cb003208647674313a96e3ce2175c1051e6a05bc95242978f1e4b64110825f867a09620fcc02f06263d3c1ff952b03f20c4c7a782ff1e72097c17d8f3b252e0ce4175425f83f20c4c7a782ff1e72019408e8f3305f63cec11082f51e7a568412f80dd00fe02fc086802f0f524b64965878d0eda0a5c0c784670c620d721ffc1f906263d3c17f8f3905f63cec11082f51e7a56841808f4101ba04747998121023e02fc6fd85ef0c023d14b3587af0edd0c4e0fc83131e7a0bbc1788f3b1e7224043d483ff0bde4b221ffc9010f5207e41898f3d05e23ce41778f3b04423a7c0fc80dd07fd240608e8f3303f20c4c79e82ef1e760bc479c822104be037405f810d005e4b2c3c68297031e18c4319835d8a52112c7a3431386263d141ae8f3903f20374017826708090c4e1ae8f3912023924030811d1e6607e417e8f4105ee3cecad0825f019201fc05f810d109a11bc3b892a90e92068418983b3041e3cd2189d5a1062524060fc835d1e720bf417b8f3b1e823b7c79a83b32b424ad41398f368c1b56842ff95b7263d0d7601789592b42097c08e8f3300fe02fc0fc80dd005e21341fe8f450bfe221419c816484bf07e406e80c9023a3ccc0108027017a07640e681d71e9a3cd47a0923d1dbe3d3c724825f1e8a104c97c96b91e91097e426825e83f300bc0fc835d07fa3d121aec35d1e9e009c010884d03f2037c0708f571e82183479c811d1e6602fc2ff846f1d4d0d7608e8121023e37eca28835d12021b821aecea1109a3d5c7a0835d075d514675081f91eae3d04090811f005e37ec97e85ef0c023d14a2884451e8d51460138021109a07e406f80e11eae3d043068f39023a3ccc05f84671d4f3a9c0e68fe51e693a9e03f888506724de2750c027004221340fc80df01c23d5c7a0860d1e72019408e8f3300fe048408f80bf021a00bc6fd87310e6a1b847a681d91d4e3d1c2348ea09d4f191c2224ea181821e44a2841f99d42183408e8121109a03bca5a8f4908ea11dc2398f450a9a07e472480eb1e6a4b4c75341f99e6603bc7a484731e8e11dc7a6852b08ea3d3c76f81c10c263b7c79a8f3901de3d2423a8f450bfe2bec0fc8a609d433d5c7a096d71e7e0d3c75056d780325b9423d84731e8a3d2406596d6adcb0474799807f017e11743068f3900ca03043c880cb021a00647a394511e9a120423b8f451e925b5e20982191c9159ae0eb80bf021a00bc11086172592063c23387a90a523d1c965844b0c620a5aa95d56f1e8952d60108027109a038407780df08f23d227ecd82b07f13d5e08e838f12ff047c1bd495988ca11bc7a4921f1e8918367ab82ea8c0b181430686e085d721340b240bf804e0b64010884d05d625647a7802d017e3f64136868b01be25fc7a2841129633d240819377883239227ecc0bf296e3cf416f952a92ff02fc4bf89591e9d25fe01794b492b3256405f42eb817e0bac7a7895985c2533a304d4511e8d0bae175847909063d24301c4111e890bae01382d90042213406f80bf005e00640168dfb2e520bac301826d0d361a8419083a51fb23cf2301c6030c110bae017802700420064b9480bf05b20434016884d024212c40928f3108963ccc7a382eb0bde182c7a2837b10da4ddc7a642eb84da57bc35040bf81620b64086802f00320084013802d109a3ce417582e905ba0b8c7a78f411e7a3cecb35943701be040479a8e492e520dd479980bf054e25fc18f8f3729621a6c7a68959024212c4798844b02de3d1c987875728a125666fd8601265502fe79c82e31e760ba47a083752cd60bac7a7884d017e3d3421dc73512b212c42c340bf9e720b8c79d82eb1e9e192c7a3863105d23d041ba8f33017e0434017852b28a21e543ff843b077e2e847a2566b9e720bac7a784831e8a00844c592cd85d63d3c42684792599584e39b86d50c9d58160ef8ea1069e3d029dfc2eb09c617fc9df54c388ca11bc2358f491e8a3d1c0458862a9271c8c79a81cf067203840618f3d109a01c40b7810b1e7e0d347a0949307660e743ec875904e2530aabdcedf1e6a120cabd85ef080a558e1e09562aaf70b74078821d0ede4a74abd8f4d08c65584ae1c0831d8d55ee9ca9563883a3d0a971c2f525c5535e79d87bd81020aac3de5225a53a268a426d5631c9221347a280db018e4892770c41f1dc148961fe8faf803a0862077c0ef01e655ea426c84d131710447a4484d909a3cf4ab18faf1c912136c2595631c923b5c35195631c92488c4c594d71e723cdc10e8305050a558c7248edf1e6a0b740638f4308163d1410c801d244a17bc3b787b125b221343e0862f10fa1c2c7a083a306dd568607880ed2af73cd476f8e48a9af558ca6b431385c20c4aab1c0db084a3d0c20c938d1e8954ae77a8f40aa43155426c53f3a7e63d12924c46f08d64922a6bd3691c91533ea5b8f3ca62339247a083b305be03ac7608f372622) (q (ReplayFast.packedGroup 6 0xd747b48f44815f1fac7a3400d86ba3d141ce8f390bfe10ec7a6800f0ada065c0fc8f31017e0084013800d039e3cd476f941726b23922007c197073a3ce41ae8f4503f23cc405f825d015e0ffc7a785ff001e3d0417982f91e7a3cec18892c91e921ec43f894fd1d3a3d1c9108f42815f03740cb839d1e7210ec7a6835d1e8a07e4798810d015e03bcad08f491e7a1ebc17a82ef02b63d3c79d87830bfe48921ffc197073a3ce40fc8f31017e043418082fb1e823cec0ed833d265909760cb839d1e7210ec7a680111e6607e479880bf021a15047a3808304ba0ffc7a783011e82076c98e43ff84ba0044799843b1e9a15047a38529032e0e7479c835d1e8a07e479880bf0bfe003c9938f410c660be479d425d81ba065c21d8f4d03f23cc408680af01de56847a48f3d0f5e0bd4177815b1e9e3cec3be87f910ed065e1ce8f3908763d341ae8f4503f23cc442684e11e96065c07795a10ada3d2479e80dd0b461ebc17a82ef0afe3d3c79d85ff1346573443b419786ba3d140fc8f3109c23d2c21d8f4d00223ccc010802704ba073c79a8edf1c92065ca0b9358832f169406480dd2472065ca7b425d84ba3d041ae8f4507ee0e7479c80111e6602fc30b83fe84bb0d747a281f91e620e7479c833d04ba3d3c03583f7017e0e744428f3884bb09741ce8f3906ba3d1405f85ff110a0d747a2839d1e7217fc333843b1e9a0044799802f0042009c42680810106245c79d8f4708fa150422580df16761934b16425d873a3ce421d8f4d00223ccc1ae8f45005e213406e825d0102020c79d8f4705f615042258f4f0b0e19342ff962d122d09761ce8f3903f23cc403180bf0eda4b6412e8f4f05f64a5c79d425d86ba3d1405f85ff04b90e7621d8f4d0c1a0bdc79d82ff1e9e020405f82f11e7a56840fc8f3100c60bf47a081db0ee61ffc43b87690f2e1dc43ee876d0efe0374086884d10da3cd41d9839d255e2184c2182791c910e760ed857f0b0e1624391820902a60e7243bc0111e660d747a285290a8221dc7a3486d8c1a0bdc79d8081017e0bc479e95a103f23cc403182fd1e82076c3b987ff05fe3d3c06e843b1e9a0044799835d1e8a22e42708f4b0b4a21b491c8f470a5221da45ccedf1c9218341788f3d2b4207e479882fd1e82076c17b8f3b01020374064843b1e9a004479980bf021a2134957908326a216940cb857e8c1b18341ae860290df104c7a2486d88fa62fa417c47d0fd71504221460d88763d341ae8f450042009c4268f4908ee52c406f456d8042009c42680e101de037c23b8f48887710ec7508f3888771fac79a843b1e7a0d747a2860d1e9e17fc0fc8f31017e3cfc41780eb0ad920be0ee84e300191fae0088f33032a10ec79e8105109a083a306c43b1e7a0044799884d00d6183479a8105032a083a035c0111e6600bc035460d88763cf417a94b503f23cc40ee835d1e8a138c05f810d255e05bcc21856d8502392221dd5a103f23cc40ee835d1e8a138c05f82978bee0032035c08101063cec7a3847f0c960674225400d8fd600341fc401186ba3d140fc8f3100c602fc03f81d51d423ce43068f3d087656842f780111e9a138c23687730fe23f62008c60d08763a840fc818729560d747a2801108ce3d1c7528614802300447a782971e821cd4013860d1e7a01ac010884d2b4215b406f81f91e62075403f8063017e04343b5878d031e14a459d42978c1a3cf47508f3903f23cc419e82968c1b00447a78ea11e7207e479881d500fe0d747a280bf021a0084013884d05ea52d42b680df020204140848e491e6a3d240b7846113621f147a68339067a182698b8f408adb00447a7835d0ada3d1221dc0111e9e0d747a2843b0adb11e44c5443b830e00bc00c8021004e21b41ae8f4503f23cc4426818700223d3c79e806b0c1a3a8479c833d1e8210ec7a684e3004e008406f95a103aa02fc03f806310de1dcc417876b0f1a043401786090e4615b4294852b1e8e192c2254609ade6192c304443b804e008406f802f003255acb94843b06fd21be0fc8f311d423ce4306833d1e823cf403580111e9e061c1ae8f45005e00640108027109a1174236846701be3d347a3956b0c9621b6b94837e8c1b3cf40358ea11e720d747a281f91e620084013884d052e3d04306845d08c23ba406f86c31c92217c79a460d9e7a0a5c7a095a100223d3c0fc8f3103aa01fc1ae8f45017e04340108027109a4b5427184e11e9a3d2c91e93812ad649949ad429780d656847508f391d4e0d747a281f91e620084013884d08ba118406f8f4902061b0c72495f71e6901aead080111e9e3a8479c81f91e6207541ae8f45017e0434017884d01ba0c0417d8f411e760cf414b8ea7031e11b423385291e9a3d1c22586910b0d00467508f3903f23cc40ea835d1e8a02fc2ff846f002201ac79e95a1254a0cf474f8f4080d7004406e835d1e8a3a8479c85ff03f23cc40ea810d109a0bbc1798f3b1e8208849fe833d277e138443792a51e9a3d2c3d480ef0f1a3d2445c818e80230d747a28ea11e7217fc0fc8f31021a0084013884d0022038407780df1e9211dc2398f4d10da3d1a008c35d1e8a11bc7508f390bfe07e479881d500fe018c05f87710ee64a743f892a525523cf4306806b1c92004400283f902a64a52954c1f91e623a8479c8f3f06ba3d1423781d5017e) (ReplayFast.packedGroup 6 0x107c7a180e12ac23d349ca886e80db003c05f8f3100d23924001816f1e6a1b0c20f8f4300b601bc0828f3d004203843b782590bde053c0a9806d1e8a3b9cab1956f1e9d01be0348e49083e3d0c00780c50186003410d803308260f047a2400380423b940018005801e02fc79881cf1e6a1b0c0ee8f4d00d2392420f8f431ed24e547a24003807a3cf405f8f31001e038406580691c9201843b6929500064b64002876f07ee4fca01ec0211dca02fc798800f020a3cd40e781091e92038406580691c92018494a803d00dd008605f8f31001e03840348e491e82076c0778f3d020a3cd40b78021299e03be00780e100d2392403080bf1e623d040ed82210ed21d540cb80cb01de3d0c1138f39067a22140fc85ef082616047a24227832e02fc7988f4103b601a47248061001e038411087690eaa03bc7a18297006a00ec79b8227001e031406180691c92003401983c126550a5e0cb80bf1e623d040ed80691c92018400780e104420034426929526863cd418986c281df01a4724803d01dd08860cb8f41017e3cc400780c5001a0204041800100163cec7a382211e6e08a4bfa8f4301de1d543d3825f1d823ce2077c00f01c201a4724800d109a107c03a86c301dd08860418f47032e3d0400782211e6a3f94769422180d2392403f8f3301063d1c0048001017e3cc40ed800f01c20034426816f07664ffc98781a10eaa1d6c45387d70ef61e747a68861277215841cd4197817e3cc47a081db001e038406280691c92003419c81971e720884040808300123cec7a3822f052e3d0cbfa8f3706261b0c79a816f02af055c951930e852f003c0348e49052e3cf4084841f1e910a5e1108009067202fc79881db001e01a4724841d0d863cd40b787db02ad088619c80691c9210ac0fcc00f01c201a472480611e921b0c0848f3528223cf20cbc0bf1e623d040ed800f01c201a472495c9017e3cc400780cb00d23924057c16f1e6a1b0c20f806f9e864e34437406d801e038414b400f86b63d14007806d09020c447a6406d80de3d241ad8f4500d23b84724400f80de3d240348e49001e107c7a1400f86b63d141e0835b1e8a0ff40378f49001e0d6c7a280af00da3ce4ad0848308f63d3c7a386a9010610042f7835f105a3d02037c00f06b63d1403780af00da3ce416e80691c925684426847503f2004c06f82fb1e76088430b85ef084a065a110c1f906b63d140378475109a004c06f830106b907e61ad8f45073207e47a38f4f06b63d1423a884d00de0e741ae94bd1e7618cc0368f39044202bc16e836925910e760fc8f4701060d6c7a28475001e01bc057806d1e720b74ad0884d073a185c1af8900873b0d6c7a283998bde5e6a1afc00f015e01b479c82dd2b420034426888506720cf47ef435d9e8211d442681df03a23d3479a93a1246a169c3ea858483f30d6c769400f86b63d140078f4f08d63b1a007c00f06ba3d32007c0af00da3ce416e95a100d2392405f800f03f23d041ad8f4500de2134231847108d23d247a78f4706024aca007c0bf1e6211741ad8f4500de02bc0348e49109a49247a7835f1e9a118c2348f491e8e4acca41800f0d064d5479a435fa4923d3c1aec0bf1e6202f41ad8f45015e568403493951e8610747a480111d9a539a0a7c339001a21340a78fde80db01b417bc3131e9101b603682f71e760bfc7a780af2b4201a472486a71d823cdc96886310c663d1cc2293a280db01b41ad8f4480db0c4c7a4806d109a11d400980de86b701a49bb431186223cfa189c0691d9d0c46b0281dd1e6102be0578f3c81df4d0c79a40af862602bc009884d0bea17dc7a78f4505ea2e42057c0691c9202bc037932a815f0c447a7801300d221341ad94b71e72184c077932501be3cec05782f301024b247a092d900d239242128f43272a4924a5f8f4c86b701a472480ef265601a49258e4881df004c0348e49109a037420c8f4510c603ba188c01300d23924426806b01df10ac7a440699f923b5c1ad8f4f002601a40778f4902062134188847501be3cdc4ac86a705b2568476f8f350bea08743b7924d25b20aac3e08f3b10fa0be47a0435b802601a40778f4902062134188847501be568476f8f3505f60c0479d8f4107663b5c95a8f3686233d140778f4924463d4a077c959001a213407786031dbe3cd40e782dd00ca1aacad095c31d961dc43a4887d1e823cfc773827f1e9e55ec79b425d9e7a3bd47a0825d010e407a12ec25d06b60ce4ad0800d06560e643ec87dd0eb24ae4824835f1e6109760b78ff083f33cc40ed8ec2832f489c7a1415b8b8a17aa077c1611e6102fe006884d02c102be724932b1c9203bc7a4842527ae3d0a035c10925c5004602f80108043572479c40118026213400882f52669004679a8e491e7a003c22e884d01be004479c806b015e524c05f941d00421a7a05fc45d109a1612057ce4902de4c42035cf351c92004479c845d109a003c39a85851c922134a0e93810043182c995401190be57dc19c8608801f0bfc1808f392bee3d02006c02f06ba3d140088f33001a11742368467015e3d32006c0111e6607e479880bf021a0084013884d08763d340cb800f001a3d3c035848501be056c7a486c32682040c79a8f3d1c9205bc3f1415b801e10ec7a6856d032e0e7479c835d1e8a07e479880bf02b63cd40e7829682b7)))) (q (q (ReplayFast.packedGroup 6 0x298e597838d01ae2ab2520c5712d8128ee437920906f126c64d88ddd0ce2378a4d8c66b0cde37624d1cde11bce19a46f248c991923bda4c5d0d720d205bc782498588f24fda4acc01d243d255632a864f05f61a7a480c5011a8122e6c4c86bc914f582cbab8a410a06350a1f7c4cf07dd225e2d792988fd71fac7228f54910b041410b434582a60d1243ec059099e49640a44877a176413c0b78ed090df0bf4136486d8a361c6241bc433106e18d20adc65b02b521a62ac81c8840f081c43e486187c20f7c688485f839e0812427c12f026a2b0a426c7050aea1a4c39b482d9e2a113c78947f19eb641d21f7c0592c9e0fba3f5c08d1c8a411c15a90548fc74f8c1fe47db81925b4a3ecc059274d1f5e3808079257642440a398330aae534a17bc2f7056a0ab485a90f9076631523dec8970f7a04c409b8a048f7b29140978c028f671c1439d47b188e6110a3d7c46929911e0e0e2805103851e0602b8053038d1dce06180cd04291db699d92fd06f11d2632e93848d87045c0cf46a9a1e211447bb463b822e07840cf45358a6a1aa41c58c1a8a6b1aa426685510aaa15f429a8d251a5215746948a3b03fa2fe409782131fd514d63a486a90aa2130c2aa84f10dce1db43b985250d8610cc25387810aba36e42e083f70df21e0c29a81870f5e323c0a984ed10322074428863b051e0dfc19286ca8f5f1c0c1959463304a084c23090e70f2f4f8c20047838df20fdc411881b09da054c44e8c8e8f03129ca8988231042206c419928b1b7212240fe85988ee713c45318a5f14fa129ca898d8125151db63a486a9099615442aa871f0eda29bc24495df14c6297c53b83df029d1db627885252bbe1db46cf8db707be1dcc22a8459090e122c0468dc10d6a084c3408447304a43823b9c7011002213c69686290cce1c4c6e086b50d6e09d4084938f0c251db624481fd0d8610cc2ae95e5240d1d2635484cb0aa2155438f84f11b7a34e46d58a830afa364424481fd0aba129c2cc883510364a2c6ed95df1ba2084c1ef90e48d870e2c61446bf99da0e0c61a46a996322b7c2aa8b090912154457f843309e25c0c57c464d8abe2552319c55f2a0214c230bc55f23de4a02306c6590cba0c8a304d6071b8515b64c2856d0c5618946e3456d930a15b46e946038ae6064a2b6c5d7130a33e229fc6f52dce2dfca51888d02d25672299c1f30fa911aea2385e888c7197415082d488c30f44224444b8cb24e7c02d93d288771984125963e87ff19e439c439d89565e821ccc31931390da633b980286bf19f49da435d805e00740a1435b86b604c409a8aae86b72bac0978c0686270c4c571812f17f90c4e098813515490c46045847d29d10bde17b82ad05624424229910e85ef0bdc15a915f08a6458a17bd0ff08a64412175cb1b025e313a171d063201605ac77f42978abe35f212ecd750ac2366a12cc02f0885089e0f6978084435f2c1108fcd02f23a1a110c17302da39b20fcce57083e3c7a0cbc6610931055e21986bf0a65053e21997992a2503be32c926930a6193a05fc2e30c2d02f60f98584816719741508654815f198c12695ba80df0c04a76406d828e3aba034c33d10d21e04c33400788c603a4227852b03161e543c887ff0eca10dc0038094804307acb97401185ea1ac4191400f89ca1a7c23f8654801b1064811400589c640ca001c0031e7252dc0348e491e7a001499540038006003c06292cd05ed001600182df1e820b6c79d82e11e9e0b7479c8ef52435000e00780c50006001405986c2800b000c0348011001e042c0028f47001a3b4a002c0bf1e6201a42358469000900460108003017a02fc798800f01c203240348e49109a042408294c31e923cd47a78463002205bc7a68f39262e57247a04021800602f405f8f31001e03840348e490672008479c82eb00060ce40108f3900da121c00780c500d202cc085406d817e3cc400780691c923d2436181091e6a217c79e4021867200347a280bd017e3cc400780e100d239247608f3700223d2436181091e6a05bc0ab92b904ba52ec3a480211c523d3a010c00f00223d240848f3d0d863cd4353887d06ea3d02008c00d1e8a118c2328f4d1e9e182c9d0400d817e3cc4007806908c211bc2368f490d8600167a780111e99000e05f8f31001e01a4724800502de3cd40018fe51e89000e036802100063ce4002800d001e02fc79880691c9205bc79a81051e7a3cfc1a682af04e23cdc36180e100c20dbcb60921b0d56535a036c02100063ce4002800d001e02fc79880691c9205bc79a81051e7a3cfc1a682711e6e1b0c84180e100c2169498b82131e9e1aa43de8f3b06e2104cbbf92551e8900360348e49017e3cc4007816f1e6a1b0c0ea8f3306e621bc00780bf1e6207747a681d51e6637ec9d0853f0c090016002800c807b087c99e400d8042000c79c8ee5001e038403493291c91000e0348e4900063cdc10e800f01c2008400687550f4e096403687b3007a3cf499e8f3b0ede02fc7988ee506ea095c0ea8f3280db000c79b821d001a1d543d382590042003c07080691c9201840a78ee50ed100360018f3700d2392401d80bf1e62003c07080cb015e01d2001c0bf1e62003c06280691c920034001816f1e6a1b0c20f8f4300da4a74037808101063cecc548f4680df01a4724800f017e3cc40b78f350d86) (q (ReplayFast.packedGroup 6 0x11fc4a542599ef60a841958379074259a445f8f370166252c23f94d91ef60a8406282589e6f17142e58aa91556187444e965e952b2aac7bd861b1529056e7bd824d044a118c0ad80fb28312a565828aa894d35a2c1c18a68818b0c6c798809d044a03140618441147e5ca40ce945e84b3032c06380c904b22a5279ac4930d711d5e69c875713610a7e32e85d3053e1942799c5a30929226e44d8ef69e630a849a44f1f88fe5ff2093c19d0962049a473c08911cd34ae26f8b2e9a1b34341f08d2a9deb031cbb34c35ac7630d26dbd69b1b6d3ba690692152c793b9e0968d2487e3013c1f84de782a62a8a6f0c5712a95275e1ad89d7026e28224b1c9630005375e6f08de70c36375a772d72929193b8639c97cf0e7526c601c80eb02ea01d24d1c9b113453b7e07580e31ee53b5e150980a9da7137426f906a9d9f1b6436e86109d9b0d7498d4ecb8b82549a763c7070ae21cea761c4fb094e1574ac04ec18de6157c3964bb38b7a2eca75dcebb0a2a143c5ff4ebb9402141c4fd4ea788f21272752d2210c9d3a861268e9f863a21ec1f98c4905ad2bbe0b88e62949b0214167490b92162934577812f18153a760fd8aea9d0f18ac66c4e658d1a504a51fc245049600ca189c313147e04dc4ff4e57a29a083c2d94e49901a2332558c0af17b5292e5258ab1026204bc6044a4b9496276409b8a0a9c8b049c45742eb85d62a12714ce29218a1a9c87a4e298d561a948644b058b8a6212560c2e905ca44aa534c38b158113f627e8ce7160a07ec5344dfb94d6289c0ff89d69bcb555c2a24ddd870630ea274c4a70aca13a2642c6f10dd632126edcb630dfa32826ecc383011d374e25392eb2a25053e2ae8489029d36beb038dae9b875ccc93648e1839a238253ec10714f9370627a95fe8a6b156429a425f85d2097a6dec6f52dcd36ae040987c9b3f079c9ea4d9b81fa604a61cc02d18711f9e36d87e6802b175c00a47778eee1f523c9c1d70f2536462338e64923b1b3c48e4985821226126c0c4812699004608480109a87078c9694d4188fe603269cc1a3302934a632c98069a4b1544a22463b835e18ea67cc65b27a5313632c9868989701f4c244c4981fa50625b7c4f916dd0d9e197836698831194bd7409781ce025a61cc0192ea50e7e0eb839e8fcf12bcbbb42038dea080a3bbc7770fcd24360b68eba920324044864c2f8af65b7a611c3c10796136260ac475112d301672a828a97e703e482242278a82089a470c0e511c12f7e0a1814700b25222597c1d530bd2b3e16e8f7e9507015c0198143298a094c1f2981694c701541e183ec944b07aca5e409381ce4adc049467583be1c9c33a41f983f2395c20b840f08123c520fcc1f9144a108c20d8f1c944b474c2148f1083f307e48ea4a07aa6a468a490c5550a3616c248ec6d50dba1e5a2cac141027e22ba27ec4fd03fa080456744fdacae2892047c91d18962484624808f0cbe18ac61c408f92423124047891d165e312a047c08f185e3134b40891d1896023c61784fd189a281c0478c2f0b2a24748218c4a940f023c6178bdf0402281a27ec4fd18292486351891d2e4a312a48ec91d188224843118c48924323140478a63185e1984c0c8bf327d6308c60292532e892476462808f14c630bc48e892115063124330981917e65f749f58c23189a5d1c6024c8f8aa65fea4a8c56112a1303633093ea979315e49ed4b918dee157c4a84b7f8e0256ec1389586965f247449086252fba310258cc3a706f92bfe195836b15f350141bd4adfb0e65dea047d49d15be023c6248c4b0c4231040578c39011e189c6244adf811e3124462949d2a52198c3148c38955b143492f4a838c5230e4057949c94fb11e4037491b8a0a3032047c91b14fa023caa78c4a811f023c48d954d0c4a310253eca7d15be301253eca0709e2023c48d954d18822fcc53e8c4b182a128c5e186f907ee202c40b84ed02a622745e44a7d896a1c2c291491b9236312c31588c5004a30e248dca7d0dc6445446248b98a365562235c24708d5023e5418c4b17e62b7c60283dd011e15dc45c408f97e62b7c60283dd1506312c0478c230ae222e662692831829023e49088b909222474047831f17e62b7c60283dd15f22a0c6258a7d0ab6139c405921312363134b4195bc923722e44908491123a023c18f849314fa50ec35b408f924222e448e941d05b22fcc56f8c0507ba2be42d18493090e2a0c625855b0d46246c5978aad0e4615c4a1d8c23182a129c27386ef1022202c9388807103e205c1fb845b08aa14c42758c41011e0754bef951d07d2479a556cc4b0c560e3461c802515592be65419051189522e653e86b51506312c2ad866715fe22e42788af914fa24744908b1895ff199c5418c4b14fa24744908555180a305427b8aff163315dcb6d943a95ff312c2ad8af98ea6313245cc921123a29f445c85b895bf29f49f64a8394fa156c48e8921182a2a0c2d1851b180a2b7cbee86b5189a199c57c880b2ba6497461c83d52bcd2be637a949e95bf3054541851b180a128c278855b18824a2c40c880d17862fca541ca832a9e3132541d367182a29f439193a1150630e4a3d871915be124457c827b0d6d2be6388870326ce31041fb92fd140e2f7c281962323852b7e5a3848526092a0e9b39712840f03c41034a7d8cc252720fcc1f923e1) (ReplayFast.packedGroup 6 0x4c7c1c78e87092612840c988f8a82f04b42a2541384d21c2476786110c261b3c3f154118cfe55349e9c6110c2617349c944ef84d24f4c9fb972727fa13bc9ffc62b18554ff63158c10a7ef18ac61f53f3870e2a8a9e9c26907065c9c9e893d309de4f563158ccaa7a718ac67144efa50e21c440b92130dd6594c6de8561071e199c76784ef0c2535763158d5c89df0fd4c4b814d09dd4f463158cf6a787144c315965aa77f0e0c51353b58c564ed2589c38b16254ef6b258c069a130e0c60b4235846a3422274c5650dde484c40b95bd0be613a2884c54f221113de28284f714854ee69bb8aca89431c2425086db0dbe43dc1b583f5029a13b29dac62d1bbb377467953b3ac8630029d6c38314414ea613590f6a74f1a5434988f8a74704fc0195381ada22b2a9bbc38707162f6a9b4cc3726bf0e2c58553598cba4faa950c16925414d560a998008d1b054c2b2874c8d171a2c34688f8a1bb00ec2b5447b8d1655b423d9412a0df41bc786816f21b93b3676692ce80bf5abc02f534fa6ce55341838776a4731bfc84843ff8dfe19e41ff96c103e6198433c93cf07fe20a417c9238a0eb3034373855920e94d2633c86b4a687619439c53418e3e0b5a06fc0df0e6d1d0e06487429f430c5418d88f89f3b032417f8219050d0d5606580db041d0a0e1aa82829303072402a94a688a74d04229844f089a3e72229d19908a63e82416c82d130211342298e5ca6833e8c8d5845123354cf62bb873aa18f618c863533b8dfe037cb6053358c160a1a998d405306d0e7636d839c82030a140808288a65b4c7c94188f901fa503a995c07905960a1a994c1eb2e6d4c9e0648498969755342bb8b4aa64b03ec0544f3981ae3dea02fc05f1e71239e02f88e69e8f017c7a34e4580be3912554c05f15512a5602f8a9481bf017c06f4ee180be3b8251fc05f147d3b9602f8ee48b2b017c2ca4a7d80be29f2512c05f14492a0e02f8a82a647017c998431180be0c4298fc05f2aa922be02f88ae86bf017c1af52b380be4aca83cc05f20f14c7602f97f480d7017c035406f80be01ba73fc05f1cfd4c4602f972aa61f017ca2348fd80be23f297ec05f2fbd4be602f987aa5c7017cc4952d580be60e2968c05f2fa91d1602f8744a59b017ca1d52cb80be5f3a964c05f2c01423602f908c94bb017c52e4f9b80be3e6a95cc05f2cc52d2e02f8b4a9aa7017c6a9432d80be0cb295bc05f2e514ad602f9734a553017cac548bb80be22ea952c05f26494a8e02f94eaa53b017ca5e529780be536294ac05f286d0c7e02f831ea523017c9d4528380be50e291ec05f24794a0602f93bca4db017c99a523f80be48fa019c05f0065482e02f920aa4bf19e4150925ea3bb10cc8ee42278cf2252c15086dd0daa4f441bf82270e6d49963308776a3ff11348ff525f90521cda92ec5570d2e521400a5255a21e252a540c57130462a042a452538cf24d1c39b86d70daa151c1ba8d28a497510c87c52498cf215c487c915f268e1b5c6948375304548e602f89b5283a58c291ac661136d20a69e888291a51489602f86590cf21ad487093cf2c26193c9de86d507fd485618e90e0a3df017c3839567277a1cda8f4c43307c61294aa784f109ce20444058855103e34b4bb6852e96e300b45b846898b961a2432b51e78dce52128e8c2a12d1a02ca8b7d7ff056d458e36f82b6a2bf153c2b886db0daa151432390f8a29b443c37051458dfe154428d9108a21f017c9af510980be15c4a8d80df21f14416271882aa1ff1a24c0150f98ae21cda414c5d1105143d604f8f30a1c31964c0450d78ae216ca235c05f08d5432602f909328b20a7455450b58d12552a842c1e1035e083a841c109264539669d98160905b20b472c5075a90a035a838c65d0ca137ae0b781691bd541ae27c925aa0d31544a3750559d5a40dc0b990c6a0a339447c081730fd54126848851b0dae26227f5cfeb041d411e2948442a08b198c9f55043840216627f8d1450bee471a732ce6520e13fae33195288d671acc1db474f89ee1d3a7f2c1d304093f7e2a785b49fb315542d84fc99cca41ba152c2a506fd3e5602c92909ed71974a2d945e9ed32a44b708b2a9eb712a49074a97952e0e2c5984f558862481a7a9c68922d93d3e7e5937929f13d36b7a84ee9e971b542f44f499e92069c0d28fe69e93000c0d18f7683131fcc0c44f47810e56ca7a2cc0107ba2fba61ad6ad186a307207acf451f4603d47ca4f4581ce03a48b94f438122000a33dc40b0cf53d067dc91e908a2474a79dc0f51e753cfe0e781db21b53cf603e80831ed514f629e847d28c93cee07990c29b4310cc6d04c858dde321279cd20b09b1399673284e309be470a732d1c509c24742722c6e1155312c45544d9b8aae070a554c4af00652a5636d8e448fe33d6c3f88f5f08a642124aac7390b0d230e040808322dd22fe2dc81e70b6119f6732895484b317043348b7a81bf1cec2d98a7d0b6103167bd865d018a037c2e58a952b9619e44db40df818a3dec150894b1a521a2479c40c59ef6031406380df063a3cc4b4f822481bf572c314815b155103167bd8d9b129619f412c8f3701660a8446188bf075e037c1bc837d066603140cf467d8d1a19f479cca952b95366e12c8f7b0542197436e85cb06f2244c54a83af2b960c0418b86531e62366c35c4f378166))) (q (ReplayFast.packedGroup 6 0x52442508121044202bc17287c3049a198c2f683e72f1a5e0c38580130a4a4ae45d542e5849a198c6068e9e84430b940ae8221065e0eb2110c121094208841238013049e482c372897084430cbc250812102ba52f41728220865f1284090815d0e16004c32f96a1274a5e34b0c852504cb4ae47bd41f18dca1784a51412182ba1c1c25086e5002607c42e2865b1d3233e4b0c8265065e1b8409083a506c9099637294c883e305741d281f102ba1c1c7d984a1274a099439c934305f60cac80f940506c90d4e36d85711bca43e2172c3a502b90996250815d03e24e947d983a504431c1c39d873926860bd41328f9d003213bc9808aea83e33ecc2508221075607c2110c15d074a004c250815d0e0e07c41278fb3049a0e74a16865f176e1a14bb8822104e20b9413d83f30e7609fc201975d0afe4c3438580d50a42057438384a10dca0dac1a593e12eb10b9637294c506a6540a110c15d0e0e1cec385852101aa230c250865f176e1a14127824d0e461b9419c8013175e100c4e981a122d2465480691ad234a0b941cf8467215250140f6836120ca4b34139810f03b6038411087c493a71c2c06a8521042602ac4e9900d21aa278c13e8fa4975f5314a8181152cb907c60ae83a503e12916050974a93d7032c19141f183e23ecc0ae83ad8e0e4d0c39c82fb2bd90dae38580d50a42084c73b89d283e3057425080130cbe2edc34281f1075a4b3499183f302062eba0f8c15d0942197cbe881f10e0e1cec36e961910f61c2c06a85211f665d2cbf29259009e0154980836b13d609d416b8a4493d70574250865f2fa207c436e8bb7073a1c1c009836b04ea0fcc1678f812eba4b4473b862513d507c6383873b176e004c730965d03e24b329d2d33d0e0e004c987c39d136a1a1e34388f8a3df55bc9d28736875709341d587c29f670574250970b0d2a02bc7d9942d2bd93ece0ae84a10e0e09a46a78b3e9acf014c02b81c89a9f170cac383c126312ede00986b523de1ada5d7c28d069a0a1a575c5e90dba2baa5d5c383071618b45684aeb8e0e0dac13293428d0f4c8c24983f287571894549439d87561a1cab3436787ca50da0aec39d02ba52d425086e506ce1f0a4b8d6772f451f0e3168bb68a230e24b37439d8c5a0e72282c389152d0e7631294b5073a13a61c18cfa873b057425086e506cf170c1ce96772f410576a5a84e90f8625c41b38c0718162fec310850502ba300a1b3c62d0f8614444b894b509d231445db815d89423a641278cf90cb6171437280130e1209a4b8583672b0e199c1e09217297e0cb41c7815d312d25c631684e9296a301c38584a1296a13a43e18511176e1c242e182692e1602bcac397c52f4249142918483003a0f045fa80a709323eca1b3ccf90cb61714372870904d2561c1b383c1297d1f0e31694b5141213a631684a109d21714c4294b50f860e243128baa8f87128467c85c50e1209a4ac383c12f4113a6a5a84a1261e1f0c274851107120e0c5d78cfa89d352d43e1930f1ac235bc6b396091a9248442828871242e13a41c78d4f19820e1c4b88aeaa61f1f0ca5a862514f5456e55485448f8752d425086e50e12170c134970b2b0e120c19587c2976f18946214baf8dda1c34438921310e62144406813522b64c3c1ea823b0bda17a433186dd176e52b45d754d3965a0e3406b8aaa95270e241c580d71525533ea678b3101ae2abe1c68aaea99f0e2406b8a96a9930cac83c54c3849e091c01954bf802656ecb0c824f00654c3e3868873101a1f24b1083369cb35314ada85e886a71b7436a94bf261d05761a9815d1cb152fe08a836aa607032498147c38e125eb43e18e59312d52f62e1870900262cfc1f383e504d550de2e183e7286d3a9ebe28ea6a977153c2b985b4a96b1c2c25080250cbe3a84a5a54b78832104473a54b5894252c638594ab804a3deaa53c2a705de563a533cb0303f607fc53354a3898a1b82949d2cf02594a36bae928c94ab5a7c1694a45854e0bbc06496ea93a718944e98a45140a4a4c52a50d59e0240340ba90d4a93f15746dc426ba63209aca1b54938196036c10a5489a4d6540a99ec707075a4cf25f7c38317dd13de27b95e31a8927a64e88a33012227a2a38c3832bf151be23b86b4a8cb0e0cab944a18c4a18ac25096e3186d516e1c18c46a8b32aa42a654518706304aa23c6251b9536666db8d98a88b482c3705443818e5432a1ec05503913da63158f68a8771b9c25486e0a873012c26c54378dce482c988541da8e2221aa09c29d05a14f561d083a311f14f46671987919b1409638d86bc8b3f1c7c2cf86b49fbf0f045d04e878b0a07b42a54cafa0c605bc77f4b5d91f261d4a1e4affb0e213523a9c62b19751bae38f86b689df016cb8c44a189424ff428093b516ba12849fe902510e24fdc3a984ef04d21c243758ecf0c22184ca098caf0db6491424886b50e3e19842a296fc8dd71c243339217071e2bfa250c38327aa14049da838327aa2d749e884ef04d21c2494388710ea6507425086671d9e504c657849106aa3f7c74344a1a50e21c440b921327aa1bac38492172d660e3c74384a10a9e15142a39245280a5fca3a9c2690ab61d4c33386130902504aa0ed28710e24f54384941d1d9e18443098caf0db64914a6e8e86a83b4a1c438881724261bac9da80130cce1a0434192172d66) (q (ReplayFast.packedGroup 6 0x1b5c1e94edda27605cc8274ed59daa17d42fb91a89dab44d42f9913e83ef07dc76a85f31db951664c585f510ed51168258686a86f44d42099138801f003c32846538ca2194c045910e9e2f47842158f1683ef17d40fb420981d608229e8c4770b6529b61389318907b20f4215841d1df1281e50393d12b0a3bfa52dca6d0a2a13ec52d4a6d94da140c6bf5413a742539cb605379a6f23f2c39d53ff8c4629c2540c54f15014ff637a948f110e203483553f7891234ea9e8d5a9080e3be29e1d57d24cd20f677f84252335146641e81848a0314642808a52a77f0e9476353b58e0e43e2908c4a924220f0c2a55311a96622bc98853a5901a2f0a9c0c2ff0e71435e2a790d6a6ef154c0cc981aa6d3022404282d4958f2f5c1c58ac6935f19840448085135e0b4a8dbc663236d4d7e2ab98cca61b197c522974aa5db0dac37052d5802e00ac1f5529788661162947c551171d4996018831d147e1984a095217815e303a1cfc39f1995484625497551179475e1c2838313b9270e1c383831385470e1c39696a32b0e0c5ff4b5183fa2d428c3c153182d45560fd8f0c9703054c5c0484fabe6213c50c4b37a2aa2cdc5dc4b65891e2d92524cca3086632da4ebc9d706b629224bfc163295e4de44bf51698fb64a428aac3832e2d44261c18bbca1930bc413650a9870627f2832c09f11f140361c289dc92374034c17891aa03f0594a57935d3069403648d816526ba078c86a4fb393ee0e244ef4fa587063e761c38a9a9f031704b6e4f6987064fca79ecbc7070631825a6cb4d07122f52786cad104022c1a580c38b011d29965808a652b22338a5dbd51b176d376ea9790c88ddf1bbc6ed436b8db20daa774c55328d53a8617992309b3f041c6cf4c39805e30e274fc07f1e793a160de84cd028d0bde1c782f68e8f01943a34e61871e5ba21a1c6fd06853796b9992d48ad307642b4425b843a096a6ccc0f125d9362e0788e84800f07640034d8381f26202023c083008d2cde1c48b369af7612c0b24b01959627441008b00954f0e1ca8b8aa69ac319849f64d5d87a61b5c30a4d599226475a1b5c6df06d6608a6a3d283038534be1f083df1459343638288af288934260a9915524f1325e1d483a7252d291e6a38153148d32261d48f8f0f65098ea3896cb2bf108e61318238990b19ac6de4baf8e0a2eba640cdd50c3a377a63cc19929192ede2b889b9909a552c34a931e935b26e4a1489ac9313058c9ae84ad131108e614e8238975f1a543084bab8e0a44225cec55d1ba52bae0fe859a8e9f0f8c3a74abd87162af2284cc310a12301a557c66b1b952aaeb14838b2d1d29de8e184191e19284e53b8a130726288254bd3bf14112a4e6848cd0952330441c18cca94ab59546cc47578a561d5a522c0a1087527ce9bb938092b3066ca2c42bb863e0aec48948c3825a15223e1c36f1809097612e855f1af5049e19981268ceb09d435d4511915e1852238c4710ce913a61c489c086cb5d74968432f86ca0cbc315862509d21f0c61b8b9d0c56189461b89710c4a4a3a274c6250c5a0cbc27483651186303428848c391860cbc52248c386ca1b9c4ac865f2922230a4acc62b15210d4e2a783528de32954168436592b20cbc315862d0c4a0d946e38c431ac2198c12698850a1a17b42dd83d50242326419386f11ac2549c2518d8a86cb18943158959065e0d945498557171e27cc61b4a93948a1984312862b1d4230da522c6611d421894315935e86cb256433086250c560cbc1b28a93186e0c741268a4505ad2a4e33089f3063a0934c4796ea93e71894315832f2dc5274eb7996ea86cb0cbc1b2895912e3198475049598c4a18ac1978959186e630c3e1865f2fda2aac312838d16592566312862d065e27cc288c6250c560cbc46185110aae2e3cb8e45118c4a0cbc28848d387ba34321a9c6d506a5230e19786251526534a1b2c6250c564da2197c32f015e0d92197c32f10e318b4423436b8ae20dcc39d4365a76a0cbe1b286e7065e0dac2aa95d68f8b1054784436b865e02bc315832f065a0d9409093c3190a1c3443892130f8a08ec4698959025225c433396472b7a0dac90b95bd27a20e4c4614971848a004c125920b063a1c2c37597b492b31c3443987c90706591462f48d382422f145ed93f727fe59b49fe47c5865e0c7433082d70f8a1af2461d65519111f1607e96ea861b234c1864687ad9e3bfc20c91a28a43004c34345058cbe4fb2197c013065e4bf4a5844f79cee297c796436b8ab63b9a1b2c365015e0dac316978f06d65cf2250c14700050eb62738c2487572a5c2828aae86d70d9405783650e16004c97e94aa86cb0484315862d06d60d946c18d5919264834439880d178634ba1b2c36500260cb45a580d71ed10d961b2862b0c5a35646c18a73230e30ea1b2c36b06c90e76330891305a20b4c36986972d3d0dae31584f686cb18ac197866102420dac63c8d5d06ca1d4a1b5c62b02420dac6c38c97241a21cc4068bc31a650dae315832f0cc20dac1ce8365241a21cc406839f978632aa1cec66106ca332a1b5c1211902284c9088873101a2f0c63843659dd2199c4db436192b20862197c62b2d910cb6009926484435ec462f415d915e1842090c01309421b940ae8707024208842e2865b19f25e341f3832d0dc2586490542218242128437282210cc6) (ReplayFast.packedGroup 6 0x584e7278f6d08260a4a7d7c4030802032c7d7560b8ca210025ccd3a129ce1cda5b3c61f16052d965b2848909162e625b2cb6516cd582623c96c0ac0f11e434f538b8dca4e2ab02c5550b694ce62429338ac0344d4236913cabff275c485866f0f7950e610c80d32871540624085b4a8ef5404b604f6d9e92425c7a48f6d1fb5135e1ae84d6a4ff157c93f88cca61f51dc93e88cc96f715745bd4f4387ee4c5251cc707267a4c3a4ecc9f11472051c52580a91e862762afbc7092bee579aafcc49523e157de1348d4eabeb023caf9c3d519f149be93788cca2c30ac48b055ed8ac2568aaf2c91d20961792ad1c593292e5852a92c1fb15e543d61298ba72a4937463378dd09ff719641af86b48c6712943194c23827e07224b1c00312c60ad47fd465186ba308a1d0c32b063a1984798895728be0a8404f83a32ba61942007c32b12ae568ca2f83a12ba6003c18d90f4abc74e5c99855d38ba206548878a3f0142118aae6d55f0891572e2ac81411f2a61aaae4c3e117cd570e25393dcab7b13d45c5541da83a36f2adcc32b12ad56ce28386f307ee15849384cfdb14233f2ad4cd070706313a9fbcd3f07c635c2900d20127ee36faad1c32b074a255a014c0290065568602b8252ab3f1a2c308559d83da47b2acbc32b26215646b01808eab1f194c32a847f00dd562e1f083df1945561606c80db0d4129360448a4ca75703949d55551832a0dfa7ebc3111fad11ae0cc84a908d65542ac0c25507ea184aabec37b06665c12abdd08d06fd3e767ce8bb8aa470a846ac54659e8e0dea062c3870189511e9c38ba6a77310c4a9f532ba656551ca32954726564ee2713c5651c4d12fe1f184bea5db1b9c254835325d94cae1978f7b0c3a2aac1b486272c194996294922c94871964a914a3394660f745214aff89aa2bfcc2884d2a3cf15548f352118c56511a014c02924c911ae2a892108473173c11c4305803611aa17bc30505ed342637e8d0896bb021c5ae4ecd88fa3b326a3c5571a8d34363738d0c873b031c1ce4959859a4caa238c2ed08e10336066895884730cc411c446b805211aa4a8c6f512a10c4e0d083129a2b0f7c68a4b439686023aabac54f2b7155b62df8b7aa9231b9ca48400f8cba0a844a589130d16003a6a9c3711aa5524632e9490aad7040cb75515b810e022c2a44f9b9f36456a986cc0d2619501e39b94072a894f460b5903ea4634f442dc42f185120bc491848b7916e115c2a355678cb64faa1d6c3ad180d2ffe5ff8bed07ba568aab1c679301555862458bf8aab3013c1f54adb89122b6aaaac65b2a971b94b4355479d320cbaa9ac09f2c691806300830caa5f042c2d18fd4a62b0f74938525f96e208ca81bc2a1206e497a66fccb11a0610cc66f468f8d221a3c47c4af18dfa4c52571c4332a810c5e33080c9062e0be43784ae195e22b842538ae2952b1b7454a4af1894a128c5785315a62a499aa95c109092d547667c832eaa2f0c2c7354f3586423cd29a6d34d050d543640c84ecaa035fa434d4d639a960fdc6b146a98d52438a7ebc47f0e6d2b5e2478ad69ecf3d9c7eb8002a9fb565cacf538184da21bc9c052bd8f621ad226dc3e309b540de36a8d289fbb0a4c20c8e4e9d5b079439d4e6b9cd63f74756816b206d3a2e0b48e8a9fdf258c7f74715a57a1c52a7bc0c32dd519461af8650a9db0f741f08ad8a9d709bc35b4a8f840207ec547409181222d4aa74c52729bb10047ea54d981b20a9c48954d7a95e5234a69c1ef06f540ee33395469d6350b46ac4e899d6205ec0b88e889d633ac40b9903aa99306a42b554c7937a20b40b587f0a97f037413653e98aca2dba2cbc10927d2165c19154bd8a4607e2a5ac7eb02d63942a59c5231e2d52c6a73979b0d6952b66928a5ea8d70f8c56e545da6de09f4a2e4d579aae3c1c20c91b89aaf10942058f0891a734846ab862511a5517624986bca69b013c91196db0431192645f820f0b71174e2e9910f0c92022432952ad884a10ac8dd51e18c5229ee30f8a7aa2830794c184f0f81ba59626d7d1c708323c3a6b2d4e52699357e6b296091abd36a62fa85f3228135be2e6946b0c1d0f4e36b86d507a535ae06480cb0d3d1926272910f0c9218fc0678da89abb17346ae4d659ade35946b5425d84ba36ba454d2ad1151355e312862b1aad19eeb5a867aa3ab14747ea467b8cf6478420891d4a1930fa41864d319ada19ac6b84d219a4234c46ad4dd7851a43241444d3187ba0f846984d2187be0f846894c819902375a2a6c5470a9a1c7cb554a75a8ba29d2636cd2118da0e4c652545d8c5a18ac53949eb81ba27aa977c0d9018e0c8a8beca671445320664086210c4e372a6d2d2ef1b4936a62e88653045a1a7a6c6c5d10cad2abe3348aae84bb09746d4855d1b1936be12e8db88c13581c3048daf0aba365a897c55d1a41226e44d905aa18f2e943148bb4a0b345f482c912f218e229280cc5b9309e16ca7f1c96b27123c5e78b842d0842109c78a4fd5aeb25174afa4ae78526393c2068f6700063f8c0d28fd4937b26f457390189fc73f842068fe28bd7134c38f85ea8ecf421ca638e928487010415a87bf0ece090aa38c3e12ea13c5e78b841d084a3ca2518d47114d6122c51854a3a48a539c9345437a86e3b42542c16b20bd29d6542862914e951c6244848f146d296eb938a5aa8d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac3b285b10e3e1af4447c27b0e311d9e13e86bc8ecb16c42ab965e8ea339947e445eb8b62153c2ab871f1fb21d4474c887b0bce3f4c4b892590bd51d462d885570b6e1d4417a89870eca1c441aa820f0db23d1cb1c47658b62155c7ec83e91a42051c525901d084e406a3a8c5b10e3e1af22f5c6dd2c5113ce2b0893b1b790b963b2838928290b461de84510f5e0acc04a4261899e56d2118c2310816104483b4231a0fa1074839414d9f5e412c200979b005e058c3b3402989f213cc500402380460b440148fc52db2313c012965e8053008c13a827106da00a40a692cf04e209d4011836d0052053413c823104da037406c80c91d32126417290910a364124490855524c21b5c2dc85eb0b0e421445b4231a412098411842e589ca023c136886f0192036406e8217080628e4714862316e1053612a814d2fa20fcc2e49261279209b20a6c14d0c3e30fc5ed8a03178a30441c9850307ee054c1a1888929e2199c33886b70cb2023a0a6cbc7188e2f745028c130dee0e4c2818153067e1f4c3a8881d111e080c39692e51842156c61684a90aa222e42a2402986da008c13a827904e209541728c45147600a45e38c4717ba28141c9814d0cce58f444487d1067e054c609414da46a098a014cc451476187c01492352d9100a661f8bc517b60e4c50192090026095433382ff2c7a09b4444801b005a00c4a1087d102924db419f8d57029a0abc01480a71fde2caa118c2311ab131163148623186d28ee8f58c3a85cb0db413882e50bd21b742e48a3a85cb0db4a10826d05fe09d474d836d05ca1b74a108a3a947331445e58be1188619c41c98dae85cb6214423862304c5008e01186e505ca0db4aa786ff270208cc00d802d04620c1426293e085cb09c4011801305a209d45f18fc5189e5f441f986d50b92121c9c0834d2cf628e4505855b1866145482188351036311417291fa988b282c6198515188a3024ad68c18a5a3035c109402380464b3e8f58c370c4630ea8f5c6290c3e310a011c2d100462274b6c4b7197ba28141008c2c8047004c168827504f2008c43791eb2db208c4018802d00360bf487086e30dfe424496782331da60fb44da8b712d820c345408a7d03d62d728f5c02310de08c413c91eb0dc61bfc769931d25a227ca98ed54f25f341d428f52d184264e1c30f8e7d11d628128f5c2d12db12dee2538b7a804748248f5920900464e02967d54f0dfe42449d092bd8b464322168c27504e20cbcaa3809b02421964904862505a2098a7f7d4b512c7258c7f7529980366182934c70b02420dba905d20b0832104475c520ba1d210ac75a51ef8f164f128eac5290af9455629585689a6b34d469d96151a7d43d60a0920a953314e42be498f9532263a837d269011d3fee0f9929c9f67129c2b293dc94db170c3808a6c9e1b0934aa34e4da4d2171432f8b4719f2051435b847324424c8ca3e819b1179359e2e58c4d248a5842581c6d716061c42674d12508323b22581c6d72122539458184ab0dbe1b6c37384c526321f8c30782ff0dae4244a7286df0dce1f8c1098559038e07849688ba7b0620c32581c6d721221dceb98877286930d241b74aefa452569a2a6c08b0cbe2bbcb15854d0892110c06580db1ff5224e08788928a9b197c2a6853b28d9153632f854d0bce2c0c2a6c65f2c561b6c2e292cf0a992c0e32f962b2b5e016c95a49db939e27344ed941d13952bbe32f8a670b8a33e42399569251e1ff2115c6e10456048c98e4a67acfe6114aec4a558392071408b9832927b1c7cb0748eb9606299c0fe8ce4907b4d6cb5347b19e1a07f48aa8ce88c9724f4acb44f78b2a61aa225caef14aa361a151c44b2449013611482a30aae2e3c6d2801d00b6013402b80531ace3ba4106820b09ee22aca1694a701ba0bec2d788eb29b913de0448659290a112c1af94348547035c32c82a309ee00945c785c5244a1564a3e44f781ae0a8c1148da5174e56849a9801d009a3ba427b855908963134a7444f78452035c9a995a11dd23694026801d05462e9c95880891ace1e040f084f70c9619dcab7830c8c9708a46d2804d0d7609ec5d3883c89ef2e9c32c87b125324b4432784750db643d48ea444b8cb2192c95e42a39c9a197c37197ed19f20a8c13e922307e50a8e726865f0dc65fb415193eb28c21714a31947d19f2112c07783eb078249640a28155222a606404495b52e9a147c13d83f3114e058cbae92d109ed39366d2801d00b6013402b80531c9a3ecc248940f04164b4c1fe8fd49f6739346d2805300ae007406b8ee90f62313473b4e7da5f2102c2128eb49cef5b2430f82629ccf475c7d94e4d8dc608a4a53865926b609ec88a90752e99369611482529a67517c36e80b28a7f13cc2b084a30a7d0b36c3982cd245131c66998c71072632aa577ca551b49287e0f281e729f11a7ea728d6b2bb61a7a486ce771c9a287c48681771cf9287e7268aef1ccd28465378a110726287a63ccc790b0d3b4e9f191ee9d133a248374e659da63992956d82714a13c1e9568f0b083a3c1aa80ceb30856438a8f9c7e323e6540297cd0df08323aca784c42b08223c224f6c6b125f12796aaf967e93c327944f0843313d958c6a729298a34346841bd562daabe110ab14d4d9033e24929e4c0c92791588e17992769b3f367c2d680deac433f9c75c816b2081) (q (ReplayFast.packedGroup 6 0x73601b89b11fed069e89a81f5006e3fdc84d8111034607340d385690f321e340c5841b2a7115a60fa9135034e3b4407580371fee426c0e681a308e6001c74d88790409069e84d8473006e3a6cc088497227a16a40d38f830092070c05244dd806e3fdc3c7936083bf001c17a8301225a077c89844c98786013c45a441b8a5248821f8d0af2269077e078932e823b11cc2c4808b1d36132485d85af03c23d1c16c83f103be0774898904f023a4f540af43f1a27601f4239808b006e3a6c20d80e301ce3b44896806b254a102489983c324426114a3a980b07e1106e26e846d00ce106c41544c980fa11b403380371fee001c74d81d301ca06a49c1820505b21e6c959877f03d2413c271975a834f00dc7fb8589000e069c264913b0b5e42ecc2d88e0899300dc7fb811108da13742b4841b8a5248842049132882f138c7e442d19d36022491e913d006e3fdc0038a7d08f242ec51280f103a6426c0d1852b040a611c69c42c7858e0f04aac888522710b1e16391332272107c76885232a5a3eba163d1332272106c89d4037806e0b1a077c04b028500de168913901de44d401b913b2446105c76842d181de44d401b8e4a81df016474d80ef04323b42077c0ef03774f5c89c40ef806e10a489d4037949e00dc89984cf099100de6ab8e9b01de22047688d2b1f0600dc0718589000e1ed489c85af0b52168c85d913d03a647bc89b8469077a1144168909b246608240dd922f0ff506ee89b81bb1c4610dc29486c303d644c41d9912d279a4bba919c0070f3648be3ac93ca85a3069416851efa48a293a6abcd5722723a6c44088849aaf3a6c0778a4f1c4611d40cb93f89a573a6c0dd93ee949f44d474d888108323b420ddc1bb058f293c89941bb9a563e0c0dd90bb036a426c0e68051034203bc6ab93d7058e36ae9118ed0858f44d42c480071c4603ac102879b0f3a1d6416390fb310e105c896913b059b4cdc9fc42c7ae02388c16382c1059a44b489596011b55410e08c94369c97103c89d4d579d36355c0698ed09aaf10ac89c4d2b81de293c8998d571a56410c6ab8ed1149e44cc9eb8e4aa153105c89a5043aa8a4e54a1b4d2b9aae293c89981a101de06bc84d8d2b2fe2413a695c00703aa410c2d385af227a44ec695877d0f1a6174294852b244244da821d1ef22723b44071875f299644dc7ecd245286d350e89f82e12259293e74d8881145f10947684877881244d2077ce9b11023b44077913310ee107c89c487781de52e474d938f2a7113462118ed081df3a6c0698ed11c9603bc264c059271103be43b913b01de44e474d841b085244cc76884c909a250e250dd0a9143521de267913301de44e43dace9b1102107c76840ef9d3603bc9c794b92a71084689a8409227506f65178a4e81df3a6c9c784cf00b25d749e48495092e4acc23c80ef0e32184c76a832f19f9001e43b90bb1fb23b44917887721763a6c00391390b5e06f4bae8210837b068443b90bb000e44e42d78fd91c46350c0d781bd213621f489995c10f6a3e0c7ec8ed1006e038c00391391d3648cc24e913d08e6410a6a1c8772176001c89c8fd91da23fdc0b58d43209d3f66003913910ee42ec9118fd9297241f62d7935720fa5624293507d8b5e147c38986d730d53f6689d8007227221dc85d8e9b297208647fb801902da3f627e9c219003205823dac87721761ed40dd8ff7000e44e403c8ed102f244ec60a8e4a9dbb01e476847b5800e44e443b90bb1d3601e476887b5042216bc89d8edd02f23f4c7fb47b580f23b4443b90bb03c6413c0b587b4800f001c03c88848f6b1ed47fb4fd380a206ec928488588563b42003c41d2266001c06d938d1fa5046674d80d2800f4904827887721764c7420e913320fa49048278f8310ee42ec74d8e2301a63b440b58ff700b204641078885210a06842d2909b227a044c003913707864ad208cc2f3041e22148428261222a00b408c860d25ca0dfa98ed13b1dba05b476892bb1fed4b9615f971ea48349049728487286d490643b90bb03c65014bf88e9b24814b9643b90bb2fe23fdc7c194052136069c0f18161021a10748999395248a44f40039136a59f0454130522fa2763b740bc97f11fed41f674d8d169fb3502c82748779d3621dc7688fd9209e05a483e4fd9a80a3f6283ec8811fed3f6643b8ed11d363f6483e517d9d3641f6c169301227a3fdc74d80d32266011484d81a300f23e0c07282d1226e41ce89992451fc7102c89a4fd990ee3b446abce9b110121de7ec807103ea21dc7f194d300e207d46ab504385a244da7f1c07103ea501443b4fd980e207d40ba8ff710ee0cac9ae4e9b9d3644e40658fd9083a4e3489947ad83521eb4bf74fd99d3644e47e9c41122693f26a02904e9d37040c7688e6527ae37ea732ced11c97106489a4dfb884a44ca6abc87702ea355a6d7c3752255355e9cb8ff6988b06647b54c13943e085a595c6110c2a120ca774a3b8e065b524aac7010a451ec63d88dfa91d723ac8be48e7a53a239c4aa4a39886202ccae98d32930f48bc378418d831a5f2249dc6f50cd65be245cd221317a12549c383e92d5e5574a4348b781d64e0a3b3d3b70d151d9637d86f31941110e23f9557088656bc018801d1c9517ae2d8871f0aae17ac99587671fb21d9402d8fe28ecb16c438f85570bd64cac3b38f168bd7) (ReplayFast.packedGroup 6 0x44b2072c04502bd02ee02281d91f0602c4899805505ce077a058c04503b23e0c89c841f1db9011614f91330326074c08e9137006e3fdc0038045017602c47c184510b1606243b1855d0efe0434bf79135209e11d40f493ae8177047489b829f226600dc7fb819308d202ec7c180b18162043489a40b19d36388c05840bb877a11442c582b3086d02c690f801d08ea011c9c791150149011e0cb9308808b011408e9137053e44cc1de8193006e3fdc84d852b1a721e543ff83dd0f5d011601b8ff7053e44cc0228193023a44dc0038047213604440d1852b016204ea023c0bb053e44cc0c981d3023a44dc01b8ff7000e388c072858903123e0c02380eb01e23b4489680490599011e00380371fee047489b819303a60a7c89980e50b1206247c18139209e01e4023418988a21c92023c0bb0b521624023829f023a44dc0c9846903a6156c04180071da2018445b81a12c4a1514a9c84af243d04e60728589008e00dc7fb829f2266011408e9137032611a40e98083000e3a6c08792a105364abc0d08f8309c644d4b4c921e81cb039424a410d853e102c89940e5853e44cc0868a2f01ca24c47c140e5808e0a7c899811d226e064c23481d3010600dc7fb80e5035211440c581d6821b04e483a810c8273011c01b8ff7053e44cc022811d226e064c23481d30106001c76880eb2615043614f9133023a44dc003810d08f204e47c18451145904e691a9790821b3a6c24b40bba2760a7c10840b18fe634e2023c0b11da2011c74d80bb06c244d205dc193006e105c271818881630a7c6fd4047853e44cc5178139209e00dc7fb8047021a0444abb909a808f04e482781cd225a09f487d80bb01620a7c899819303a6047489b80371fee001c74d828522562b04173821f226244fc0239363130a1e7404380850b123d8c10242858272413c0e6912d05b20a7c8998089050a44fc176913103de218c7f14285823a44dc0c98469006e3fdc035898503d2162484d81a322a9073674d82df05b60b84898912b227e02249b141398176047489b829f22660ef401b8ff7008a064c0e98083000e043cbf79391039a3b4409c8f8305a244b416d82c722560a14160804d25890b46024827d21f6087c0ef42c7823a44dc74d82df05b60b84898912b227e0b4423c98ac839b491c3ad81cc853f0b1c82780371fee064c17297ef0efe1e6c14f800706ae02c442f85891d3604e47c19701092a125c18e84791a850d5e0c982c7209e0b9401b8ff7021e047489b846903a6020c00392af01d636aa172c4e30ad10b1e08e9137032611a40e98083006e3fdc00392231da200e407582c7213607a498580871d360b6447c8479227e0bb41738daf22610b1e76880371fee047489b875703250a7e01b8ff7034206a46248f82853711444b441d7b1661daa0c9c1d703260a5689d8211884244ca0ebd13d032644ec9ca84152269064e89e819303ae057e0ec815f286d075e0eb913c83bf53cc89541d9806e3fdc0d481a683af3a6cc0741939d3600dc0c9939509020ff41e581d72a420b1a0ebd3a12a5a14920d6ce870af9064e24095d08317001c44a4189a2fa413a0afcf831d36012410c411da0e600dc7fb81891f06491408e81a7035242ec9b29436823b057c922811c8313015474d80a52a0e0f0c1f5904514c5057e01b81ad1f06062c02481d702be103c899415f83be06840c9909b02be44f40ec80371fee044489d800703124df20ebd13b226a062c01b8409226613241729138831710c41f8415f835a3e0c89d82112266057cbc884d082bf084489981ad1f0644ec0af804909a1057e10891330a7a11f401b8ff70326426c08881ad1f0644ec0038e9b1c4602940d0937d0eea1e2c14d90bb037e0a542238c39303614a40c581d503ae413c898835702bd0a6e01b8ff72276064c84d8111000e4df43bc84dc852b388ca254211835a3e0c74d8e232a0e14dca2584568327064c89c82e52275077e0d68f83086224c41f84193835a3e0c74d8e2308e6174429d819303420294709801d289611120c9c5d10a86388c74d81ad1f06084489d81df032624c46248ed1084644ca0efc5d10a7600dca3a8e9b035a3e0c239913b1fee4acc0ef80a51c263124b4f801d22664cac22284b70e922bb20efc5d11c463a6c0d68f83042244f4239913b011610c40d8948b2176074c2a0844507e218c416c80492f2200cc154829b04360a7c895829524c6077a2a0c3c3079215022e8c473227655a4916854190ee44ca108c08b0a8207b44178b95003a1744053865d129648a434792e0835b44ec0d68ed1248a42a20d6d245006e084489984c90359078e74d81e31fa506b601b8ff7035a069a1f8d13b226e3b441f8842922710fc689d878d226610241f8478d88e600dc1e19221308a51d43c695950ffa17141f4478d9d3662f2361c6b1309515a69eb913488370ad417086a70125103e1e188b324590b9620792452269069e89c80e9006e3fdc01f800702323b440d391372982532a0d3cfd90233046489c841d22650476239811d112e42ea09cc0371fee043c0d4803f000e5fbc3be9247253e0b9409c411da26a11cc74d8e23034e106c76898110932125c89e811d1f06012405386971261106e01b8ff700e203ac0e6875b0f3a106c0d081a91f063124a9c441b88e63a6c24b80070b12168c10281d32279))) (q (ReplayFast.packedGroup 6 0x1c649fc868684130a7c142821110fa16cc2ab8555028d06f614f829b24c249640de889d02c506f6166829f0536498437286d50e22171cbec85c3123a172414882850436197c0de8209083239e473184e305c217dc2f98e6904ae39ea170cd891aea10cc68d42099ce210ac9fc9022837b162432f821b04220a14148829b0b92170c14f85e1123a1b542e392612fb21b9436e93e1006a015416692590e16175c0de820905a23ad416cc1691d190b460ba93d08413106416685890bae197c10d8211050a0a4414d870b0b92170c14f85e124c224742e397d924b21b9436e86d527c200d402a81bd041217dc2f982d102d23aac12b8ebe85a33a5c740825785fe227413642098536498437285c30cbe44543de41bd837a082412b83f714f229842198a3484af396c75a8e8d1d8a06a40e7940105520ac40f48ee28413020c35180e304ae106416882d921ba06840d4831315d23ef421a820885b353247be4209839e10644d890dd10fe1d543ad81a11fba06a43bd879d033e07ac7d4889307220822168cf5d035226c43ac90810f363f9212bc0e32b321eec041846909c6077485b930b00ea0b643aa875d0ef6212c449862f0672095c13690bc81c73b7c07580e31ef2138c7a842cd85361b54389829f24c21b9436e93e100aa00d492c85c72fb2170c48e821b28820a4414282110d4616241668055281a0584a0292df02c65f1c74f94f906a256147b887bd205a39cc809902f00c211c2166c2cd05a21064873902103523eda168c41921ce15ac83d42cda81a3adc7938e731e36397474781d302d2138c3d6429f8536197c37285e50daa1c449fc829e858f62ec4fd42b3942e0e0c4fc429f8cbe579ca58829106190a6e10d829b04220a141599545053e086c32f82b30d6a1af41638211050a551414d85b50aaa292c0a38291056d0b1e32f8fe92882110a15bd029085639ca159d7ab05360acc10d829f853e0adc580843307162fda15bc38b184d0ace32f821b14ce0a6c2828a4b1202051c291902a853f2c5c57e843315b90a6e10d832e852b0c9cade4291850a084432f945d0bce21ec2e3804f244658141f542858cbe0a142ba857707321482142c2950436197c142829b004a1c64a3d936704f60a4214dc65f050a0a5414d829e850b0a140688586853f197c10d82110dca561435b859f20310a6e59d821b12e2197c14a8211121e579c9b395f7065e0dbc9f697eb26de240486a89d8852b16745c74291ab0a1ada142cb3b264248fa129d0591de5094637986f91b2d084632f86e52456197c5a3821128d9092606780d10d4108a62d685a10bd61ae210fc42d0f89086e5c7855702b508561268f7a842316ac2d085ea83d30a9cb8f94fe83c719840cc85532bae57bca1286d3063a2f24b3897bb192e4c5ca9a86b883bf458c1bf41d9a92e1caa0ebc4ff0ac25e5a0e6c68b300506ee52584a0836b1074737412f826204bc5de41a7838a1e0c023c0fd008d068e03c8a5483173c248e084191e15015e02b81a3036a2c140474057834606d4047865b034e015c37283ab222a14240c58873101a57cc1d641b58c620cba02bc32f00ae55540d140578346551c49381ab036a0f6c114805715520adc1d540578346551c02b80531dd20eaa0dac431034e30c46038bf5182e128c5c341ab8b8a02cc12482513196110401941a7ac1a18ac61d95670c5630ec0c98f0d299d068e3158c3a832715545f086e7070a2cc4a25832e831748340908bca80a3014408b81b5028506264e189f682bf170c4fb988523ad04ee2e185e5271a2dfa09cc6ff22da280c4fd813921f227fc3148a0902aa023c8f489f88273147c9b3411da3ae27da08cca03015e2812088c32f13ee0da4806410d968e280a079c031003a094a078c0a105a50396380961f2bbd02ee8ca8cb88163154c62240a38ac60bfca754099a506019e2b890f906021cea022c6ed0ec900de8ac85f723e9001e0339139000e026489980371da2011485d8423182a44ea04cc0070376019e44280378232011485d803700ce4d9483e4067800e4f5c14a4007808a42ec00381e31cc9001e89a804521763a6c8278e65000e138c270913d22764d440d08079008a42ec9b280371f0641f40d340079cca02c401b8ff7209e043c08e9137226a0efc2338067008a42ec04180a30efa1fe43b08d91087214a43188007227a14ac84d80bb034206c47c1803f012a039c04c8741225a0aa410d82912e3e44aa05dc045217607840cf8019246d001e89a904f0162028c3be8761017603940d080f1000e426a078c1a1008a42ec01b8ff7010e06c49658f83225a00fc0738094800f001c98340bba26a047489b83bf08ce413c05880bb1daa0fe2072c0452176079c74d8215278e169472591388147047489b9135209e02c405d83bf08ce0fe401b8ff7021e001c74d80a3165e62ac89e909b2262021c91e8ed4817700dc7fb810f023a44dc1df8467000e3a6c3f487ed0ff2491c21c80a3165e62ac89e909b2262021c91e83752a6d02c608e9137016244e405d913308a23e0ca9c80452176012492140bba26a011485d8419017502c608e9137089a02c489940bba6ca3b42058c4872085011602281d91f0602c40308edc8163064c02291390b1e03cc08e913708d2074c04180371fee001c05881ab270502c6058913301ca3f7c89f82e10176) (q (ReplayFast.packedGroup 6 0x19c2b8954d143e612ca5d4067aa3615c407797cd05b6040403386ff29f25fa404886ad0d62124c73f81eb01f1024603380ef0a9e15c4be682b9228a546c16d947730965fa447c810305ca03f43719413265a512c04882ff15c902461f480031cfa0bb417f828303f60244655428385062c2a17fc6290c3e2c4c8f542eda3c227a2172c65b27090a46141983f16150a0e30f8623161908ae274802880cf040407797cd05b60ae486b951b0ae20a4499e87071d8e01ac033835311f2040c29186e7095222f46929069287608ac1a482828523040415c80ef2f9a435ca8d857106de0a4417f852305ca41a403592231ca90a4607797cd0572435c2b8829105cb031c29188bd1a4a41a40f59845268e62f2148c36f020203bcbe682db2a3601ac148978b11f10a4608082b901de5f3486b85710a9e019c34886d70a8a6114a908522820303bcbe682db2a3615c42a796c1276a43e439e86d70a8a608ca4181eb06de0bb476a8cfd065e494c99385710e7a4ed487c86d730460dd436a96c106de153c2a294832a3603bcbe682db03d60bb476a8cfd065e41c417282b921ae04049968523288e0a42176d08305fa4acc0818c0485cb15c4b60873d21f21b5cc1183750a9e151407797cd05b60ae486b980b05da148a16dc5710a9e11cc23c924a85730b6c15c84a9028d0ae6172915f06d60ae437186ff0dc10ae62a7834b05ca15c416d80ef2f9a546c617806b0d224efc86b94b930da098415c81430522006c13682868697153c2b882e524a6457c1b580ef2f9a52e4b6093b521f21cf436b982306ea41c41d385970f850b9616d854f0ae261b407797cd069643e423c82e515010d2ebe685710a9e1b5c2a282e786ba59fa172c0ef0ae21cec03390f903d62d7434d42dba84a03bcbe6854f0ae261b403390f908f20b6c2a298230c062d74a038641222a4e14372856c85b7066436880ef2f9a43e423c80670ae2153c2a480f9280e190488a40f9a4922a02077d51b0ae2153c07c80ef041a06bcc1185490dae019c7eb809881df03e42a7857130da2f7c2a7857105b61b5c2a2948301f24efc166986d01de16bc1b78261140d0b6e07c92ed028d0b368a2814681f315c4b3e80f8857727c4599813516ed03e6a8d85710a9e0aec07c82cd26764514afd8a4129f2504c2d7806f01fe4322166c0f9059a0b6c0f280f92a361a1418092cd252a03fc3e142cda49215c42a782cd21f10b6e07c92490ae2153c39d82cd8dae505a07cc2bb01f215c4a7c856c81f30aec16685710a9e079417280c901960384106810701fe03e4b42816705b64514a0990c885b715c42a785890a520dbc17390f90dae1b542a2982329060dd4c3f8f7b12960cbc98d81bb149601f48058ffd20023f3480790092022119416d42e78d363cc47bd42db85b6077488242e583ca546c2b882e705ca01ba173c1e5074e43e436b98232a360b9c47c42cdaa36041416681e5252a0d2c87c9425041d0d2e0f2857105cb11fc953820e859b04142b8854f0e761cf436b82f50a8a11fc16642bb837a15c42a782bb0a92151436b873b00ce43e41ba819907b60d5434d42bb8ae20aec39e90f90dae608c17283a70e890c4e0d8916885cb15c415d873d21f21b5cc11837530160b9c17282edae0e41a2173c19906a90b962b882bb2d8255d215dc1bd08fe0aec34d86412a950b864278a9c859b546c2b88f4700de4d14c1142bb8a9e63342b897e90d220cbc8fd42b98a46435a14fd3c32ef10a6e3479254850b5d9493342579eaa193a09cc389005104761c18029823a280c1428111023a280c12b8a0b0272055414f8028823b0a6c5059547049a047214dc89f02220a6c50492fd140a06f4500865f13f20554971808f0052199c2e089fd16f624a44ff429b82be188c50242918952151c83495fd2ca1046638090908223044450481190239044608889f8831319dc6b34111822228040de8a0304ae0a445054111941a247c14d8a03091227f40af84f312a22814333838f0ce215348374029822200a4506411193f6023c50089f90222280c0c495dd13fd062632f86e32b1a0622088c08f13f21b8c4fd91e913fe27dc64789c2821b46dc4b84029857227ec4fe80290e4660f4500851f021a282c3128111140904366e0888d1b7a199c9b38a052b6655fc1f0848702190ae64fd89fd00521c8cc1e8a0114120a14501848f2b46057c502429f93ee41d44e1429b8bae0a6c30f8a0485371c8c50189f904ae282c9b384f1053627ec28d89fd307a28041ef848909e65c8c33388331ace2104401808f08b6053ca6d89ff05721544c6889dc8537280c12b8a0b13f20a44501818914020a6cba389fe8537095c505855331a20472148c291140a187c501429193fa280c3808291212227ea148c9f70dc613d44e1925d050b18a4504425784ae1c2c14242578e16095c08e41398c3e281409c851b2fc504e631481390cfe2822142c32f1415095e142825714090a1650583690c4e282212bc61d1415046631186290231086e1fb8d8e837b197caa581bc8147227405142118696058a104c7bd07ee28f20dec65f053606f49b3851b01c906f6009829b037a5f4432f829f050a084410d820920924964a1082570b6e16ccaa787110922155c36c96290eda0aec35b42578cbe52c412b81bd2fa21b9413d836284af0a4432f829b0dca) (ReplayFast.packedGroup 6 0x15c40408f8b06ea06540c880cb2f0e020c03e8e9f0c763dd40b0857d1ebe3f0452f816f110239720dcc571000206e4187972106ae118422483cf28c60ed40e285592c9d0ed62b881b731a217442cb85e10bd50d5e03d82a11e6e574c625430f80f6111c79882a118960b060c88fa0837301fc03e80810c7653947b282a1088d00061ab81b9013e028415486e3015a002c00080b700f601fc04180810bca17fcba1909d058a0b0415e858b27be426485185d7212a08fc3d187c1076a0c3a2c5c07b0dc606e41ab85ff0ba6162a2ffc09f0142154c617958d1bb60b142bc837d074e23e22e9c07b0142027c2f286e300fe020c0409743213a0b149f593df0ba51796a2f82a106660df41d4829a8ba701fc04180812e86427484a82bd21460ed44a1894d128e47a44ad4357837201fc04183570cc23034c0c84b10bca174c4b9896f128625b4a26855f104a209c42a888d28524fc44bb89330656517a2e9c5d30b1517966068661014201fc0418081233a0fe484e82c12e95174e03f808300fa174c4cb80bb0fde0f8ca3c45d38ba625341c189088ba701fc041807d289a157c4128827100e2154446845928520f8c4a3898327e2517c19589348b17254c1c189108963174c4b3435789620d5c29ec9ab0bd625f21abc1b909620d5c04f80a10a7a10144a7453d80f601fc040853d28be197415086dd06661254329909f06fa563c91e908f0b1e428229ec0830bca25b4362897686af01fc04189a712be26fc4ce944d0abe20944138855111a4fc44a0832b2af20dfca2f838f058226b47608357122d12c60dc84b10a7a257c4bc89bf0912162c1c783932af225022c5c553092a027c050807f01060204859909f21560be46ed847d03e623f229ec0a10aa601ec0588ddb1872606c2ad84f5095e518c29e894312b6162c4b3453d8ba6020c040853d12ee24cc37b83932b8d14f6a15858b100257a449f44b18aa606e405080830102253c4d389ab096202c46ed981b134a14f4335863928c6215449c888b2c7912c603d854b096212bc27a42ff85fe02ca2f5c07f010601f44df89a1132a509ca1792f08bc317942f0895e8bcb020c03e94270b16200440f898c8bc301fc4ce89412f8226422e9c383125d174637180830102253c4d289a7135618e442a888b2d4624e40cc8703065657322cbc08312f225f44bb86c5033225b20dcc1b90b2d1726c359069095611222d6c0672e8516867c28fc70bfe3ef22cfc8df2a51165e46f93848b17020c03e808128ce509a2b8c6e311be56322b4c65f2fda0134c054543a846481c0c384311a6515061c18c02829b146c4c4814d20fd033e1c388c0803f022404580cf01a2007a10fc21f14ed14ee162837c81ef4aec10c80f7038914dea7e96208a5b45242128ed88a434bfc16b4509acbe141631589f289eb00cc95b988c89d31c7c26c44e1a546071226ec0332e62050a268cb630dde365a264c7b71f9616ca25bd76b04221b8225ac6e30dfe3b4a032c065309904be4e2812f157204d454d44a192d6412c78b44938802100c01894be892304c4014447b8ca20ff2233d2951dc1119613d86ba850b5294142852d15e1115e2bb8ead2fad114617a9622889f287c969444d90665122221c1af028d10e650f983083ff10e44e089df03fe279a21cca8f16a22a2221bd4fd085610747458e6e886b40f4759816b1fc1105e02d9372881f1984b3c44058706008a1ffc4ff11450fe6c68812d0aa65d820efc19903bd0fc667a8c3c86270c4c0d88354845316ac11443bf8b860a0a1dec7010e1e579434343ad87ee47c21d5c48f2bd90e46409979e86270784189436b80ce0ffa108c11f04210d862e793a884a31bb412843578b86620a1a9c1d530b9091632c93488473091411c4305805a0c121a8c057189d0d2e8ad8f9a85ff172c2e942eda6aa1b24bdc40918cbe579c04883e501c90b9e4b882e5849a4c3216dcc8b1b720e4c67242cd8b8243f215bc4cb07d1008e0118c31056e18a461542b9a6b22ca2011cb29004630b41b482b9065e30ca15ccbd923862ca4330981905724fac05d42b9811e2fb460e8b290cc2008c616936709e212d41ee8bff1022201cb6684872cf10ade0118c2d015e2ca2011cb29059a008c6198621065e48546184023859a560c2f78b2900460ae416d959b049a198c15b42cd857217bc59482cd05b7188c61842cd960a198c18e89d324690ae630f8c2a856f0c749a6413b8e02196c23d813a85071c046a785e88203448cc6040ef8b5e5da204cc4052096171cad74091aa5a29b4add40678ae2019c85a832f0121001681180051fa10246048965f01de019c382951b109a026448a40ef8a9e15c4c36806717563784130810105060dac0a1814700961b9c25480ef0c010a0e080809100ce2eac5db80ef0952148a080c54f0ae234942a48199028d03be0338571216a2d5c1734091913a019c426951b0a9e1c14371828301320dac3f18de10d2a024447c80ff252215c43d98a7d01de451485a954d059a3d3cac1835315021b8430a83750a8609c49c282cf0cca04044f18003056e2d24227800d801a39d2141c067109a15c485a8a810332019cac180910dc6546c3828de10d2a5f341a9884d0ae242d454088f901fa03bc3d9836b0dc20dd43f38271151904064b18fef02be03e61c2884e81df041408497cc8123)))) (q (q (ReplayFast.packedGroup 6 0xde01b85f50be6453a151c2a331090d2eb42834a854725c436e82a32206171cbc18a4525910a8e08681bd05463c3c4b8907514760092151c5c3021a1b743b68663136d0436331810d310a1b7436a910305460fe439d83a9192e0c7c1f980fd2b250fe60de8f8f0afd0926c64824887b7198c2e282a128fa0f6a1a0d45119990b666b48cfd0b82344c6b495151aa105560aa8cc105b2188c65e42d982aa330490b834082ab15341fc85d10ba6330c173815505b232fa2e9cf0d024d0fe61fc8cbd198a1bcc2e880bb0ba6303c2079235090e199c394888d1072164c50c84ff1969174e66285d10176158465a45d1837a153665d83f90c3e32f21fcc54d19860fe40de87528a9b0fe49b3818909e232fc44e84b1198a153450c8cb518ae328c47796a9196d0fe64a483f90eee15363308c0e87f32f4c1fc8cbf06d25ada1fccc0f0c6215340578cbb0cc218c46628bd301761b8c207923508f20e2c561981907f2328c1f48cb714922bbc1ef855f23bd15361978cc288e709e41df43418c5232ea16cc6311e710a8e342946f27b508de29b920b0856104416c8e7083e30f9c32f978d037a07c413d94f7256d049e1a0804d809a5fdc11b9563251e0a8a026d563024e3a640268146824f5fdc11b86792fee1714c648e99168e174487094c308e6049c99181ef0a991746ad79221168d0196604824d25ad000600080648b930004b1b4471800211c22d0c0011b31167e00087468b2f0004620458f800256da09ec0010279030600080c08b1700043b4457d80021dc22b8c0012405150e6b584e52c0e11e4c5e867c8a7b618c82a44b7891e50fa1dac57511cd0daec4a8cfc80d701ac309420f87be5722013c6ff076a0dac29e84df0e2213c4389815505020c84a0984b729f25b041d486b1259a00540438017004e02140a1820f2c26233a25bc3b50a7a137ca0986ff06d61c440aa84b70a363ce225bc6ff0bae14f4389871105024af425b44dfaa5a09d426f453d8c3e150c37f87110a7a0ed4aa6867f1eae1aea2a1c36b04c514f61b583b50a6605541d494f90aee187c61080d707162bea299c5332a9912de39184b683db07ac0f694f889bf1bfca08436b876a103c39184df096e1bfcbf083b506d61b8c33086ff2a9a5b04a0483630e21137e26f92392eb9137e1da8661269e5e6c60686ff0dc61c442278f570a3648d418e81552bf6125c33395d7020603f4265951f05ae39f4147823b09fa47f4a40861f09be0f7c69144dfa9b6187c6d344b7ae1206aa258c6ff0e221c4caa6867f0b4619d49e94461902e1f3437e81531e9a34221dac629061f0c3c66e4341837a3ce2187c383184906e61c18ac6836f0f8419385bd171506ae67083831851056615682b52201033e06782b1056a38aa067ce19055a386a05ccba1005e63149f240b7a6fe5312056c175015902d69b884b6815b06a401f81d311420e1497b40838d925eda040c2c31b4901fe397864e80fb1bfca12898e80f750bc90e400b823a28a2004d5532a2900060008121000218b4004807f061d002603e88870f9e0ed4000830f00f60e4cb1e93f10cce00242fa808106823b5c0dc400980fa21cc1878001241a1f843e783b50c6202b40058009017202d405b867310b61f7c3bf92d90f8e1dbc19f84df02b205c444883b68103000403e87cf0c3a17d41a0891080f7000425883b500f626fc87f884680f70ed4187807b0cb20da43bb808080ff0e0c47a407d836e14f403e8821076a0c3c000807f0046033c05889070a86242203fd491076901f62b8807d0356020c03f88210fde0ed44b688ff071602c446541ab861e0e1446d407d80fa06dc041807f104215c43f781ab076a0004aa3932b016226620d5c30f070620841da807b122206ac230407d900601f42b8c30f0706240a29ec383061d06de0db830e8963189448b407d810601f4a39446180fe020c48187ef12110c3e000830f065d0ed61978000861f0004187862b12a50c3e47d830f118e46748bc43578aba481c25386f907ee13ec975400186ae0004b33435787160004b32430f871623ea000c001125600041c189608003167c00042c1864e1a320dcc38511a106ce09a80ba800300040d981b7870a45e446841b38002235c1c488fa81030e1447940218cc6577a000c57100021b8c0d980210dfe5c84ba1962d05420b041b98c4a804306cc0db857100021b8c03e808103720c3c010835718963e441b983b5088e58b4798870317250ed6000807d0006020423994e51f1a07247b7858f0ab202ec458813500450d5e1ba82a103825394223430f800215c40d981b9245a01f40db80030dc60b0423094410892111c2e483cf08fe5394258946303820c3c1bb95cd0e02245c90485a114be353409a8c34861f01f40408f931f221c9c7c342c180f63cc41509433189611fc16041b980fe01f404097610d320a847b241b3800201f40db8571010602047c58e9f06ea06447d596bf036653940e48f75096206e454c8fc08373020c03e87271f8611e47df858f0762253a0d9c00100fa020c74f80811f160dd47d58191054215c403d858306ae3f04c68831f096206cc7cc8f75076625342af894e836f15c4000808300fa02040dc8f8b1d3e0dd41508191036e3eacc68830f2d7e0d5e03e808301023e2ca7785831f863f04393853c861f000474f808300fa) (q (ReplayFast.packedGroup 6 0x1bfc15491fa80af303c02b8f0d0dfe3024026805726be5a4202bc04d00ce1bfc38387050dd2015c67e8ff31812352c63f8d5b0b7a0c9c43386cb10ca1f3c413885500fa01946b48c09064e35440058d1305b249e4730921c80fb1bfc02b94de80cb1bfc026805718121b348b5969080af18ac9d9404d80ae05541c180650dfe015c315832f0e0a3004601804d0c420d4202bc0650e0a015c351821b01360194315821b2dde07c4032862b04361ba438688731042203412484e7070601f2124c0650c56086c1c582491ae6509457a424980ca18ac10d86e903e21c3443993a5070632aa10dc0650dd21c140f880570e1a21cc4068249094618841a0405780ca18ac19781f10436015c12b84a304ca0134549426589462a4202bc32f00ae013460f8bdb284a55ca12bc1f100ca18ac10d83830e0e316440684bb026e0e7c197804d19ba5094568421b8dd2129410d870d10e62034124c4b907aa547210dc4a5065e1bfc374870d10e6203441084b92dde01f410d865907060d4210dc6d50706015c608867904ad01f66558ccb0aba47fc903404d84920132032c0650dfe1c1c36a807d04360c6464a421b8dfe1c1430f8cfc80fb1bfc3828cfd043601f46df82650c3636d2132c6d5310a0d2a03ec06500fa099210dc06504ca086c03ec6ff0d9a0e0c1c5807d0cc25634569421b85a2099419380650dfe1c1467e81f104360d5c03e942504ba0d1c1c58b8b28d62c3a1abc6ff1aa9097636a86d904b90c66c42807c84371c1437f81f10436344c6b6848d0daa0c641a5c07d00c90c66c20904b0a3a358cafc421b85a2099419380650dfe1c140f886e90daa128c18c807d30822c1467e851d092a480482591f11d96086a18cc0650daa0f54c20807c85a3099403286ff0716509457b406584ca1bfc3828cfd03e21c1c37486d51fe601946bf8d4b1aee347c16895dd1b1e0c643118d9280cb1bfc3828cfd03e21c1c374806518fe32346438c770aba3d0a032c6ff0e0a33f430f806480ff0e0c66f406586961bfc7f981f100ca35446ad8d130aba1bfc3828cfd0dd2358c1ab928b173a10c440d8d692fee20d49278d6c80cb1bfc3828cfd0daa01fc6d18623310a36b4026865f00c901fe13286ff19ea1bfc132834b0aba0c9c3828cfd03e21ba403f8ec30b8234dc10d931480ff0d2c32d86ff0e0a33f40f8851d294601fa1a5c2650dfe3fcc3828cfd03e21ba436a80bb1a4e0d2c2de85c11b6a36ec18c851d2946125490083ac86970c9c1ee9526868f16f42e08dce80cb1bfc28e8ff304ca1c1467e81f10e0e1b5431183472fa256bc1cc94b100ca0f542b184b91016204c40b834b0702320c7c08d8e87030fdc94591510aba17c4bcf8c86869735fc6468d9d11b236ea1a3cde31b7e327c6c98dad0b820c9c761407f87ee1b542ae8357086201fc8fb4319b10a0132168cc831b0a0c9c5d942658dfe47ec37f870519fa1b54c4295e084bb255c398894a849f19e476b804c8493089c151421f8daa1b6411282a112263cdc7d041f18dfe03520f4d25f270105165458b2081c7149424a920114b646ba066d71b0e75028e0148a9f02622f9a008c01105ce06f40a28f3881331d441a080919b523fc2034d4e5267d004604c806904f61c4c36a95af002225d436c824f043e197c124889d06320c84b0c82e70696132c758947d1c9a03341af40698132197c1248011037a4e7c773851e8023026444e821f00220d947878321037a125c0f8401183d2087c32f889d012252c4051961901320c64136824906420b9c0de851f2d4208640f88011070201a4bae816480d301a452f8a111e4242048769153014e4facc1380e3114901a6132825d28b20d1c13d85ed099e01a4168859084cb3c84840816f21d907c604c8321037a197c124851f2d42086410f889d012252c45a3826504f64e7c2f69585099e05940f84265813206f432f82490a3e1c4c36a95af09962e3a0f4c1e901320c8432f82e70492099413d87130daa56bc1f9827d07790fce0088ea483d30264190865f0632099413d82e7037a1b940f497ed29250e068e391c51b5209720f4c2e70cbe58640f487130db23d1c1c04265843e02440de865f273e539424b93048147197c17381bd0dca028c132939f2fda084a1b2c1e51725099604c82e70cbe09ec389827d0492028c1de81bd0dca00442b4928c8493223ca3d421f85ce049a051c09905ce06f4051827b273e3ce20f8c8a9046e297a034c1f704ba39e476d8ebd00d23a52051c1bd0e32147c04c87130daa5f4413e95af0e320fd444e8091037a133c0518eaf02ca5d7434340a380520e0cad54099837a197c35e956b0146197c35e86b708f24f5caf380988147197c72f82e7037a028c67c8f388147087c32f81bd01461c3c1248e9903e2147a051c28b01460a32124c65f0d7a1adc23c82e7037a4f2409386a0843f087c0de82e71e71087e32f93670e221b54ad782e72a9e1adc124947b049e586410f8a83005e09941f5421f8e221b54476865f0d7a4d9cad792272a9e1adc124947b049e1c6413f889d2c3206f41fc978d257251d4b75836507e60abc10f8a5f14223cb427d8415255a43b21fcc7110daa23b432f86bd26ce56bc91383d50e32553c35b824928f609fc44e8667037a229c79696eb07e651f4157802914be45bc1c589da87e75d741b281651219) (ReplayFast.packedGroup 6 0xaa4012946885770b5c17d964905760bd217dc2f505ae590419780cf233a307a17ac2d70e4609bc067802517110b5e315964085773c34b20426f861e09bcb2082bb0706189c60f42bbac8209bc3138cd884df5904786911b2c823c34b2641b98cce19bc1b540cf819e0e2c1c38bd6819f06e455240b785d21eacc334049809209bc06780b70dca1b3c36686e30ada09e4308426f84de62942108e3284df033c05b86e50d9e1b3437198c5009215b430882791c71012606780490e361ada0ddc1f3144a3b92067c0cf063209bc05b80490e3a1b9437186e70e3609fc03c81a305ae292c17a81bb1c16383415a827907024d3486340cf863209bc05b80490e3a1b9437186e70e3603fc13f92bb0432267c03c801b009e0b5c1c082bb1496033c96082fb054e07841af834687031c6c02482d70dca1b8c7058e0d1c1e000c2ed82b517490d1e3b3856c863349a413742f58dce051a137c0b70dca1b9c1378e37083a104471992db1c6909be23c80b70206126437286e30dce0fa471988d31a4219dc19740b78dca1b9c17a98c504de631417a80b7085a0fca05bd3d7016d0bd637186e705ea1b8c3738900816f02dc024902485eb148c6fc40b78dca1b9c17a98af016e0fe417ac0b705ea6294c5c98c51c8d0bd6214841f0dc61b9cc5285231c7d0bbe13388f8816f02dc02486e30dca0a1c2b698c50d9e1b9c38d83e91faa11d4305849901fa0bbc922864e85df1c6c02482d70dca1b8c19788ab218e033e02480cf1c0237f41558dfe84df62d4721840d07d238fa05ccd311ad102dec5283d705ea11d4137842508420bbc6fc80b90e3a1b9437186e714ea149c2d78319298a02dc0a381172a6a126217ac26f0dca1b8c3738df3085a0bbc71f80b91c2229d4293816f0b5e3852177c6e50d9e1b34371856d04e21842137c26f1be238cc02d98a3073109be6f886e30dce108cbf34049b14e09bc02482f505de120c9c683471be610243618862868f01241778483068e1ac4bed4347850238dc02482ef0502120c9c6838085df0bbc02486e50d9e1b3437186150ada1ac41de80490dca1b8c2b686b104de10441cf8df685df09bc177404984de0124177c27704ea37c213ed4211bad012613e86e50dc61c6c02494b10ad9012613e80490dca1b8c2b689a9063a33f43158b9e84fb1b3c36686112d761c6c36792450c9e09bc37286e30dce09dc19783e91a4237ca137c6e50dce0fa421a40498dca1b3c36686e705520124079827d2be209bc98c840107ad012615482ef068e01241d6921f003a12dc9848de8896f0eb490f801d27ae10949848e04886b1b8c37389010a460fce2128e3e875b01241d6970107af0fcc1eb8df487e7102c20c8df2875b381c20c8de880930a04701804926110e7e1408e36868f0aa417783472f220e7c37186e70a4625aa1cfc6e30dce2464a5943478dca1b9c704841d07d23812177c39f05521b9437383ad05de0fa41f98409068e37ca204c42507f310746fb43f38dca1b9c154839f075a0bbc1f486e3050238cc210841d0a46391a1dec6e50dce390420e98b085df1b9436786cd0dc61b9c17798a51c7610946fa82770c2a234a177c2ef314e487c92288632f3600c4c258c4d054d0eb620c86e50dce102c20883ad07d238f21d6c41508160fd4046871d0dca1b3c36686e30dce0424c528df31c3a38fc13b851d110216bc30a8e251c1e072470a85f703524b0a1cfc6e50dce0fa41cf86e50d9e1b8c373871b1a420ef41d692450caa0cba1dec4090dc61b9c1de82b10a4638821dec6e30dce148c71843ad9c3e0ac4717439f9c3a0ac47164399883238d218cc399084a0c621ccc4351be605d47074381883a38ca1a5c34b0ce219a46ea43579b8a2abc6e3434b9ba237321a3c42b1c790c666f68deb1bdd0026004950a85a3157c16842d990a60b562528b5a85a31294a8442a5943e3fac609429b82a65a8ca98918c852b027c05095b906564f54a2f8f37032a443a132c4b70045095e335825684bb01e4440940e84af214c4448944849f52dcad8415b865e1c2c10a8509042a056a125c3310549085610a887104930cbc10dc2a10cba092416a8f310636092c10d8d330116179210dc2a10cba092416a824b1e620c6c043821a8493021404f80a10bca086e0ca81910535085619781f10c560cbc12796c883e302c481b407f97de32aa03ec31d0cc2495c73f40658aae327202bc06504ba013403286cd00ae196c88a8f7a80af01fc03e80570e0a07c41a08bf10e9e30da0f8c62500fd026e1c28b2080ff01f438286ff19fa578437f807d0e0a01340de8fc506a101f6032825d00fe01f438296c90c3a098a03fc065009a1b3432d911500fa0854aa3407d8e0a019403e804d0dfe196c0de8cfd0d9a44541c58623163501f637f870500ca026c32c86d50cf2193ca4187071a52482403e8cfd00ae34841f483f7228e47642fd807e81371bfc382856c80fb1bfc3828cfd0c3e3612032c707065e019403e86ff0e0a33f41a380571a4201fe30f8c95052a361203ec6ff065e1c1467e95e100cb01340de805700ce1bfc383870519fa3fcc0328de306a2327c6c985c12dba202c5e18d3a80cb019402686ff00fa023c5d8935f2c3501f637f804d00ce01947f9870519fa1c1c374806700fa627c2e0832710ca215403f953c80fb2ccc9af965e80cb))) (q (ReplayFast.packedGroup 6 0x1a3c2ef43b5876a019c1f5954f0a36593c91d81470b465b0423c86ff0e7616a42d780172a52069c1b9830f0c7e51dc2e1866487d7553c2d196c105de0fac356839e87d7553c2d782ef0a7a503a1dad54f0b465b042d486ad27090bbe00b8f7a83ab2114014407780ce07b4c3a88ac802f005caa740219d4614ac7894017802e008413f95828043005c126851b002e00842d785a906325dec01085a32d8201dc358866106c501deb06862913e5008603b9413109a4e34010801700ee504c42686ff08521b7428d83fd2c9e00ac9c6840f2b0606d4138827b175e075438f895908ae23e4085820d0bc1075628d8197aa52178203bc51b2192093400bc0770636553c03b81d5002e1674b60851b0b521bfc39d8197090626d44268557028e093c4eb82a58c461ef20cbc71f26d211441d488f8802f005c0688575032d005e28d82a5002e00ac4cf83fd07d60c342d184990d625b02152c45111f215dc0cbd7e92d821bfc39d8193319a0a9447c806f032e5f5a152d6c108f2120c080c10103ab0a04ac141018a36432203bc6ff149a0bbc167934100ee030406f873b2d82146c0808479090616d41ba8355054a071c1f488810619040652682ef0dfe0b3c03b80c10e760ea42f540c180ce15dc1da4077aa9e146c03382ef0962040c9a080ff0b6a17c4acd840f00ee01c427882cf0552064c32e81a30b5a560c44e82791e9e559437f81470ab60a3c01284a5018210bc0ea8f6d1e920dd4080853124ee16ec41188250cce203c42a863715d22332217c14713ae26f463a8a37286234720eac48b14d1030601284a501921bfc2ad80e129da12e4408880b0fea207c29893d9030e03049a192b51aba0fd4217960d0c52122c56c40c18dfe1cd41b893d3096a08c403181d5278a1e4406091d32302438c88e91e5229200dc23785c88183117c2fa80c10b2e0b748a545f5882245fa2f8c0770a360fa4331974a8963553c28d80cb05de0b3c2fa85d307d212c22e9c6ff085222741b88287243649da258c2ef2682553c28d85f5096213c4167828f00ce009437f830d090e168c2d7873b2d820dd43339535028e2b9c57085f111ba39f42fd85d329da12e4408880710aa23148fe96cd15b117ee4ea89d1139647a44e445f181961d24a3b42ef85de553a2f5c8f9253a5e22177c2ef0b3a5b042d48557126215542fa83e9061a4cd4a0942ef949a1bfcaa7851b00f217d41f484b10a7a17ac22b830d013e504c0c9884d05de2562258c0670dfe12c444e85f08bd7553c28d80790bea14f42f545f580ce1bfc44e80af0be3012414345eb828e01e41f485e58bc206d64dd81b51ce91786572862913ad174e9d981550c523a7229ec5a301fa582424c44b7870e04820f8ce890a7a41446c590eb207e05cc75a412197aa07c466781210ba600446658b4d0cc232941c58ac5096e0e7c60680251992055421983e323d233542af91750c7a13c49b3834083e3174c5a68661194a2f541c58ac5096e0e7c0f88c0d004a332466a974702a9174e2f08ccb0ba62d322f0ccd1169a02bc31183408bb7196ca94412199a6009e09080268ba718ac314861f19a633441a09367063a2f5433083630a3e0e2c9f58ac483d3019c0124049809207a220bc049082d090602482408ba30124a444101809204022e3c0490c95164602491f28aff01244f245698092512a2b1c04922d5153602496868a4b01248a6451d80921c52289c0492abd1436024879686c701241b1450980924062282c049262114060248c8e896f0124ac6445b80924972225c049318110d60248e44885301243f1442180921f62204c04929090fe6024860487e7012483c43d7809237221dec04927c10eb60249502873f012488a43998092266a1c8c0492a090e0602495d686d701249544347809259da1a2c049117508ce0248232865f01249f1431980924dd2187c0490dc106ae37e8344824f0e0c0aa40278356009c126812685f73dec2ab8a54824f049c43842bb88ea11ea137c2650716092656b8adb160d06aeaa38026832701243904127804e3c34013870b019f049ca55407f9a3628d40a98c72804f18ac0138ccb004e317c0678ce30a262884385836f0a4a246a013c385019e01fc013850520ea09243168ba282b719e439b414d809257549b940cf80921414197916b2d9101feb6489f32f62009c280832f0c5a02c403f921106d2375203fc3930092220c22583830d2e064a013c70b02b60cbc9d985092d9214340588027004a21cc4068aad00fd009e9438e52804b09bc012802700223374067862319b5033e1378027015e446a013c02704de33640678a1d029a055417d8cdd194e122466b8215169e143c13787cb17ad0536013826f029a33742458ca6804f09bc66c82fb19ba01241378025004e06ac0678a1d198e0534281815528e2497466b414d857609bc62d8a1d198e054c2818025061e04640a683f719b50c3e83a80ce85f709bc3148cd885eb41d424a42d789460e4486c426f870609bc60f82d7015e5bf216bc383004a09bc60f8011184a188c610426f870609bc5e082bb913a0092137c38304de18a4612426f804a033cb2698d10cc24fac01381ab0706103c91a831d17fa2fac243866707c658f4443880310a2116c046951f1e622d0a10ac0490d2d0096067802503560854b20402584de033c39182d70576) (q (ReplayFast.packedGroup 6 0x5c10a85ba80cf01f40448057002e06f41f88067004a02dc2df84330bca030439b855b0a5e208c412883b101e201c42a95150bd6187c22c96cd29b6187421382b1065a139c1d040c1802e06f41f8867f0c3e1872044c01727da19842e9407d8cf2196403391e700ae056c4148f350181013602682290c71013604486612d3a022411480d507520e9c0268227054616ec4d7807c81ab0224114838f01aa0f6c31f910d0c3a0fc42de823b0de6077c1c1845702aa0f8c2ee85bb107e02c490985d70e59077e2de85f5004617742dd883f0162484c760802481ab08ec0448217071e02dc15183f10b76035430e81df030e0664169802483bf02dc0ef80250c7e4a6c21986270be1077e2df81df0aa610c40e2929b011a0bec302954081ab16ec04480d50332077c849837f2cea07cc19596bc81ab08ec05b82a307e2009406a818705a7180431684a509b5035604480d506fd078e199955081ab009405b82a307e216fc114823b01120e3c330832506560c74169808d01aa00942f085db09a2542206ac5bf05f6181457140898b7603540128375042e154c04481c481ab0a841518229016e14a424f85bb20ea17ac1f480d50a4e4774316408985420a8c1b8829d06ea0be4044822926ee078c2a98c39013e028483a88c309ea10d41f481f311fa11f424083d284530c741148661073e0c5cb4a8d530d7908a618e86610a9a00940de83f11ac20e041d483a3073a0a3c15080b70d7a121c2f586eb0cce47f442b88551012222cb668457096258f417d4217863a07943308229042e041c35e463f846218ee1c183048453198411483808c7341d42dd462f8a7a544c21b462d88de18ae1c184568c4f0e0c237446b816e0f7c0a7846b004918968c280248c430e4c4a843b5815e187205bcdd90769009e01380b687e3009c1f841b9804e06e2071c02701c5002e013800a89a3009c268461d804e33f2304c0271a69181601393f68c07009cad44601804e35522ffc0272de117ee01397488beb009c50745f1804e337a2f5c0271a4117960138ff28bc3009c30442eb804e0baa2efc0271345176e01397c28baf009cad245d3804e47ea2e4c02710e916ee013965e8b5b009c4bd459d804e24b22cbc0271a9515de0138d928a8b009c641453d804e35fa298c027183114b60138cea8a3b009c68344f7804e344a258c02718ed12a60138b6888df009c5fb445f804e347a22bc027196111460138d3a886f009c69343eb804e2f8a1e6c02717990ef60138c08876b009c68143b3804e319a1d0c02716ed0d5e0138bb48697009c5cd4309804e36fa182c0271a150bee0138d3e85df009c6cb4283804e3282127c0271ae108c60138c52840b009c64f41d5804e2e0a0e8c0271ad90706be988f8836b522c012419786960d5a0c5c4a90049003e1d0800e82bf41a4012410189ee0c3a07dc38317cd03e62a2802481e722f401240b9a89e0b4a05bcd691a2602e4ab640ab8ba260ca051c4a71b7a2cf4443818710424ee4699407f826254cc27c96c480bf00b402f4077922a0092024d5d3016500ae8cf91990a56429200bc3b5009202ac186807701560124aa7807f0b4a15d42bb83b50a36005c03387230e1616249d09393275e17bc015802f2c9e560c0da80a30bae33e459f916d04e21cd49d386951e0e370c070819f034203cc07c8425083a3bc42968eb91d223cfc1d9833d016d03e6a8081d1040a1e6c3ac87f7136218bc77586ab1e2903ce29b84370856107475940a3802e553c28d83b500fe01240558077274215d49c9964f00562d2c0da924501e6174c3448665032d01de055804900fe0ed4186807700564e4a03bc45100fe15dc2ba88f901f602ac024954f0b4a0ed428d830d27424e4c9d7802f079a593c03b81c12b062d2c13a827b0506028a055d54f00f201fc2d2851b002e0bea024c0ab00f2005caa7851b07d20bbc2ed80ab2a0e032407086ff00aa0ef407d81a125aa01fc92c93010bae21f40339857272a16942ba83b50e461c2c2c4889d049e482c11b95290bc6351c14383730092062c2f781d1040a1e6c3cf87590fee1f744d880f90c5e04041d983090735040677884111dd903e66c589e11ddd02ae177954f10fa146c92c807f0b4a01dc0e040a3828e17940a39395049e08dc0148383109d01fe08083eb19f2553c37f967d1e9e5fa4b6083b50a36005c2d6807f061a2e645d0848300560074b27931f036a02ac4f180f902be531c051407f802e04041f583052fd233e415395830dfe0044aa7967d1e9e5b0433383b50a36019c0128079050209fc59f85e9282651dc36d85bb0dba08c406583911102061c03f81d508ae2e045a24457a4e62d243118837175101fe4b1845708be188c1a0807f094e054c41b94d088bf117c8c38bca88bf04d46888c7d148e633c6a444578052115c52c8a7f142a633c51b4457870a10be3118a2287d70404ac1954f2cfa3d3c1da851b002e0fac38f85570b56039492c887d2a7601dca09842f009e09fcba5442f846e584c11543eb8202553c37f80112cfa1cecbf483b50a36005c03385b508ae3a849b2925910fa0fac024884d0b864a4428e8373038e3dea1f5d38b050d0406aa797e90dfe1cec1da851b07d626d4aa6941307d2040418686bd133e1c7c98f92dd0b690faeaa796c1076a146c00b82ef0aae55141068c9d143e) (ReplayFast.packedGroup 6 0x33c3809091092a2e5c033975d00b247b40c4984504da1c4427893d700aa013c00c848704a658c412a907500d761547ee806b13aa27344e7962f139101ae0358a9f15462acc54d88ef011d01ae1d0806b15762adcb178abe80d70c9c0d587d3103a0e2c9338203161100ce067820704d6612c9eb806b04d200ca035c01300d613ba135c2ed019e170c1f2801300661c24135403385ce0dbc01942ed87e218a4103860285d70c24903857685cf1254103c2070b7509b611880f884a7184c35884ee840f30342e941f78d5a4faa083c8072d9900ce01983d2819f054408380c1092a0b9c06780c083e3019cadf41a589fe15841c982ec82a305440088067034a041c24381f103ee081c9d68110840f019c1038bdb187e008c48f8c11072659b41fb8153045f0d0c44442079522019c103838b20ea2c42103d6ef02a60c9c1c59801072641d456541f78682372c6d88c3714e233bc2b0832702a6626a0f8c61f0682019c0f88c47071641d458a41f1adda13ec2b0907511d61664418921327e22f741c58acc837b0abc787849c834b041c24a889d020e00440d28bc520ea2af20d2c61f113a3cf20a8c495020f05442aa8107037a634473b410782a24124848870326ba52e428d801724c2489c083834103e206941c18110834b0d049138503034a054c64c8629192262141c28b4083e3288c630850302a6069683f84191d25041e0a8886d2092424438186d90a36005c9308555034a041c84292fb1e1e0dea0d2d2310c3e188c9ae94b9002e12646b582af03e2069420a85f308323cba0f8ca731baa33cc64983931d110696c4297010c464d74a5c80170b12489c9188499019203840848d6b055e06942f1828704da08bc94c8089034207c44f741a58c46004ca3d961904e22a0c0fb8091022e10b485890eb1f76094c0d2820682a318740608623037a0d449f6866307120d5a019c86d099e16bc00592231d5e054430e82eb003200740b1870900650bae43680130b5e133c911800b1d5e054430e93d706c20bac262855507da017c1e381630a0a0d6487b42eb837a0d9c6bd41518b5e133c911886d00163abca0293d70aaa188c30f83f1037a15dc0e183f705d64022019c5af099e488c436800b1d5e4f5c2628361006600640b0816303de0542019c0130066047c18785c307d90d86016836102c50f4e91183d31e0210649eb91a487a7488c216841527ae3bea1e8c52312aa1c4a1e6c1e727e90ef68d68efd02f605cc86897f120c10e861c18120873b11dc9fa435f8a52161a1a5c52909650cb62948582862f14a422342f98a521122012c54700490b4e2a4802485a3152c01242b1887e00920cdc19b00490ab62208024855710f401242a38ade009214ac5730049095e2bd8024848b15e4012419d833a00920ccc199004908ee25780248467154c01242318aa20092114c54f0049089e37a8fb280d35df403441df80ce4d0a0eac011270d03161c180c4839b021414a41a7802e10e20cfc0410835056e47881cc82b3005c609414f80ce51da091c71f034d01f6033883c801f16bc6cf400980fa0d44007800880fb01f431483f0821b2bac93e981c816316fc25c9527101e0c9412b407d85ce0d4405786230c3900262dd83eb00ce08c4330804d073e008c31c83bd00fa45bc012800906fa0de40c3832b283e0f32004c04d00fa45bc012806707d619841cf8639077a008c05b82a307e216fc118828f00120f3437b839305a25ecc19296168013013403e916f004a019c330839f0c720ef401180b705460fc42df82312af2061c004846e80fb0134330839f016e0a8c1f885bf00ce08c42189293025a0f441e4855b0d3218f41bd95790c3a1b641e6860f0dee40ea007c59d0542003c1a8804d0b764744a19837d08fe555c0c8831f00fa027ca87400f8b7616740078a390161003e1f5800f043608c2007c8870cba0a842ce81b92c7a003c1e640b1816200944108123021a08c2091d19d07e243fc30d861c821b598429840b1816216ea05cc45105f615846de8c850c12199cc0180b68113022405c8f8905563e5a05cc15922c102ae26c871f2dd501f644c835e80cf01f4033840e80fb019c122812280cf01f4033975c80fb019c9e4807d00ce053c0ad81230cc204341c0819f2dd6041c07e8103268202ac05c80c18c3a187c1f840b980fa019c37f871129f24e8405c82b703be075429c80c08173019c28096be81570e0433080672dd603f49a0950f0a421adc0818107021a01f439883a5009a0dd41b887112826075410b81df20ea02e42e880aa842f5abc1f941df9cfa2d9c4f941d5834207541f48ae70ba24c4a0eac4cd09962b9a0cfc07d24da50244f6804d0e79056e870922502124aca091c0671e7103060cf920f024603020a7c067279e3ce408689ae8293220426c851e818349ac18740aba98a02ac0a480c1050d035611993808183006c9c0407d8cfe01f406086610d6d030603e806714863ce2044d1011efa0ab4885407d8a66553403e80890af24c8a044c07d0a664c8caa680890cb25d84330871f0faa01f494092fd0ab61c1403384810f4a137c01280b70c5a0fc41ef8433018257740a784890b2e14c40ea814d047a449a060c023069618bc11e974e81131ddc03ec67f00ce030c06884970d6a4f3c03386611e71019e00b806708de01f41c484a880fb))))) (q (q (q (ReplayFast.packedGroup 6 0xfc42ab8f6b016e16fc10a855b071e01243dc804d03c6017c004828f040a002c4298855101e222c01386c1094a1cb41274027804e04d425f862a811b07cc3dc855701421e043c192c11f2a046c10685a50b4e52349ea848103f10136022802b03e6012410a825906be3c3c2e3856c805701143dc821504b20fc402681b9011a572c02f80b9016e00ac1ef862908a102e63dc82a124aa0c049e0402b808a013404687b92b96096402f800b03720e3c02485570c6202e407b817d06560d2478782c1062e10cc1de8261005505f6a4685c70181046e195837117260b3a05cc0450372155c0e3807903260c6416282cb06fe4f041a4817c80bf155c09f805e811b09642f58045011a07d412c838f009208541f8811b06560dfca2f828f016e16fc102885310b2215c41d880f0fca2024a6d80b9236a13dc0aa81d10866115435583b682370114046820d037201243dc8259291a3c3c1b786dd06e201bc838831707d200aa046c1b9071e01142ab8783038a070c09481c1011a5234199811a811b02340228259009208541f8832b039a0dfc05b828f0b7e08144298857101e20248da929709ed081631b951505cd070612c85ea83730e3c0228557018e036c10583a303de4ca40228049042a09641f8849904ba002c1b785b7058221f41ef8e168237134412c80490f720fc42ed811b28be495419280090cce18ec39588870f92203443383370bb246d4300411b8092176c2688045042a09641f880b70b7e046c19288670012221c3018383291e0c1208dc25907e202dc2df80490bb61344022821506fe0a3c004811b0c6e571442982ef2dee0a0a08dc2e5016d01361c78049008a08543dc855704b21b5c36f837f28be0a3c14e811b2f5a082c9948783243243d402684f50842055c1978d6e82371b7ca2f837f051e1b6c36b838f0092011410a8259291a013408d83c50956055c2f5802b069a2caa0abc0b707e218742ef82512b8a320208dc0490dbe01143dc837f053a155c08d82c50325046e2ab81c721ea046c1a5404d879e0be2024c0450aae01340e3804907a606d407980252b6a5314c1986d70dbe118c2bf96752979012602287b90aae01340e28157041a01220abc55706fa0dec14c86df25060a8c012404d808a1ee42ab80a1013e01341518157052a07020abc0450aae1ee4050804d013e0122026c1b5004a08ec27a4049808a00242ab8f6b05463fec026863a808b01141198199032601241be837b058a1b7c0e280a385a2009423e934a809301240228233033210e41c7804d058a0dc40e291a103ca028c59383d2814702dc218929b0c3a1c2428994e5088901361c780b7046606641bf86df0db21b7419582d1004a10c4b3a841b262e4a6c17e86190c39012602282330ad10116022804901460a841be804d0c05028e022843904b20fc405b80a3009a002460683f300120df414795790b7e0faca0d83b305b20552051c25907e202dc024804508720c24228843301460814195837f051e506c42b882705d5028e228843304b20fc42df82270d920c94a9f837b104e0e3c44697c8809310e40228049016e028c21b96ff0a7902e619a8008814702dc12c83f10b7e2df422f8b7d0d46129c37a80b9110e21444338a5730dd012621c865d054206e4004836701460e82022c439030e01140248309086e055c05b865d054206e459e853c82af17240ab422788a210cc113857680930b540248821106610e4022855f0012180c1c1886b249d012616a8187010e10e4a26843d0862012405b42d58872157c022818708be02e4974927a808b061c21c8045086e115c2af907509ee538441088332f3a002a022c04d087209641f883eb0a5a011405b85bf087a208c41288552a2a0a3c1bc8009181a0cac30082d5076501162af804d06d24744a1995b90c3a10c433380452c66513221ec433289a598429e4439860a0fae1c1800884b302bc12c42e58c060e0c335830484b30fac12c82e50012467405b861d0bbe18ac2e08383060a389c0904435af7e18aa20dc37f06fa07cca5443ed88fe0c5a12cc3eb04b259f48ce82e5016e00241f683ea87e710cc31543ed8c560e0c057861d0b8214741d98669076b633c09040cf819e46aa12cd04504b20ed21edc4330c0618049ec88250bfe201c424425985ca156c8ce80b707b6180c2ed825887d708ccc6643e58cd2180a1edc62b00110f4e0cc823305a50f1e08b985486cf0e0c2964361aed60092160c46f09620bec160845e86b3143cbba40e981d2039c80143579a5e28ca1a8c14705db0bb4803904b201210642088e6d2446402a176c41d0816402cbcd90088107020c3a642e788a219ac17d426b9f4645cc15a9112840f418c0b490d2819f46c429590a680d72e5c2e18701061e0f941f38013256d00ce06780330e02424403581f780221252035d3d700d6081c2ac80cf002607dc457859500bd07de019806b019e1c04848860f03ee125212ace5108320222035c033019e1c04848806b0929094e53286290f6101ae01980cf0e024244033871103122e5c265984500d60b44ace826c80d701ac12996af30a9094e06780330e024244bae406b8066033c38090912eba00cc06787012122019c388922303124f5c10984cf09e22e5c6248207090e004c1298165152a0c3c30a833304aa01aa129c34707d9081e019889d0066) (q (ReplayFast.packedGroup 6 0xb5458f8629156102e69c6924507fa00741e59237017203e21b3c36d00110d3644e800886970e1c0aa43499ece102c14940e38466038a19bc6f30dea0d02127c24f23aa08cc0cc837b0dbe0b4219ac48127e90cb60048f4b0e250c661078f44836706cc01143178aca157c579406b80d60022188c31114f629ca188c62927fd0c26bb18a6a860b4acc12540b9a48a0ff4010802f01710bbe29b82a305dd0c0636d839880cb10ac20e84111e21008617d8021060210940328ea88603476c29590ac804310ac20e802085f70bbc215841d1e310bbe8f184251e550bae0cc82d085cf0b9c162c17305890b9e77d803302e50b960cc837a85b310ac22642d5982e2f8462881a517950b36a9680088597412cbcd918f083e464a151c2a32b9e29ba151c56505450b1621591a28587102c2128efa858306bc10940df81be2492156c4ff09f202ea151c55f14a109a615180090ab21c4436b82690e310a8e2ac8f7a84d309a4019829504d90a761c18a22852b24c413f893c84d3002426995710506135c13487110e025374498893c85071c640044269801209fc13441f783ee0022136c0090e221c042504269a6ce5372130c011202e2bfa12ed0910011012600480170b72612c024404d810e013212cd2450495094695b8524849f08ec188424b831609b211dc0d92511089e37a94a12a3108161ee925a840713e4937820283f3128c37a874a801300242dd418d8a0e06320f4c1f306590496092834a83bf10ccb6694571a59074659f92bf2b75041e0838810839b0f7428384e6819b4fd406691d48383131c0d780cf04d906e62098a85201105f61a08565293d05ce20c84111dfd059e0ad8ef90826465a0adc407083e3bea0abc229052a0092091c6dd0db2184424189b2823f08a41c0409d854250cc8e8847f06fa197400f809d023e066c052801d208d047e150943323a211fc32e815b130d0276150837906660df48e880c7013a615415692b68237535c08f816681c7066401240dfa9b26152060cef70182107c20980db231e16048c840c1a1963bdc464817526d6401205cc1e130a902de27485ec814339d42169030811b418c8d7817302e23bfc95d90d280cb3c942958f2a80af43cc878852b212d013604582d0809316cc918835e804f06640c595cb0ab20664013824b27465cea004c0090ba50116b39802480574ac458c402784760ab4168400bae6215640cc818b05a2092cae582ad14b90026013800b2bde06640c38707074a09641f8802b0b7e0024022967c8017009c033800b06de038a007c08520c9002e013804900161ccc1d483a704b2155c2ba804d001e019447c809f1d0607141b984210a4615d447c809f0aae1ccc2dc85090b224ccca97404d8aea17ec941400f804e012412c83a70752002c2ba8557255623e404f8e83184607140a08373018208e4686400b801e009c0048259009a155c02483a907e20dbc0b28057011a030405085af001502864dc80850116114c2d6408d89a61b5c36f910301bd002e1b7800b011a040c12e408d9c2e0f7c315405786de00cc2ab85b526ca23544dc9444801f009c0048259009a0e7c0f4855700920ea41d383f1005618c4033806500ae037c39b84f10cce0fb41b7808d041a4a0c00793a70906187431582cd10a6203c05083d50c36139c0e840a188a602845f982c52af50236013836f0016013402b87370aae0e7c12c85b508f217ac1f481a3024652bc70b404d804e00ac318800900ce0964026808d033208cc01283d3036a08ec04584f5088a53943c1408d87e218b421983830a3a14b40aa84a507c62124402883b101e264c19a84be809b09641f8802b0012189405c83830bfe15740904049ae6609641f8802b004e002403380490532013415f82bd073e046c046855b02fa055c05b819882af009c024804d2e660a6415e811b011a156c12c83f10056002405c823302ad05f62ad802b004e002412c83f10ab202e40cc8157848a138208dc049009a0afc01393eb00ad023639d8026809b00ac013800904b20134046811b03320dec36c87388237019c08d873f0e0a0f9430e411b87e2156c05cc5bf07060ecc22b8121064e10cc37e95c2816f0e0c22b815507c60f6a046c25907e200ac2df8049051e18dc4298631004e00241c183b308ae0484c6796f703d2128c2ff846b02a9013612c83f1005616fc0048667011a01340cc408d84b20fc401580490cce0a64b998631004e00241bd86d90e76077c046823304ae064c9d382c50586544407f836f051902362df804d8706013202fc2c52a2101361d983b508ad012612c83f1005616fc013800906fa0de40c381990db21cec022c7390ab6199c21a402b804e086c05b402780120e84015838f004e06640c383832ede0c12015c027033200ac25383eb024100ae02280270332061c10a825907e201241bc8325065613440158563016d00ae2df88431046222490e802a809301140138199030e085412c83f1051e0a8405b85bf040a215c42a88271116487422f82fb12761142015c2fb05ce115cb1e84b0804f011410a825907e20124013837d2af20dec14782a1064a02dc2df820510a6215444584d11086129c177857702425a8c2a24027808a00ac12c85571ed608540f9838f0092009c36b86db0dbe0dfca46828f06be055c1349338804f0114015808d04b2) (ReplayFast.packedGroup 6 0x33c80f8005210e16e42d8820d00b240c40b58f290432034c00e93930cf50166440826c800b00240b8800706da01bc5dc80cf02ea407c01480052a8a068c29b964f27260ec490540058012001c1b68175019e05c4037901f177e04541c780290b4a0164002812b0aca0112095c12b026616940fa8007211205ac795936513ea09e4a7d912922ae0f642cf40598b4a07d447b964f035e5e14964837b0032016436f86dd1cb200945e2856507c253ea002d033000a159492283d2819f00240b8800706da2efc0ba8bb900de00a40a380cf153604bc0bb81fb1fce16941aa80b9000905d6004800706da05c45dc806f0052155c0a380cf153604bc2d581fb1fcd05c6004800706da01bc08a8029072604840b882290aae1594a188a9c82e300240038171005201bc1c9836d022a04840a9850f071e05dc0cb855b0b4a50c48208a9d03463a4421281750979065e0a985b5211207d42b2807f153a01160cc804482ef3f2c3db85b482e30024003802900de0e4c1b681150242054c28780cf210e155c264411582aa0e4c5de40cf8052051caad850f206204c4097839305c101be03780ce81eb00241b694af1f960d82067c009000e051c067802906da1c8c07a937b055e3c3c9f38537050201e413f82790432034c00e83fd022a05c480d840b204505c601481311bce04ba08acfd120ae3d84826905320ee04c410e83e1048503d60048007028e00a4067850f06da4054098812f1546054c8368083295e0594bb5856502ad01be00480070052033c287836d0aae045403780f51f96169483690db02de068c78540f5801201bc0038029019e143c08a855706da16d48e687b7041a41b407a91c1248a47240b886df01f215942958121215606bc0d8901502d60ddc1c28f0b164a0a049b782ce82e3002407a91c1000e1c3c0d08429065e120c8e7816d1e1605ac21290152fb246ea0b6c007050201e49b7917b1f5a067c88c40f5881610648dd93651e1501be00480070052033c28781150e1e155c1b68723055e3c3c3dc80f50b6a4c7c105806f05fa05b4214948d2d6200dc0c381992ede0d020b6c0090e46001c1b68f0f00521b7c19283731d9e00942018037178e1a341a040f59e1e0abc2ab81f30b4a3fec07a81e311c904560048557000e0db439191cb0b6222fc07a86d90e2103d67878c78819f0024003802906da2ef45fd8153120a1c8c1a585031542020c2ab855b0aca16d40da940b041a41b4787806f06ca422c82b86bb0d4e301a04acbfb2d262542046d44304660664127957c8087044c0c74035832e0f846af4007800e46bc01a8415234500d601a80431f5e3bfa021c035000e46bc211904b233500d60048717000f001c01a900b0086023404a835507a2100c10491a2812b02548cd808d0086001c2128eff13ea0cb41ab4095811a010c00493651dfe06840039583058a36041e080951f4651fc0df81b1019d025600488a105520fa49d8801105e20a32046c043011a0f4404a95450aae4e848d181a302e5025602183d1012a466c02180352016001c104904b234502560218035201602544eb83d1054902560048043000e00441ab408d8a3e010e16680432346001c014808d07ee0a72046c007143500d60048035011a54b4021408d8012593ca9684010069010e00492450a36001c9d09413295a46c201ad1a3081621f48cd4007800e3bfc01a9245058900d6004803521a6010c00382e3011a3a1404a851b0b4a110c067c0cf05a5025601a90d30086001c171808d1d0a147c10994e5098e07040d783cd05a1010e01a90d30f6e24dc0044035800e3bfc0bd8175195e46bc80592cf022a281c9809245280a4e5c06780db01e6593c1fe40078012001c07a82072016012c01a80430a3660cc0a381170aae03da021c00900f23e8c01a800701ea081c805851f099e466c02184c7099a012c9dd91731102038406580c7133e418c03190d32b06161420591b12346100c23d92450e0204040d0824b08a646ac067809508d20dcc3af85a1232503d60048937305d00d6004800721a646bc0b8817720c6402caa4935c800f002449b800901fe001c3db88810432034c831900b003a466c0b691af0a36102c8d183d10801001e03c80ff000e00d410c400780123e8cc1d906300c660c40f2919303ce46c4a7280ff2efa3d1c85381cb042606840d38261000e09cc13b911322e603d413587bf033e0b7c3c980930ebe46cc8b386a30b161a7c3058d410c0d0986c1d9063306207948c994e501fe5df47a390a702264d948cd826126de444a130c33d0b3e0ee41dd83fd234509662478d3c8477036c06580dd08ee0c120f8d39504b1002e00580d682a300cc136405f8ab2062c0cc862505a208ec20d847d2696017a024c38702a201245f08be5001204840148017004613fc0fe848f15d620d44188787113a00240908029002e008c27f8bb902a6118420c818282a301240f8411986aa079c1af4049801204641b4851b0aaa0dbc130984b1cae4f1c024818b02a2134a130c26100110dbe004851b0aaa16e432480ff09410da608c8023123e0da41b784892d110dbe1b7802286d30024011802903fa084c391849504ca434c1b682d50c462aaa08cc0090232008c48f872306d229a4244836f896e13cc33392351ef50da60048023005207f4109849504ca434c1b68387071a))) (q (ReplayFast.packedGroup 6 0x433c0b481a9039e272c1ee93aa81031ef41fb8f6902410196141802d00620d4202dc283005a00c40a3801705da00d6485812f0726213c170849102a900c6018827304ee0a0c016827d04e600c401a828304d616bc016805b03ba019202dc03100b6010c36c839f06f2178c040406584ee155c00b82af10de0e7c4c08d16806b21f4141403184ee0a0c1398557005a00c41448043140e1b5401a80dd00ca3abcbc295a11bad037656f85e880cb0a0c06e919708323be201ac2830512281c2d18557005a0e049af856300ca00d41ab4289af364e84aa24035850600b400b84e5006a262a06ec02d06ad019670b905d232e467c271834114a6186c52c403184e60a0c2d7800704ee005c03280311e1e100a018c2830b5e001c10682770086019436c84010806124c01880dd1a2e0a241cf83790c1a0b241534273850609dc7d780790aae00b452a85af041a001c20e827284ef0a0c01683d084e701c4208823e84db2c8409a8b5e808f487c23a801d2c9e011c0e4426b850600b41e8944484c315040aa425f892a001a127c3831795091e12182db091e377c1c98c98848733ec2478ce4847f465c0698efa840f469c8d48727232107ce011848f188507be15793fa83db49149d080f883d7070493d41e98682514c16d41e581b661520f0c0612b0d077612388e283ab012454e41cb84b21afa0e0c55d0aca1afa0dfc4810dbe10a20ddc15507c20f74655400983aa002200bc017001100460088008836b07b400441a7889e00220d1c1a7001104ee09d8008832f0efc004418f9ea60022072c0e50011062645c800882f72c0c004415982b200220bcc189001105c65368008829f053c004416b943e00220b2d4130011058e4908008827b1f5c0044113860e0022082cb97001103b6b60800881d353d400440e1ac22002205ad4f900110286ac1800880eb553c0044073a6ce0022037c711001101a6387800880c31c0400440438e260022016c51b0011003614b8d948007361c2af8d7880030004004800d2046000c003836d1cea0284212851f203607c41e09395271a2e8481996c101b6539403982a2801b0fd4000800c800700b4000c00704f23fe413f8ff5043a000480182dd00f2000c07482b5249a40d401d98b7159e17bca7390228077010415a87a925b21e843e0823f0c524b1a016c009002e0004801800706da39d403080ed001a109480d904b07824e549c685ef174240cc7879035202a1a9c2384001800e0a040508009000e000482482811cea04f421283e920350006004800704ea3fe413d8ff500761d543d395eb206a01a410e82811cea0db4021816502c63f2c9bd81cb005a40cc80a94f900020ba403784690ede1c3c09e80b5205217bc32385d48087002400382751ff209ec7fa803b0eaa1e9caf59035043a0a041b68fd104be405498b80430a6e04149fd40438012001c01d87551fa209d47fc827b1fea08743d3825f202a40cc02180751fb60dd41b98fff273617bc2fb84b5204501d67e8903303ba1e2c3bd8113165e063c2ae988a808700240ee800704ea3fe413d8ff5043a00ec3aa87a704be40543c5836d17260a8c0f580431fb500ee0048069000e0a0473a827b1fea00ec1b6842500ea003480d938d01b65394039c1650a6d01a6003801304ea3fe413d8ff5043a0a0473a80e101d63f9c03494e52efa4fec7a38fd1202a3f6c03992f2827b00340048e75000e04f480180ed0e1e1094922901b2052412c6a780af0c1604ec13888ab206a3fd47ff86a7299901be81880070f6e3f2c9bd8fe700de40cc2db90150b1a284209ec009000e04f4380816b050239d42128d4f203505ae13a8006827b001c1408e75001a1094825901a8237002413f8472821f002413a827b077d018e004800706da00960048059004a04540319793021e2ee4090856109e6128c2c98667106620d4406881b09725fe427583f50676210c2fc8bdd29ea0f845ed410f80125e4c02c8025022a018c1c98bbf0ac213cc25185930cce20cc41a880d103612e4bfc83f507ee0f845e394f51789018e2858028804b046c012817100b24054836802900c6043c2c4800702d605a478590db26ca09fc13c8213306246ec88c91430342079c0f0821d027a4734855878f0abe0d4a08dc72329ae0ccc0b14025800e0094391834f03de046a0bac19906fd009602c8171004a05e40ba8187071e0664bb78bfa82eb1624014817b29ca05d40cc417b80520dd4003853702f6080403c827f05020b3c58f896302d21faa0bdc50b030e166c41988212a160662012c02502f3556c0b880590b1200a4109817902f62a740fe81311fcd05ee02c955b0052142c0b88589154e51247f38f9d018a3dec418808f081e484cb51835a82f300241b68006804b05c402c85890e4600a40bc8175046605eca71802482f708cc2c486df2e7105d62c487230abe07a40ba41798012001c1b68f0e82eb40cc844816902d643cc8a08f2a82e300a400480a3025201642c48723000e593c0a3851506da04cc1578f0f046606643dc93fb0f065c1428b81bb0369028e02c80290a2a0024003836d028e0164094813304665e14b2785890e461ee4964819906f61e0c36f80a2826749fc5de8115172104ae0cc837c819f14642cd4069820a01a2037c17b02f23f9a02cc023000b00240ba800706da01bc01481150a1e) (q (ReplayFast.packedGroup 6 0x1994bd292830d024bd435d846504ea01740ae408b800e01cc03080270b4a16bc2d5809f010e0834105825d0b961a2c084860f04f2099c92292830cae0f4c1fd8021024a112a043c0870116267c018409f80c2009c12e80a707d1009e03994e500c2147c2ac9631004e027c07780b505824aec07040b582f6136204fc51f0ab253946b281e703460c349fa9245037e0baa013c0730a3e156401394e52e0e131404f81e727ea0baa04fc07329ca147c26280272e0e029c46a9387099e04ac2ac81a100c203e409b815902d6119c05a92d1013e5c541b98375042e0b3a09bc00729ca5df4b189365271a029cb5788d5270e018434e892311d2184c457821704ea015409d813702b7000c314800c8277070409bcce9026e3ef48c4819f23f104de20884191e5504ae97c807281df0c4c03c80e1807e0c32061d2c10041009e03994e50a3e15642b480e102b204ac061802681c307d403984f129ca147c15c85590ad2172c03087b9004e03840c382c1036205ec26c938d0c1e199c30b96fa81c3001c039851f27d653949a5836703de15640bc80ef0b960dec1be86df0c86572c0709237007d04ae0b593f52169029e05780a7002e063c96840a7800e004403980ef0b86018409b85a50b5604ec05383550172248a053c00700e60d9c030813704ba039408d810f0276004407785ab02ee02bc2e184f103ea082c10680a7263205c413388ab167e5f640e883af02560f546c181871cce3fbc0ad818516da2dd45b996ff16f1029e003811b021e02bc1b38061003a593c053973b030e06640b38b3f032e0f549c488ab2c4e199c7338fef02b605cc0c2d275086652720b9cb6d167a2de20b3c007023602bc2e1806104e2178c0f08611248a199c07d802905660b1c1ee927508662eb207dd4c702ce03ec0aa4167894a044409a8bf9167a2fa2088c4bb102a1e24088415b96722dac5b08b5f04da080a09bc007015e084c09d80d6822300042158184821301842e5959e8183061c319819881431a4c24080ec812b005c06680b480cb11e4076405b82424ab4c139524808707040064007869a001a01fd245271a00c601082d2800f25fc166803f00860934008803100ca016c050800726060252050c03f008609340088493080627ac145400782e6001c0ad82c5047d016e03282830062147c01f8043049a004406480cb180a100c02d800705ce059a032c031008600fc05080111f5e4dbc0818d6b055e510c00380650822081a021c03f0182179c36a8042818300fc74c80310cc63ce204ac05b180901b605796fa807f0b34060803f0682188c549403f806200fc0608095059a0cdc036840500da0a0c278856102120eac1fb92712ff20f8440e8c93111a59b2084c28309e204246e38c91091e1882084c28309e20f84a2a838303e501b614184f100da04241218cef07c25152084c56107560fdc0888cf280db3394671806d18b9030604a82cd007e0a0c19b8031018213c40848121026e069c6728ce3036e31720d3c1bb0ac25154938848707120fdc2078b54826f0a0c278802317ba2f6c2b083f702230f849384109812a0b3401f8337006204241f08383004604445df8393031a0476b868387070208cc5514111850613c42b0945524e2121c1c283f7081e2cb2084d7b1012a0b3401f8283066e00c42788383004630dc60883f70ac259b497397f8817708cc1c040958062030401f80bb021202548848154812b05541c98127012a121c2079120821300fc060803101760b3414184f1171a09841d593bc81bb31ec09a8bc68183030401493ad018200a4166861f05390306141803f0e460b3401880c129ca07bc20180dd02120fbc95d8a068213001c14194e50806084c3918d652efa06e4084869f02224d9420e91108223457444d87271e090426201804300fa1b5c190986b07aa034c0b9823e81bb00c4b1840c1859a03047d781092972488c06e811108164332088c0c1021252e401f87230062488c0af91d500f204447ac8fcd20ce06a443483168223030408494b9059a05a417640dda0be03748674109859a03047d7800708221074141905f232e433c26780dd82d24022060c283007e1c8c1668eaf07de385c06e8007140e107c9d0840329ce3c0c7828f0f0e4e030206ec2831d5e0fbc70b82cd2f360b0a01fc0a1007d019635f849504b2001a01fc03f0706019401f82cd00622f3c01486bf0402306c1fb815320be40e4a72840280cb00fc08e803f059a516c01f82cd06820e0c033803105062f1c5b881f302a640e40d38006807f04840328a2b00ce00c401f408180ce1252036c4a3050613c42de83e10c36496c5f096dd10150196018806518ba31a40338c65091e097a032c2cd00620a0c0a9806500ce147c0b2905f07ee2f74121838b000e0bd4566406582a633fc6768be519ee0c9c1c585bd15aa0a1411982d702aa062c1fb81ed20bd016e0848322807f1254518800680730e2c1c18ab4806309dc02d801700623ebc2018f0f05963bda018c283005a00c4032801700b6162401f808100da04441048efb232200e415793e7219e15ac09b834a80db0a0c0168031028e005c036889b055e4f9a040c03f00ca016c0188283005a005c82f905b04120abc9f3806c807f0a0c016803100ca016c0408031050600b400b858920be01e403891911f3e0abc01f93e7047e) (ReplayFast.packedGroup 6 0x4914825840129ce4e8420183330656008406d8f0f30aa0ddc78385591b1a035cc6682fb0382017403e800d00060f7c24590e280fb07040b3402b809a003c024809f061a133c01591d511520a8c11b80f902222be2015c04d00d20d349bc80a7009a027c18684cf009208dc265920b00d2017c007803107ce45945c2807d11520c24015973114b901f6026805f0226297403e40a780be0d34026806926f2027c18684cf009208dc188409f892a017e83a805f29621c7cb05405f8092027c02f80332415017e83a801100bd027e83a8011009239f402fc8eb0c3e2992026c26900620544269400f801e092c005823100be0134045c08b06ba11142048494811700c426c81f7308a10240c4404d80be003c125948301e60674005803104620134024830d1152482c2508069099e501402d88eb046e0fdc04f80a70116019c51840a780023c740568fb8813f0f0c018805504a25c1a045c4a1001e092ca4180492416002cc1280f3280a0c342678237115260a411889cf14620e341c081fe80bf003c12594830016012411d82ab0562482c949805e801f002c024800f090208ec12284852416016cc1288eb07ee03148fa842b1e45003e005800f03361614033807500fb4e840248f332416017e3d8802b8c4623aa007c2310326002c01882d1001e02f41be86451d99003e118803105a2520c005804900ce0d3403a8fcb001e3ccc905830d03fe133c0ac8138801f3dac766400b8462012401893eb01c6002c0cc805f038a00ac12b8245001d01260188027009201f42ac808b005a539417a8403061a133c04f80e30332538a04fc07d011600b43b9803129ca01a49f585590092009c1e6809f069a119c06a814f050e086c32d814c813f01f4045802d05ea012401394e508060f344549075038205f4311800c811701f42ac8031011501f6018807d013e022e269808b09a9027e016821280fb155410940498346012438f85590462090404f404981fe00c495d80d309b100c636b86df020a097403784c7098600c401382130a1a5ce417a8191174d00c636b806f098609740c5810502da4754024807d00620aec0fb8e7d14ca094c02d861f0702070447581ff2f7a029c0b1823d02e72a9c0ea403180fa01240c586d704ba05b48ea806f098612b408286df061a491421481e5006101f6024818b0dae09740b691d500de130c263810520ea0bd499882ef03960bec2af805d0382122c6be40498dae01bc26184c700f2072403e838b009101f636b817301de5ef406c80db01ce061403e86db020a02d42f48290830b1b5c0b9817b84ba5d720b9c6d700de01e426388691eb605b436f8171869a52320b6c6d700de131c08286db00ce05c40b68079016a03bc2f4861502e621a47ad817786920a42032c39d00c905ce36f81b507520dea0b8c6d70dbe0594050842882db1b5c033825d020a05ae24a830c82cf0ec40904163a23e3b24206912480f701ecb66415d899e056601982368277062c11892450276092a09ed0f3083a439209dc481248a06b209bd0ed08164392092c555005a16e2078c2010d665122062c0f1018a0d34337824f069a03143339235166d031606280f1824a19bc5f080110c3e2f6a062c3850cce19bc338812507260ce4391808f018a04dc91a865d018a249ca1982a11296078c36e910f2a460bcc0784137908e004432c8409073e4facb6497410466008c59183e30319049630f8389024904ae112943312960a845c986dd12250496338866f0cce0e0c0928cf3246a2d4a092c0111a022c145ac411b8a1606ca02ec05d1a31001e14a80068233046c003410f821e001a07ac0f5000d04461088006821324f400340f9a6f6001a077c279000d01a6034800681cf0a0400340c384ea001a05cc27b000d02d613f8006814f09c4003409f842604640b1408b80664aec01384a0810f0184a01405d8abe44ba013c0a700c2009c109825d07d2001c039802704264d5c1aa85ab0b4a02e43ed830d04f24b7407f89b328c9009e00380a700e601842f78027002e09742d7809f0116158c207805d00f204f413c828104fe48dc167801d16561b6c04392451e3e184a043c0070ac601e42d581c7050209fc1678375030e09e42d7840f0b4a021c106836702ee005c0d084f103ea03e414c928308ba03bc24180fb018602d4073841d08163d0207dc0fb083a102c8e040fba37610448dc40ef800e09fc140827900f213c407780fb083a3e9c88b91bf033e45da07dc16d239d03be05a835701ce0f741ef93b281cf001c0dd836718da31c4430820f07c23454687829b18d502d600383670186039c63887f103b6377424591811f62452405a911c81cf001c1b38629046a039c1c9815517c2129409a811081cf326c63e8da118e9030e003836701cd0176003808b00e6018401385a50b5e16ac04f808704160d9c0bb8017014e13c40fa830d248a00c40c381af036208e40ca80c301de0fec1168a3f00b903be00380611e0e0c349228367002e0f4c207825d263e3e8413382990606199c07d80e7942618a454b40c39e1e0dcc21440b581ce163a045c007013e009c10580730b5e018400b83670116491418696bd04f2184c30a89b30601022e04f8073004e16ac2d785a507a6022c06192370041022e0038027073e022c03980610b4a16bc2d5809f010e029c0d781b1032a)))) (q (q (ReplayFast.packedGroup 6 0x2d403c80490112102c20890e28067000c07789b28043008400580b500f204247bd402f8006018403784cb0e3e577c118825d006d0086118803300064914030806f099600b4009800d00160974024802f004203b4a02826f05dd00f6001806100de132c118802d00260034005825d0092039c1869245005e00cc0768021280a615417780191462631c17d803ba98e0172019c00300c2097419a402f8006004c030806f09960c349228231001609745d08483005e4fd4c2a8020805b004c005800300c201bc12e801100ce05e4016871f04620adc35e86b523aa0fb4073868100420c34214833330a900b6009802d00220034005800300c2012401884d907025abc9c388d5006600ec35d86810d0611ec47c810b009e03bc288403b800605e400586af0186184c76780df03e100ce001806100260044018800d09b25abc0b0817900ce002c12e80490d7a1ad4073868108f61614b838237295a22a2016c00b00060184037802d09960e04a9d402d80f20214009800d001600c426c830d0e3e1af435a932509060c7a009c00b00060184037825d03ee00b403380330e3e0adc9e4803b0026384c07e8497271e5bac23c82bd11d20d346ac403b805a0034001806104ba00c408180e70155004e001806104ba00cc037802d00ce05e429a81f70e3e47b4096824b090e002c278803100260fd490f8475068e54ac35b8667007a00ec53297950c9a36dc6bc8dd31b6500f60058a688077002c1ef81df1189004e001806104ba00cc9e4806f005a019c0bc853503ee0adc38f91ed025a092c00584f1009239f402d8a65001e13f4009834d094e16fcb5e803b030e61540f58019104620944108de516b62154b52828f2a2a31ba01dc067291a370c21d908c806700b4001806104ba019c8f68179025a092c00681f7001601bc024803109b20aec1c0922318925abcc2a81611fba0574115402d8006018412e8494801b002c001806100de097426684cf001a5944025802d061a00cc01d83c7007a47b4045824a807b000c030806f099e002c0069651009600b4186825d010100ee005800300c201bc00696510096133c016817b061900ce005800300c201bc00696510096133c016830d01b60f1c11d402d801a002c1ae924507fa4e4c12580db078d003e005800300c209740b9400d8006018403784cd04ba00c40078333075a172c1c88381092a00b40658881001900b6018800300c2003c19983ad0b960e44005806f099a09741c0849506fe064c15f85c3099e11ec18680ef009a00ae005800300c20974129400f8006018403784cd0016133c12e81430096003c23d830d092a064c001806100620e04356865911d20e42007c00b000601840a1804b06ba097406d800d243e08ec032847911d205c2006c00300160184037835d099e0974186924501424e4c010813a801701242ac800b038604fc015400b8ab2000c030806f04ba003406d95e32e620bd4005804900620654007812306e603bc04a80cd005661ac0e4805506d60fec454815d054500ae001806100de003c006812301de0cc412e82f50282133c26e83fb06190036001806104ba002c006802b032a06440078373012900ae006800300c2097417a800b27d61564037804903861e0c0e280f7099e0c3401f93f5018e0ea429d9542801b000c030825d05ea002c2ac806f0092475400681c30f0603dc26780e0801b000c030825d0016475417a8031030e50140ca800f06560dcc1bb802b30d60144016803305f6000c030825d05ea0c34922800b20ea01240e0805d001a20b43f8848b02de1aa2019c00300c2097400591d520ea046401980378382056a019c00300c2097407380b5059e035c31880ef05ea41d42f7804900662d9420e91bd23060bdc7da4033a2e2462c894885d22ad00b6001806104ba002c8ea907505ea0a8c0148a31239a2844a2983a08057000c030806f032a003c36e940504ba002c8ea82f500924e34267861501de08dc15188a8801f000c030806f04ba5cc42ac804900620404267943d0689000e0248003005a049401880330295000e01580032732039c00780370086000c05a80790056100c024803d217243148748f7701de00ea01ec003016a01e40158403009210447b990b721863cec02082b50d5603bc85e825b05ba087401e8097249a430487383d721dd010e001802b0806010c077804d816a01e4024804d217243148748f77007742fc16e821d00763dfa026c0b500f20124213841d08223dcc86f90eb216e430c02082b5099e1aac077829301260b7485e4043801e00de47586230c3e1ec40088a648057003c00180490062032c06d936f0432034c44080791f5e02dc00c815f01ce61540558176801f000c007904b2446002c83a93eb0ab2012403c80d3039254441a680ef018e032c267935d030e4fd403a8d6b055e0264015895d006e070402e848b0019003eb98800b0062156400184d330d601a40a4804b01ee045c06380cb27ea003c04a814f06e61492007c0310ab2134c0018149018e002c06593f530d6012c07b818701de0d347d794b920ea35ac157800f12ba03ec015c24703d1003e00180310ab2134c073986b29723ebc0a480c70016032c9fa90751ad6003c1a682af01de05f403e8090801f002c83a8049026e38a402140038092003c02f804d00d200ac28681652f36) (q (ReplayFast.packedGroup 6 0x526a007cbcb179e000c011848f092a0092005c01b001e002c1a68bbe801f001c1a68bce8017000c005834d1779002e0018001001e023c2b1800a801f1bd4007948f069a2f2a007c4f9000204c4443880d001e0d345dd961d26be2f12007c205153d002e1a6812e8003000c003800b00260d3400f808f0002003c00e9793005a2f2c5de8bbf2e5a523a016c00300020d3400580070026007c047800f003a5e4c0168c072ab62fec335948f110e222442887d124f21b1c19286350c6e2f9c219828f02e900b6000834d0016001c009801f011e003c00e9793005a13e40a995191016484c3e688170e560cfc68486672b02580a016c001069a002c0038013003e023c007801d2f26305ca478887101a0d645f4401d98a22f3c60d800302a6302c25184f90dfa5464adf8811101620541cf88550f9a205c3c4866324f20cfc68484eb02fe060461f832908da074c075861b0ae202fc33691fc801f023c01b800f179e2f9460d84f90946054c25d881507625b0a007c0372f2600ac0078bb902422f4427c8203094608a4c66801d17b5003e3358037071e0e4c0198bbf044e5bfc7d2855b001b08cc02240018016001c00f834d001a003cadf800100572f2c1c98be08003000c003800b003e023c011800d001e00ac10981472b7e19ac7f6848f1d4e0002007c023069a00dc285838f011e003c016930f005e314201bc003022a302a017c34d071e00b4047800f0046123c0174033a9aa2fe2017c0030046166c09988331c92302a016c00305ca1b7c04680e2801f000c01181f504022f845f2802d00ee003c1728333240900b60118b7d17a100361a68007005a07bc0de80030016008c003800d04ca593c03197d918162f945fc820107ba438a016c0030016001c017964f04ca00b400180230a2a033c1008be5092a028a016c00300e25f6401640318d4e1a94078402f80160036132800c805b1254783402b840207f454e401f8006004c32e8007003e0d34005802b062a030c05c831b2a46118c095821f0dbe1b741998f37016648147d0939d24ca066c0ab849b04ca0002015c013054219741a680071e6200b42b1802a805b004c11280b51e62014c150865d000e007c01681e3147e0bfc1e183c902d500b679882a10cba0d34015c09d055e1bc2010c0030631004e42380130c525b2200cc34d1772054c0904013800e5bec005884700260064245809a8033000c003800b108e0d3400980190b120164015808f00060084607402b8006001c32d85c501ca150c8834021870a2c74592972d2d4500660018023114e123ca248833106220349098385163a2c8c59a96a32bea1302009c0030016001c4238be50026008c247849500c5004e001800b000e2f940aa8b1f069a2ee442385890242080c3118bdd01ca196c5e8808f09160f741c693fd00b22a741c787430332370a005c34d0006004c1c1801902421bd40aa84f90946002c6328b370072158c631935f18aa317c00ec3e3016100661c180130016006400e834d18ca0d3401c802100560e3c17286dd310a18a462f402b80060554a4a81208043000c0aa850b24fe123462a401d8016006e1a68b3680330e0c005834d18b9004e1c1800b000e0d34634400b8006001c193838302aa002c4b2812102a61bf425184f930421e143e7881902fe060493c81ab09d613b40e980eb05d211b42be87dd0735002e005880b00060e0c0aa95190241002e00186f70706055419387cd102e002c09081f902a649e40d584a3304213ac1cb8395044613b43c285670bfa05fc0c080eb0ae1003e0cc82330389003624a80008017000c1c1850f02a9002609a8126800f000c03a80170a3d000e024800300c20974005800d0026031c06d800700120ff4214801d02225d74052800f003206d401585371eda00a41c189c68033003c009800d0006036c004938d0016018412e975d02be11ec00391d5005e0bea007c00300c2004c06d800904ba00349c6975d0016057c0248067081e475400d813d0032003a00dc013018e003400180db00124e3400583fd003a0294030825d2eba10a4088815f248a001c01d82a28013004c06d80d90006002400d80c3010e26cc644401b800e004c06d800b00060184037825d009200c403381792eba0c3490584cb2e0e016c0d6824b038222a2004c01b0042000c0bc8011000e004c063800b00c2097402480312eba02a4186920b0012105c0ff94a704a9008600980c70006018412e86612dd5006e00380130016000c030806f04ba012477a830d2416132c00d98cd04a5006e00380490006018412e80131dea482c007800b00330e240ff40078026036c06380d9001a002c001806104ba00c407380d30432136400d801d0156001c07783fd010e26cc46e94d88027003400180610062006426c8021271a0f0406880131a9e0f9c95b83f88027000c0308031001a006426c8021271a032c069800b283207c49ca9245005a004c12e80492d5e6154015825300ad00ae006800b0006018412e8049049210ac72740218062003400c84d9005a004c02480332d5e2354010802b241500ce03580028043000c0308031009e00cc1a24019805a004c005800300c201bc12e804900621c7c11884cb2bbe00f4010830d00f202d40848033061e17342e785cb05f2037c00c821901920a9c0158037028a2d943544037861a) (ReplayFast.packedGroup 5 0x6945de853f070a199c91a8b1c8013000c0338c0b09ce607405d8ab2800b0004001802902aa143c004834d17720014011801717ca002c5ed81210032116c54e81470262080c11480f507d23f3a004c0030016562c5ed40058006002c5ed815507c200142448bd0800b000c0aa80290a1600140058bdb0002043454e861f17ba05e400a40058002000c0aa8029000a008c285800900ce48d45f2866709e60482006c55f2e7d0016001800b17b6002400b8be5000a000430f8bdd00e616a41c0400b80220002004c487081e00060008029070600240008a27001602bc217400b8002399a004c001005200241c186291441002654b80018006002c00480008017002c0008007003a0d34001801300460e3c0948035006e0b5400f800d18360e4c090400d8046128c0068be50ac2123c1ff400d80460804007829f29ca4d2c006401f979e2ee45df820103ae0304047837d05425c5a00ec00300160004003834d006a155c80f801d1796000c5dc81290c4618a406e8bc5004e0464057810f2a2e2c7200ec007003e314400e8003000e007c60d8c510672002c00080350aae0e7c01b8129004e072403b8b6f0ab6551431480fd008e30fc24c847901d1007e001800700160ce400080350aae00dc094802b072604843118bdd004e4fa403b40138006046c1568bfa801f080414f80768017000c0058007000204a400d8013003e054c00789d718a2020c2b28076801f000c00f800f0036004c003800102520094605890b094600b4001855718162f941c28b350ac6070c0478bf92ac2061c1ee807a805b000c485812900ed0096001800b003e054c007801b0026000409480830aca08a407a862300ee556c3de813105c200943148ae4804b000c0948119015e043c735830b13c5007e001800f0036004c0008129182e2fec0988aa30c46007ca028d9a803f0d04090862918220464057810f1cd60c2c592401b8006143c2818bfa8027002c01380070026006c00ec623188d006e00180070016003c01380130002006caff80c52b22158c131401b80061bdc01381f50e56221c444880d0f0e188c601834102a60d0c92d840d0305004e6288c43182e03141fb8153045e53c2007c00300160ce40038023114e003c01381ef0d3e5da416a8003091e00948e7803117c9003e00188a700460004003800f040205545f280130241003e000800f0006275c31186290f7a2b940578f7a801f000c45380230016001c0008129001e123c314859b1062484c00d862317ba311c018963c8037001c011848f0b3620c4909801b00da30fa00dc0232f9201da007c33905a9002e003800b069a003a009d87702d2))) (q (ReplayFast.packedGroup 4 0x32ca006c003001e001c0aa83e1002205e479c80050716000c0aa83e1002205e400680bb15aa004eba88120801b000c0aa8507039a204440396cd001a3412008c00302aa002467f97510681003e007800719ed003e510800119565b24001800919de05e467881550a1e001409a800f07162b2a007c0030cc2055405d8433250a0e7c67140098c3e000c005800f0012143c2818d44801f001400593ac8013000c0028127000a00241c181210df6128c0a983f730425432004c34d0016187c110400580060014000801100ce00a400980231d7600540078c3f07c22fe424494491066203400496fa801f004c0078000802b000c00a80050052004c01182011d760d34000806718162ef408a86f7070a5264591855f0175005600180050052004c01182011d76556c00a8017084a1074067401784021304b63880d05b10056001955b000a00a400980231d760004033834d121604bc0988035070a1bdc543840f246a121c33381d92891004e0098f7b002600a400d80010022116cb644013800208540018029069a000403380052ab6004c5e78c1b156607ec03f4013800a4fcc00180012ab6004401092350cce00a4835880b2426409c08f400f80060014014802304020d34bc9800f177e2fec1c9850b2932157c08e400f800600140148023069a) (q (ReplayFast.packedGroup 2 0x1984002831d109e051c1b1901c801b003c22d80098006055400484f10a1e01cc5114007801200040038487002212240068cac80230024672800d82f2103c79c40078006003c0aa83e1001200140038ce5195201cc0bc84f119ce3ce41c58ac90176041c27340078006003c0aa83e1000e003400181550026) (ReplayFast.packedGroup 0 0xb000a0e0c003800100060fa4007815507c200240068f7b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39819 : (runProg 6 (evenMask 217) (s39819,get4 s39819 0) p39819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7118 u28 28),(R u1 Z4 1)⟩,⟨Z777,(R (R Z4792 u76 76) u90 90),Z777,Z777⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5376 u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2651,Z6058,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,Z7275,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4899 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2021 71),(R Z5475 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z6751,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4272 u90 90) u102 102),Z7505,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2250 36),(R Z5647 u96 96),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4566,Z7707,(R Z570 u28 28)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5282 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2450 u107 107),(R Z5803 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3427,Z6955,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7152,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z4832 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5392 u90 90),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2671 52),Z6386,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z290,(R Z3990 u76 76),Z7340,Z290⟩,⟨(R u93 Z1058 93),(R Z4942 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨Z2877,Z6768,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z428 65),(R Z4300 u90 90),Z7545,(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),(R (R Z5197 u90 90) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5724 u102 102) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6866,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,Z4647,(R Z7747 u28 28),Z652⟩,⟨(R u93 Z1590 93),Z5299,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2484,Z5824,Z2484,Z2484⟩,⟨Z3489,(R Z6995 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7197,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R Z4861 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1914,(R Z5408 u90 90),Z1914,Z1914⟩,⟨Z2748,Z6634,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z317 7),(R Z4059 u90 90),Z7427,(R u7 Z317 7)⟩,⟨Z1108,(R (R Z4980 u96 96) u102 102),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5614 u96 96),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4359,Z7598,Z484⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z5753 u107 107),Z2336,Z2336⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨(R Z699 u94 94),(R Z4734 u76 76),Z7777,(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5319 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z5851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7024,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R Z7251 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z4878 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1984 7),(R Z5438 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),Z6730,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,Z4232,Z7462,Z334⟩,⟨(R u7 Z1139 7),(R Z5012 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5631 u96 96),Z2198,Z2198⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6819 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4463 u96 96),Z7636,(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,(R (R Z5259 u102 102) u107 107),Z1388,Z1388⟩,⟨Z2407,Z5780,Z2407,Z2407⟩,⟨Z3373,Z6912,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4773 u76 76) u102 102),Z7808,(R u71 Z733 71)⟩,⟨(R u36 Z1726 36),(R (R Z5349 u90 90) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2596,Z5868,Z2596,Z2596⟩,⟨Z3615,Z7074,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7130 u28 28),(R u1 Z12 1)⟩,⟨Z783,(R (R Z4796 u76 76) u90 90),Z783,Z783⟩,⟨(R u36 Z1820 36),(R Z5380 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2657,Z6082,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,Z7284,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4924 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u36 Z2041 36),Z5488,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2862,Z6755,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z370 71),(R Z4283 u90 90),Z7514,(R u71 Z370 71)⟩,⟨Z1186,Z5041,Z1186,Z1186⟩,⟨Z2254,(R Z5651 u96 96),Z2254,Z2254⟩,⟨(R u121 Z3059 121),Z6849,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4602 u107 107),Z7715,(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5286,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R Z5807 u107 107),Z2454,Z2454⟩,⟨Z3439,Z6975,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,Z7158,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R Z4836 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1836 36),(R Z5396 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6446,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4012 u76 76),(R Z7358 u28 28),(R Z297 u102 102)⟩,⟨Z1076,(R Z4946 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R (R Z5601 u96 96) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z6774,Z2888,Z2888⟩⟩,⟨⟨Z440,(R Z4306 u90 90),Z7558,Z440⟩,⟨(R u57 Z1250 57),(R Z5201 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z5737 u102 102),Z2295,Z2295⟩,⟨(R (R Z3232 u61 61) u64 64),Z6874,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4666,(R Z7753 u28 28),Z663⟩,⟨(R u93 Z1595 93),Z5303,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2491,Z5831,Z2491,Z2491⟩,⟨Z3500,Z7002,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,Z7204,(R u65 Z62 65)⟩,⟨Z897,(R Z4865 u76 76),Z897,Z897⟩,⟨(R Z1922 u102 102),(R Z5412 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2758,Z6713,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4072 u96 96),Z7443,(R u71 Z321 71)⟩,⟨Z1115,(R Z4984 u96 96),Z1115,Z1115⟩,⟨Z2171,(R (R Z5618 u96 96) u107 107),Z2171,Z2171⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4432 u96 96),Z7607,(R (R Z490 u76 76) u90 90)⟩,⟨Z1368,(R (R Z5236 u96 96) u102 102),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R Z5758 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4740 u76 76) u102 102),Z7782,(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5323 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7038,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R Z7256 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R Z4885 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1992 7),(R Z5442 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z6735,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),Z4240,Z7469,(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5017,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5635 u96 96),Z2210,Z2210⟩,⟨Z3018,Z6828,Z3018,Z3018⟩⟩,⟨⟨Z547,(R Z4514 u102 102),(R Z7648 u28 28),Z547⟩,⟨Z1392,(R Z5266 u102 102),Z1392,Z1392⟩,⟨Z2423,Z5784,Z2423,Z2423⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4778 u76 76),Z7818,(R u71 Z742 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2610 u116 116),Z5954,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R Z7136 u28 28),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4806 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z5384 u90 90) u107 107),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R Z2661 u116 116),Z6202,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,(R Z3895 u76 76),Z7299,Z267⟩,⟨Z1030,Z4931,Z1030,Z1030⟩,⟨Z2064,Z5494,Z2064,Z2064⟩,⟨Z2866,Z6759,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),(R Z4291 u90 90),Z7518,(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5046,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,(R Z5714 u102 102),Z2258,Z2258⟩,⟨(R (R Z3118 u116 116) u128 128),Z6856,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4611 u107 107),(R Z7734 u28 28),(R u93 Z628 93)⟩,⟨Z1558,Z5290,Z1558,Z1558⟩,⟨Z2472,(R Z5813 u107 107),Z2472,Z2472⟩,⟨Z3446,Z6979,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7163,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z4852 u76 76) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5400 u90 90),Z1871,Z1871⟩,⟨Z2719,Z6478,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R Z4023 u76 76),Z7379,(R u7 Z305 7)⟩,⟨Z1082,(R Z4950 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R (R Z5606 u96 96) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2914,Z6784,Z2914,Z2914⟩⟩,⟨⟨Z453,(R Z4318 u96 96),(R Z7588 u28 28),Z453⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5205 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5741 u102 102),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3255,Z6884,Z3255,Z3255⟩⟩,⟨⟨Z680,Z4686,(R Z7760 u28 28),Z680⟩,⟨(R u30 Z1609 30),Z5308,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2501 u128 128),Z5838,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3506,Z7011,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7220,(R u65 Z66 65)⟩,⟨Z909,(R (R Z4869 u76 76) u107 107),Z909,Z909⟩,⟨Z1931,(R Z5416 u90 90),Z1931,Z1931⟩,⟨(R Z2767 u125 125),Z6717,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4191 u90 90),(R Z7447 u28 28),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z4988 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,(R (R Z5622 u96 96) u107 107),Z2180,Z2180⟩,⟨(R u121 Z2952 121),(R Z6808 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z500,(R Z4446 u96 96),Z7614,Z500⟩,⟨Z1375,(R Z5240 u96 96),Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z5766,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,Z6902,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),Z7791,(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z5859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z7262,Z141⟩,⟨(R u84 Z998 84),(R Z4889 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),(R Z5458 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z6741,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),Z4248,Z7474,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5021 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z5639 u96 96),Z2242,Z2242⟩,⟨(R u57 Z3022 57),Z6834,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,(R Z4530 u102 102),Z7679,Z553⟩,⟨(R u93 Z1484 93),Z5270,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2430,Z5788,Z2430,Z2430⟩,⟨Z3388,Z6938,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u76 76),Z7823,(R u71 Z749 71)⟩,⟨(R Z1763 u102 102),(R (R Z5368 u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2617 52),(R Z5990 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3651,Z7084,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7146,(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4828 u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z5388 u90 90) u107 107),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2665,Z6354,Z2665,Z2665⟩⟩,⟨⟨Z272,(R Z3976 u76 76),Z7314,Z272⟩,⟨(R u93 Z1051 93),Z4935,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5500,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2873,Z6764,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z421 65),(R Z4296 u90 90),Z7534,(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5053,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2262 36),(R (R Z5718 u102 102) u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6860,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4627,(R Z7742 u28 28),(R u93 Z635 93)⟩,⟨(R Z1574 u29 29),Z5295,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2479 u64 64),Z5817,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3470,Z6986,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7192 u28 28),(R u1 Z37 1)⟩,⟨Z859,(R (R Z4857 u76 76) u102 102),Z859,Z859⟩,⟨Z1894,(R Z5404 u90 90),Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6554 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4038 u76 76),Z7406,(R u7 Z310 7)⟩,⟨(R u30 Z1093 30),Z4956,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5610 u96 96),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2928 u128 128),Z6788,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z461,Z4343,(R Z7592 u28 28),Z461⟩,⟨Z1341,(R Z5211 u102 102),Z1341,Z1341⟩,⟨Z2325,(R Z5749 u102 102),Z2325,Z2325⟩,⟨(R (R Z3259 u125 125) u128 128),Z6888,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z687,Z4711,Z7769,Z687⟩,⟨Z1659,(R (R Z5314 u90 90) u96 96),Z1659,Z1659⟩,⟨(R Z2506 u128 128),Z5846,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3522,Z7017,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,Z7244,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z4873 u76 76) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5434 u96 96) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6723,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4204 u96 96),Z7454,(R u71 Z330 71)⟩,⟨Z1129,(R Z5006 u102 102),Z1129,Z1129⟩,⟨Z2187,(R Z5626 u96 96),Z2187,Z2187⟩,⟨(R u121 Z2957 121),Z6813,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,(R Z4452 u96 96),Z7626,Z515⟩,⟨Z1381,(R Z5244 u96 96),Z1381,Z1381⟩,⟨(R u126 Z2393 126),Z5776,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,(R Z6907 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4749 u76 76),Z7802,(R u7 Z720 7)⟩,⟨(R u36 Z1714 36),(R (R Z5345 u90 90) u96 96),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2570,Z5864,Z2570,Z2570⟩,⟨Z3609,Z7062,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,Z7268,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1004 84),(R Z4894 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),Z5467,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2853,Z6745,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4262 u90 90) u96 96),Z7489,(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5028 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,(R Z5643 u96 96),Z2246,Z2246⟩,⟨(R u57 Z3032 57),(R Z6840 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z561,(R Z4543 u102 102),Z7698,Z561⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5276,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,(R Z5796 u107 107),Z2441,Z2441⟩,⟨Z3415,Z6943,Z3415,Z3415⟩⟩,⟨⟨Z769,(R (R (R Z4788 u76 76) u90 90) u102 102),Z7831,Z769⟩,⟨Z1791,(R (R Z5372 u90 90) u102 102),Z1791,Z1791⟩,⟨Z2625,Z6014,Z2625,Z2625⟩,⟨Z3663,Z7102,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z7123,(R u1 Z5 1)⟩,⟨Z779,(R (R Z4793 u76 76) u90 90),Z779,Z779⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5377 u90 90),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2652,(R Z6062 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,Z7277,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4900 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2022 71),(R Z5479 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2858,Z6752,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),(R Z4275 u90 90),Z7506,(R u71 Z367 71)⟩,⟨Z1177,Z5037,Z1177,Z1177⟩,⟨(R u36 Z2251 36),(R Z5648 u96 96),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u121 Z3048 121),(R Z6845 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4575,Z7709,(R Z571 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5283 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2451,(R Z5804 u107 107),Z2451,Z2451⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,Z7153,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R (R Z4833 u76 76) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1833 36),(R Z5393 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z6410 u28 28),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨Z294,(R (R Z3998 u76 76) u96 96),Z7347,Z294⟩,⟨(R u93 Z1064 93),(R (R Z4943 u90 90) u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2086 57),(R (R Z5598 u96 96) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6771,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R Z4302 u90 90),Z7547,(R u65 Z430 65)⟩,⟨(R Z1232 u96 96),(R Z5198 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5727 u102 102),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3211,Z6868,Z3211,Z3211⟩⟩,⟨⟨Z653,Z4654,(R Z7749 u28 28),Z653⟩,⟨(R u93 Z1591 93),Z5300,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2485,Z5826,Z2485,Z2485⟩,⟨Z3491,(R Z6996 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7198,(R u1 Z42 1)⟩,⟨Z889,(R Z4862 u76 76),Z889,Z889⟩,⟨(R Z1919 u102 102),(R Z5409 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2749,Z6638,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z318 71),(R Z4060 u90 90),Z7437,(R u71 Z318 71)⟩,⟨Z1109,(R Z4981 u96 96),Z1109,Z1109⟩,⟨Z2163,(R Z5615 u96 96),Z2163,Z2163⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4427 u96 96) u102 102),Z7600,(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R Z5754 u107 107),Z2339,Z2339⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4735 u76 76) u90 90),Z7778,(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5320 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z5852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z7026,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R Z7252 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z4882 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),(R Z5439 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z6731,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,Z7463,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5013,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5632 u96 96),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6822,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4464 u96 96),Z7638,(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,(R Z5260 u102 102),Z1389,Z1389⟩,⟨Z2412,Z5781,Z2412,Z2412⟩,⟨Z3375,Z6919,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R Z4774 u76 76),Z7809,(R u71 Z736 71)⟩,⟨Z1729,(R (R Z5350 u90 90) u96 96),Z1729,Z1729⟩,⟨Z2605,Z5869,Z2605,Z2605⟩,⟨Z3618,Z7075,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z7132 u28 28),(R u1 Z13 1)⟩,⟨Z788,(R (R Z4797 u76 76) u90 90),Z788,Z788⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5381 u90 90),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2658,Z6114,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,Z7286,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4926 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u36 Z2042 36),Z5489,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2863,Z6756,Z2863,Z2863⟩⟩,⟨⟨Z386,(R Z4284 u90 90),Z7515,Z386⟩,⟨Z1197,Z5042,Z1197,Z1197⟩,⟨Z2255,(R Z5652 u96 96),Z2255,Z2255⟩,⟨Z3071,Z6851,Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4604 u107 107),Z7724,Z621⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5287,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,(R Z5808 u107 107),Z2459,Z2459⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7159,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R (R Z4837 u76 76) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5397 u90 90),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6450,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4014 u76 76) u107 107),Z7365,(R Z298 u102 102)⟩,⟨Z1077,(R Z4947 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R Z5602 u96 96) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u52 Z2897 52),Z6780,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z444,(R Z4307 u90 90),(R Z7568 u28 28),Z444⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5202 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,(R Z5738 u102 102),Z2310,Z2310⟩,⟨(R (R Z3233 u61 61) u64 64),Z6875,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4671,(R Z7754 u28 28),(R u30 Z664 30)⟩,⟨Z1597,Z5304,Z1597,Z1597⟩,⟨Z2493,Z5834,Z2493,Z2493⟩,⟨Z3501,Z7003,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7207,(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4866 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1923,(R Z5413 u90 90),Z1923,Z1923⟩,⟨Z2761,Z6714,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R Z4079 u102 102),(R Z7444 u28 28),(R u71 Z322 71)⟩,⟨Z1118,(R Z4985 u96 96),Z1118,Z1118⟩,⟨Z2173,(R (R Z5619 u96 96) u107 107),Z2173,Z2173⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6805,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4434 u96 96) u107 107),Z7611,(R (R Z492 u76 76) u90 90)⟩,⟨Z1370,(R Z5237 u96 96),Z1370,Z1370⟩,⟨(R Z2346 u125 125),(R Z5759 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3327,Z6897,Z3327,Z3327⟩⟩,⟨⟨Z705,(R Z4741 u76 76),Z7787,Z705⟩,⟨(R u65 Z1700 65),(R Z5324 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z7042,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,Z7258,(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z4886 u76 76),Z958,Z958⟩,⟨(R u7 Z1993 7),(R Z5454 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,Z6737,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),Z4243,Z7470,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5018,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z5636 u96 96),Z2212,Z2212⟩,⟨(R u57 Z3019 57),Z6831,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,(R (R Z4518 u102 102) u107 107),Z7661,Z548⟩,⟨Z1393,(R Z5267 u102 102),Z1393,Z1393⟩,⟨Z2426,Z5785,Z2426,Z2426⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R Z4779 u76 76),Z7819,(R u71 Z745 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5365 u90 90) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2611,Z5958,Z2611,Z2611⟩,⟨Z3645,Z7079,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7139,(R u1 Z18 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4807 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u36 Z1825 36),(R (R Z5385 u90 90) u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2662 u116 116),Z6206,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z268,(R Z3939 u107 107),Z7300,Z268⟩,⟨(R Z1044 u29 29),Z4932,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2076,Z5496,Z2076,Z2076⟩,⟨Z2868,Z6760,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z398 1),(R Z4292 u90 90),(R Z7526 u28 28),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5048,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2259 36),(R Z5715 u102 102),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6857,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z629,(R Z4614 u107 107),(R Z7736 u28 28),Z629⟩,⟨Z1560,Z5291,Z1560,Z1560⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5814 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3447,Z6981,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7164,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R (R Z4853 u76 76) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z5401 u90 90),Z1879,Z1879⟩,⟨Z2735,(R Z6538 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4026 u76 76),Z7383,(R u7 Z306 7)⟩,⟨(R u30 Z1084 30),(R Z4951 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2131 u107 107),(R (R Z5607 u96 96) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2920,Z6785,Z2920,Z2920⟩⟩,⟨⟨Z455,(R Z4327 u102 102),(R Z7589 u28 28),Z455⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5206 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5742 u102 102),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3256,Z6885,Z3256,Z3256⟩⟩,⟨⟨Z682,Z4688,(R Z7762 u28 28),Z682⟩,⟨Z1614,Z5309,Z1614,Z1614⟩,⟨(R Z2503 u128 128),Z5839,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3517,Z7012,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7222,(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z4870 u76 76) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z5417 u90 90),Z1937,Z1937⟩,⟨(R Z2769 u125 125),Z6718,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4192 u90 90),(R Z7448 u28 28),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z4989 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,(R (R Z5623 u96 96) u107 107),Z2183,Z2183⟩,⟨(R u121 Z2953 121),Z6810,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,(R Z4447 u96 96),Z7615,Z503⟩,⟨Z1377,(R Z5241 u96 96),Z1377,Z1377⟩,⟨(R u126 Z2384 126),Z5767,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,Z6903,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4746 u76 76),Z7798,(R u7 Z714 7)⟩,⟨Z1706,(R (R Z5342 u90 90) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z5860,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3578,Z7049,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3859,Z7265,(R u36 Z159 36)⟩,⟨(R u84 Z999 84),(R Z4891 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R Z5459 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,Z6742,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),Z4251,Z7480,(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5022 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R Z5640 u96 96),Z2243,Z2243⟩,⟨(R u57 Z3029 57),Z6835,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z555,(R Z4531 u102 102),(R Z7692 u28 28),Z555⟩,⟨(R u93 Z1485 93),Z5273,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2431,(R Z5790 u107 107),Z2431,Z2431⟩,⟨Z3390,Z6939,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R Z4783 u76 76),Z7824,(R u71 Z751 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5369 u90 90) u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u52 Z2619 52),Z5998,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3652,Z7087,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7147,(R u65 Z22 65)⟩,⟨Z811,(R (R (R Z4829 u76 76) u96 96) u107 107),Z811,Z811⟩,⟨(R u36 Z1829 36),(R (R Z5389 u90 90) u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 Z2667 52),Z6358,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z284,(R Z3984 u76 76),(R Z7322 u28 28),Z284⟩,⟨Z1053,(R Z4937 u90 90),Z1053,Z1053⟩,⟨(R Z2080 u102 102),Z5503,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2874,Z6765,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z422 65),(R Z4297 u90 90),Z7539,(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z5054,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2280,(R (R Z5720 u102 102) u107 107),Z2280,Z2280⟩,⟨(R u126 Z3204 126),Z6863,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4635,(R Z7743 u28 28),(R u93 Z641 93)⟩,⟨(R Z1577 u29 29),Z5296,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5818,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3471,Z6988,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7193,(R u1 Z38 1)⟩,⟨Z864,(R (R Z4858 u76 76) u102 102),Z864,Z864⟩,⟨Z1897,(R Z5405 u90 90),Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z6602,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4042 u76 76),(R Z7413 u28 28),(R u7 Z312 7)⟩,⟨Z1103,Z4959,Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5611 u96 96),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6789,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z462,Z4350,(R Z7593 u28 28),Z462⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨Z2330,(R Z5750 u102 102),Z2330,Z2330⟩,⟨(R (R Z3260 u125 125) u128 128),Z6889,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z689,Z4716,Z7771,Z689⟩,⟨(R u1 Z1663 1),(R (R Z5316 u90 90) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5848,Z2507,Z2507⟩,⟨Z3524,Z7018,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7248 u28 28),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z4874 u76 76) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5435 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6724,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4211 u102 102),Z7456,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5009 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R Z5627 u96 96),Z2188,Z2188⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R Z4455 u96 96),Z7627,Z519⟩,⟨Z1384,(R Z5245 u96 96),Z1384,Z1384⟩,⟨Z2401,Z5777,Z2401,Z2401⟩,⟨Z3355,Z6909,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4750 u76 76),Z7803,(R u7 Z722 7)⟩,⟨Z1720,(R (R Z5346 u90 90) u96 96),Z1720,Z1720⟩,⟨(R u52 Z2576 52),Z5865,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3610,Z7063,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z7272,Z194⟩,⟨(R u84 Z1007 84),(R Z4895 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2016 71),Z5468,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,Z6747,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4263 u90 90) u96 96),(R Z7491 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2247 36),(R Z5644 u96 96),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u57 Z3033 57),(R Z6841 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,(R Z4548 u102 102),Z7700,Z564⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5277 u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2443,(R Z5797 u107 107),Z2443,Z2443⟩,⟨Z3422,Z6951,Z3422,Z3422⟩⟩,⟨⟨Z770,(R (R Z4789 u76 76) u90 90),Z7833,Z770⟩,⟨Z1803,(R (R Z5373 u90 90) u107 107),Z1803,Z1803⟩,⟨Z2626,Z6030,Z2626,Z2626⟩,⟨Z3665,Z7107,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,(R Z7128 u28 28),(R u1 Z6 1)⟩,⟨Z780,(R (R Z4794 u76 76) u90 90),Z780,Z780⟩,⟨(R Z1817 u107 107),(R Z5378 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2655,Z6070,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7278,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4901 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5480 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2859,Z6753,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z368 71),(R Z4276 u90 90),Z7507,(R u71 Z368 71)⟩,⟨Z1182,Z5038,Z1182,Z1182⟩,⟨Z2252,(R Z5649 u96 96),Z2252,Z2252⟩,⟨(R u121 Z3055 121),(R Z6847 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4594 u107 107),Z7713,(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5284 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u107 107),(R Z5805 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3433,Z6968,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7154,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R (R Z4834 u76 76) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5394 u90 90),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6418,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4006 u76 76) u102 102),(R Z7354 u28 28),(R Z295 u102 102)⟩,⟨(R u93 Z1067 93),(R Z4944 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),(R (R (R Z5599 u96 96) u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z2884 52),Z6772,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4303 u90 90),Z7549,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5199 u90 90) u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5731 u102 102),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3230,Z6869,Z3230,Z3230⟩⟩,⟨⟨Z654,Z4659,(R Z7750 u28 28),Z654⟩,⟨(R u93 Z1592 93),Z5301,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2487,Z5827,Z2487,Z2487⟩,⟨Z3495,(R Z6997 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,Z7199,(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R Z4863 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u102 102),(R Z5410 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,Z6650,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z319 71),(R Z4070 u96 96),Z7439,(R u71 Z319 71)⟩,⟨Z1112,(R (R Z4982 u96 96) u107 107),Z1112,Z1112⟩,⟨Z2164,(R Z5616 u96 96),Z2164,Z2164⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4430 u96 96),Z7604,(R Z488 u76 76)⟩,⟨(R Z1365 u28 28),Z5219,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),(R Z5755 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R Z702 u94 94),(R Z4736 u76 76),Z7779,(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5321 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z5853,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7028,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R Z7253 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z4883 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),(R Z5440 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2821 u102 102),Z6732,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z336 7),Z4238,Z7465,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5015,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,(R Z5633 u96 96),Z2208,Z2208⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6823,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4465 u96 96),Z7639,(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,(R Z5261 u102 102),Z1390,Z1390⟩,⟨Z2413,Z5782,Z2413,Z2413⟩,⟨Z3376,Z6920,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),(R Z4776 u76 76),Z7811,(R u71 Z739 71)⟩,⟨Z1746,(R (R Z5351 u90 90) u96 96),Z1746,Z1746⟩,⟨(R Z2607 u116 116),Z5871,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3619,Z7076,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R Z7133 u28 28),(R u1 Z14 1)⟩,⟨Z799,(R (R Z4798 u76 76) u90 90),Z799,Z799⟩,⟨(R u36 Z1822 36),(R (R Z5382 u90 90) u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z6126,Z2659,Z2659⟩⟩,⟨⟨Z247,Z3885,Z7287,Z247⟩,⟨(R (R u84 Z1022 84) u116 116),Z4927,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2044,Z5492,Z2044,Z2044⟩,⟨Z2864,Z6757,Z2864,Z2864⟩⟩,⟨⟨Z387,(R Z4286 u90 90),Z7516,Z387⟩,⟨Z1198,Z5044,Z1198,Z1198⟩,⟨(R u36 Z2256 36),(R Z5712 u102 102),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6852,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4607 u107 107),Z7727,(R Z623 u29 29)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5288,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,(R Z5810 u107 107),Z2461,Z2461⟩,⟨Z3443,Z6977,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7160,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z4849 u76 76) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5398 u90 90),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6462,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4018 u76 76),Z7372,(R u7 Z302 7)⟩,⟨Z1079,(R Z4948 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R (R Z5603 u96 96) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2907,Z6782,Z2907,Z2907⟩⟩,⟨⟨Z450,(R Z4308 u90 90),(R Z7578 u28 28),Z450⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z5739 u102 102),Z2313,Z2313⟩,⟨(R (R Z3234 u61 61) u64 64),Z6878,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),Z4683,(R Z7755 u28 28),(R u30 Z669 30)⟩,⟨Z1598,Z5306,Z1598,Z1598⟩,⟨Z2495,Z5835,Z2495,Z2495⟩,⟨Z3503,Z7004,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,Z7210,(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z4867 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,(R Z5414 u90 90),Z1925,Z1925⟩,⟨Z2764,Z6715,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),Z4084,(R Z7445 u28 28),(R u71 Z324 71)⟩,⟨Z1121,(R Z4986 u96 96),Z1121,Z1121⟩,⟨Z2175,(R (R Z5620 u96 96) u107 107),Z2175,Z2175⟩,⟨(R u121 Z2949 121),Z6806,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4439 u96 96),Z7612,Z493⟩,⟨Z1372,(R (R Z5238 u96 96) u107 107),Z1372,Z1372⟩,⟨(R Z2347 u125 125),Z5761,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4742 u76 76) u107 107),Z7788,(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5325 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z5857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,Z7260,(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z4887 u76 76),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z5455 u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,(R Z6738 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),Z4244,Z7471,(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5019,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,(R Z5637 u96 96),Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z6832,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,(R Z4523 u102 102),Z7668,Z550⟩,⟨(R u84 Z1429 84),(R Z5268 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2427,Z5786,Z2427,Z2427⟩,⟨Z3385,Z6927,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4780 u76 76),Z7820,(R u71 Z746 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5366 u90 90) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2612 u116 116),Z5962,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3647,Z7081,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7140,(R u65 Z19 65)⟩,⟨(R Z808 u96 96),(R Z4810 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R (R Z5386 u90 90) u107 107),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R Z2663 u116 116),Z6318,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z269,(R Z3973 u76 76),Z7301,Z269⟩,⟨Z1046,Z4933,Z1046,Z1046⟩,⟨(R (R Z2077 u100 100) u102 102),Z5497,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2869,Z6761,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z415 65),(R Z4294 u90 90),(R Z7527 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),Z5050,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2260 36),(R Z5716 u102 102),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3120 u128 128),Z6858,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4619 u107 107),(R Z7737 u28 28),(R u93 Z631 93)⟩,⟨Z1571,Z5293,Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5815 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3449,(R Z6982 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7166,Z35⟩,⟨(R u65 Z854 65),(R (R Z4854 u76 76) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z5402 u90 90),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6542 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4030 u76 76),Z7399,(R u7 Z308 7)⟩,⟨Z1088,(R Z4953 u96 96),Z1088,Z1088⟩,⟨Z2136,(R (R Z5608 u96 96) u107 107),Z2136,Z2136⟩,⟨(R (R Z2925 u116 116) u128 128),Z6786,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z456,Z4331,(R Z7590 u28 28),Z456⟩,⟨(R u30 Z1305 30),(R Z5207 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5745 u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3257,Z6886,Z3257,Z3257⟩⟩,⟨⟨Z683,Z4700,(R Z7763 u28 28),Z683⟩,⟨(R u30 Z1620 30),Z5310,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2504 u128 128),Z5841,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3519,Z7013,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7227,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4871 u76 76) u107 107),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5432 u96 96) u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6719,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4196,(R Z7449 u28 28),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z4990 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,(R (R Z5624 u96 96) u107 107),Z2185,Z2185⟩,⟨(R u121 Z2955 121),Z6811,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,(R Z4450 u96 96),Z7622,Z509⟩,⟨Z1378,(R Z5242 u96 96),Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z5772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4747 u76 76),Z7799,(R u7 Z716 7)⟩,⟨Z1712,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1712,Z1712⟩,⟨Z2556,Z5861,Z2556,Z2556⟩,⟨Z3579,Z7060,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,Z7266,(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z4892 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2010 71),(R Z5461 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,Z6743,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z344 7),(R Z4255 u90 90),Z7482,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5023 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2244 36),(R Z5641 u96 96),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3030 57),Z6838,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z557,(R Z4532 u102 102),(R Z7693 u28 28),Z557⟩,⟨(R u93 Z1487 93),Z5274,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z5791 u107 107),Z2435,Z2435⟩,⟨Z3412,Z6940,Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R Z4784 u76 76) u90 90),Z7826,Z758⟩,⟨Z1765,(R (R Z5370 u90 90) u102 102),Z1765,Z1765⟩,⟨(R u52 Z2620 52),Z6002,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3656,Z7090,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7148,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R Z4830 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5390 u90 90),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2668 52),Z6370,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z285,(R (R Z3986 u76 76) u90 90),Z7337,Z285⟩,⟨(R u93 Z1054 93),(R (R Z4939 u90 90) u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2081 u100 100),Z5504,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2875,Z6766,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z424 65),(R Z4298 u90 90),Z7541,(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R Z5193 u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5722 u102 102) u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 Z3205 126),Z6864,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4639,(R Z7744 u28 28),(R u93 Z644 93)⟩,⟨Z1578,Z5297,Z1578,Z1578⟩,⟨Z2481,Z5821,Z2481,Z2481⟩,⟨Z3472,(R Z6993 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7194,(R u1 Z39 1)⟩,⟨Z882,(R (R Z4859 u76 76) u107 107),Z882,Z882⟩,⟨Z1908,(R Z5406 u90 90),Z1908,Z1908⟩,⟨(R Z2745 u61 61),Z6610,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4046 u76 76),Z7416,(R u7 Z315 7)⟩,⟨Z1105,Z4960,Z1105,Z1105⟩,⟨(R Z2160 u58 58),(R Z5612 u96 96),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6790,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z465,Z4352,(R Z7594 u28 28),Z465⟩,⟨Z1358,Z5214,Z1358,Z1358⟩,⟨Z2332,(R Z5751 u102 102),Z2332,Z2332⟩,⟨(R (R Z3261 u125 125) u128 128),Z6890,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z691,Z4724,Z7773,Z691⟩,⟨(R u1 Z1666 1),(R Z5317 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z5849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7019,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R Z7249 u28 28),Z87⟩,⟨(R Z942 u20 20),(R (R Z4875 u76 76) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R Z5436 u96 96),Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z6725,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4220 u107 107),Z7457,(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5010 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z5629 u96 96),Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z6817,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z531,(R Z4458 u96 96),Z7631,Z531⟩,⟨Z1386,(R Z5246 u96 96),Z1386,Z1386⟩,⟨Z2402,Z5778,Z2402,Z2402⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4768 u76 76) u90 90),Z7804,(R u7 Z723 7)⟩,⟨(R u36 Z1723 36),(R (R Z5347 u90 90) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5866,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z7071,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,Z7273,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4897 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),Z5470,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,Z6749,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4264 u90 90) u96 96),Z7503,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z5645 u96 96),Z2248,Z2248⟩,⟨(R u57 Z3034 57),(R Z6842 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z568,(R Z4551 u102 102),Z7701,Z568⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5278 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R Z5799 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3424,Z6952,Z3424,Z3424⟩⟩,⟨⟨Z771,(R (R (R Z4790 u76 76) u90 90) u107 107),Z7834,Z771⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5374 u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2629,Z6046,Z2629,Z2629⟩,⟨Z3666,(R Z7108 u28 28),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7129 u28 28),(R u1 Z7 1)⟩,⟨Z782,(R (R Z4795 u76 76) u90 90),Z782,Z782⟩,⟨(R u36 Z1819 36),(R Z5379 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,Z6074,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,Z7283,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4921 u90 90),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2030,Z5486,Z2030,Z2030⟩,⟨Z2860,(R Z6754 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4279 u90 90) u107 107),Z7508,(R u71 Z369 71)⟩,⟨Z1184,Z5039,Z1184,Z1184⟩,⟨(R u36 Z2253 36),(R Z5650 u96 96),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z3057 121),Z6848,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,(R Z4598 u107 107),Z7714,Z599⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5285,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u107 107),(R Z5806 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3434,Z6973,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7155,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z4835 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5395 u90 90),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2677 52),Z6422,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4010 u76 76),(R Z7357 u28 28),(R Z296 u102 102)⟩,⟨Z1072,(R Z4945 u90 90),Z1072,Z1072⟩,⟨(R u57 Z2095 57),(R (R Z5600 u96 96) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u52 Z2885 52),Z6773,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z436,(R Z4304 u90 90),Z7552,Z436⟩,⟨(R u57 Z1239 57),(R Z5200 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5736 u102 102),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3231,Z6871,Z3231,Z3231⟩⟩,⟨⟨Z657,Z4663,(R Z7751 u28 28),Z657⟩,⟨(R u93 Z1594 93),Z5302,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2489,Z5828,Z2489,Z2489⟩,⟨Z3498,Z7001,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,Z7203,(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R Z4864 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1921 u102 102),(R Z5411 u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2757,Z6674,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z4071 u96 96),Z7440,(R u71 Z320 71)⟩,⟨Z1114,(R Z4983 u96 96),Z1114,Z1114⟩,⟨Z2166,(R (R Z5617 u96 96) u107 107),Z2166,Z2166⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4431 u96 96),Z7605,(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1366 u28 28),Z5221,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2344 u125 125),(R Z5757 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4738 u76 76) u96 96),Z7781,(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5322 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z5854,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,Z7035,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R Z7254 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z4884 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),(R Z5441 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6733,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4239,Z7468,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5016,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,(R Z5634 u96 96),Z2209,Z2209⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6826,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4467 u96 96),(R Z7647 u28 28),(R Z545 u107 107)⟩,⟨Z1391,(R Z5265 u102 102),Z1391,Z1391⟩,⟨Z2418,Z5783,Z2418,Z2418⟩,⟨Z3378,Z6924,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z740 71),(R Z4777 u76 76),Z7814,(R u71 Z740 71)⟩,⟨Z1758,(R (R Z5363 u90 90) u102 102),Z1758,Z1758⟩,⟨(R Z2608 u116 116),Z5872,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,Z7077,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R Z7134 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4803 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u36 Z1823 36),(R (R Z5383 u90 90) u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2660 u116 116),Z6138,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z263,Z3886,Z7295,Z263⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z5493,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2865,Z6758,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),(R Z4288 u90 90),Z7517,(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5045,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2257 36),(R Z5713 u102 102),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3107,Z6855,Z3107,Z3107⟩⟩,⟨⟨(R Z625 u29 29),(R Z4610 u107 107),(R Z7733 u28 28),(R Z625 u29 29)⟩,⟨Z1553,Z5289,Z1553,Z1553⟩,⟨Z2463,(R Z5812 u107 107),Z2463,Z2463⟩,⟨Z3445,Z6978,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7162,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1840 36),(R Z5399 u90 90),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6466,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u76 76),Z7378,(R u7 Z304 7)⟩,⟨(R u30 Z1081 30),(R Z4949 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2126 121),(R (R Z5604 u96 96) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,(R Z6783 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z452,(R Z4311 u90 90),Z7584,Z452⟩,⟨(R u121 Z1277 121),(R Z5204 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5740 u102 102),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3254,Z6880,Z3254,Z3254⟩⟩,⟨⟨Z679,Z4684,(R Z7759 u28 28),Z679⟩,⟨(R Z1604 u96 96),Z5307,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2498,Z5837,Z2498,Z2498⟩,⟨Z3505,Z7009,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R Z7217 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R (R Z4868 u76 76) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,(R Z5415 u90 90),Z1928,Z1928⟩,⟨(R Z2766 u125 125),Z6716,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R Z7446 u28 28),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R Z4987 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,(R (R Z5621 u96 96) u107 107),Z2177,Z2177⟩,⟨(R u121 Z2951 121),Z6807,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,(R Z4443 u96 96),Z7613,Z499⟩,⟨Z1373,(R Z5239 u96 96),Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z5765,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4744 u76 76),Z7790,(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5326 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z7045,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,Z7261,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z4888 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),(R Z5457 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,Z6740,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z341 7),Z4246,Z7473,(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5020,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,(R Z5638 u96 96),Z2214,Z2214⟩,⟨(R u57 Z3021 57),Z6833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,(R Z4527 u102 102),Z7674,Z551⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5269,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2429,Z5787,Z2429,Z2429⟩,⟨Z3386,Z6934,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R Z4781 u76 76),Z7822,(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),(R (R Z5367 u90 90) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,Z5970,Z2613,Z2613⟩,⟨Z3649,Z7083,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7145,(R u65 Z20 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4827 u76 76) u96 96) u102 102),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u36 Z1827 36),(R (R Z5387 u90 90) u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2664 u116 116),Z6322,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,(R Z3974 u76 76),Z7302,Z270⟩,⟨(R Z1049 u29 29),Z4934,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5498,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2872,Z6763,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z418 65),(R Z4295 u90 90),Z7531,(R u65 Z418 65)⟩,⟨Z1212,Z5052,Z1212,Z1212⟩,⟨Z2261,(R (R Z5717 u102 102) u107 107),Z2261,Z2261⟩,⟨(R Z3121 u116 116),Z6859,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z632,Z4623,(R Z7741 u28 28),Z632⟩,⟨Z1572,Z5294,Z1572,Z1572⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5816 u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,Z6985,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7191,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R Z4856 u76 76) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5403 u90 90),Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6550 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4032 u76 76),Z7404,(R u7 Z309 7)⟩,⟨(R u30 Z1090 30),(R Z4955 u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2151,(R Z5609 u96 96),Z2151,Z2151⟩,⟨(R (R Z2926 u116 116) u128 128),Z6787,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z459,Z4342,(R Z7591 u28 28),Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5209 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2323,(R Z5748 u102 102),Z2323,Z2323⟩,⟨(R (R Z3258 u125 125) u128 128),Z6887,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z685,Z4704,(R Z7765 u28 28),Z685⟩,⟨(R (R Z1631 u28 28) u64 64),Z5311,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2505 u128 128),Z5842,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3521,Z7016,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,Z7243,(R u65 Z69 65)⟩,⟨Z935,(R (R Z4872 u76 76) u107 107),Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5433 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6720,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4203 u96 96),(R Z7452 u28 28),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5005 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,(R Z5625 u96 96),Z2186,Z2186⟩,⟨(R u121 Z2956 121),Z6812,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,(R Z4451 u96 96),Z7624,Z514⟩,⟨Z1379,(R Z5243 u96 96),Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z5774,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4748 u76 76),Z7800,(R u7 Z719 7)⟩,⟨(R u36 Z1713 36),(R (R Z5344 u90 90) u96 96),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2560,Z5862,Z2560,Z2560⟩,⟨Z3606,Z7061,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3861,Z7267,(R u84 Z179 84)⟩,⟨(R u84 Z1002 84),(R Z4893 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),(R Z5462 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,Z6744,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),(R Z4256 u90 90),Z7483,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5027 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R Z5642 u96 96),Z2245,Z2245⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z559,(R Z4539 u102 102),Z7697,Z559⟩,⟨(R u93 Z1490 93),Z5275,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2437,(R Z5794 u107 107),Z2437,Z2437⟩,⟨Z3413,Z6941,Z3413,Z3413⟩⟩,⟨⟨Z764,(R (R (R Z4786 u76 76) u90 90) u96 96),Z7827,Z764⟩,⟨(R u36 Z1773 36),(R (R Z5371 u90 90) u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2623 52),Z6010,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3661,(R Z7097 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7149,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R (R Z4831 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1831 36),(R Z5391 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6374,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨Z287,(R (R Z3988 u76 76) u90 90),Z7338,Z287⟩,⟨Z1056,(R (R Z4941 u90 90) u102 102),Z1056,Z1056⟩,⟨(R (R Z2082 u100 100) u102 102),Z5506,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2876,Z6767,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z427 65),(R Z4299 u90 90),Z7543,(R u65 Z427 65)⟩,⟨Z1224,(R (R Z5195 u90 90) u96 96),Z1224,Z1224⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z5723 u102 102) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3207 126),Z6865,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,Z4644,(R Z7745 u28 28),Z647⟩,⟨(R Z1579 u29 29),Z5298,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2482,Z5822,Z2482,Z2482⟩,⟨Z3473,(R Z6994 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7195,(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z4860 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R Z5407 u90 90),Z1911,Z1911⟩,⟨Z2746,Z6614,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z316 7),(R Z4058 u90 90),Z7418,(R u7 Z316 7)⟩,⟨Z1106,Z4962,Z1106,Z1106⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5613 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z6792,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,Z4355,(R Z7596 u28 28),Z473⟩,⟨(R Z1362 u28 28),Z5215,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,(R Z5752 u102 102),Z2334,Z2334⟩,⟨(R Z3263 u125 125),(R Z6891 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z693,Z4727,Z7775,Z693⟩,⟨(R u1 Z1672 1),(R (R Z5318 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z5850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z7022,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R Z7250 u28 28),Z88⟩,⟨Z943,(R Z4876 u76 76),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z5437 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),Z6726,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4231,Z7461,(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5011 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z5630 u96 96),Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z6818,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4459 u96 96),Z7635,(R Z540 u76 76)⟩,⟨Z1387,(R Z5258 u102 102),Z1387,Z1387⟩,⟨Z2404,Z5779,Z2404,Z2404⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4771 u76 76) u96 96),Z7805,(R u7 Z725 7)⟩,⟨(R u36 Z1724 36),(R (R Z5348 u90 90) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2592,Z5867,Z2592,Z2592⟩,⟨Z3613,(R Z7072 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7274,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4898 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2856,Z6750,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4271 u90 90) u102 102),Z7504,(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5035,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z5646 u96 96),Z2249,Z2249⟩,⟨(R u121 Z3045 121),(R Z6843 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4554 u107 107),Z7705,(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5281 u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),(R Z5800 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3425,Z6953,Z3425,Z3425⟩⟩,⟨⟨Z774,(R (R Z4791 u76 76) u90 90),Z7843,Z774⟩,⟨(R Z1814 u100 100),(R Z5375 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z6054,Z2632,Z2632⟩,⟨Z3670,Z7113,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39819 ok39819)
