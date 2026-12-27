import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 8560027917512914272268) (lf 57349)) (node (lf 1335331) (lf 105562445430848) (lf 1335331) (lf 1335331)) (node (lf 34638576148511) (lf 1035922479140782124) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967029966) (lf 9150593983432754987092) (lf 14967029966) (lf 14967029966))) (node (node (lf 92368171745412) (lf 3162443) (lf 8781559987581718446100) (lf 92368171745412)) (node (lf 2751782921) (lf 126452897726564) (lf 2751782921) (lf 2751782921)) (node (lf 963883583311200390) (lf 136351522422836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394278) (lf 1103496267042521096) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3375481) (lf 6272631660065350516762) (lf 11879587985)) (node (lf 7449468971) (lf 864776898818342940) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 8855446061760190873654) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192058031) (lf 6124985639985762959368) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 729097) (lf 11543085063) (lf 8191246172719034187814) (lf 729097)) (node (lf 1098977826827436180) (lf 7527136365566029725736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 9150620994035402981440) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8560081958509419560968) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597573) (lf 3260711) (lf 6124994653782087483412) (lf 1597573)) (node (lf 29140078370853) (lf 1138788) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592289) (lf 126455380754476) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764496) (lf 9150621006130030886998) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 6125057705276382412822) (lf 81000834017446539126980612)) (node (lf 97318121824393) (lf 136348771008632) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 954862085505450036) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 1103492969312894996) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161240211) (lf 3383707) (lf 7453223284083444187168) (lf 14161240211)) (node (lf 35737416605737) (lf 9150539909450900865052) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 16643981370) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 7010438362724686807048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888187405) (lf 98965375107124) (lf 7674755355251759988778) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 126455112319016) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288983) (lf 14227898452) (lf 6510288983) (lf 6510288983)) (node (lf 1007707) (lf 8781559980984648679432) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1409392645) (lf 3260721) (lf 7305631310497920057364) (lf 1409392645)) (node (lf 774711505958748292) (lf 1080976068271767563) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161584323) (lf 7084369478396991160372) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219359170628) (lf 1035951066443448416) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 647179) (lf 3490145) (lf 7453277321781414592534) (lf 647179)) (node (lf 10994520702000933650442) (lf 8855211860285916020764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707800064226900869260) (lf 9150593965840568942644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906463915) (lf 1103486373450989606) (lf 15906463915) (lf 15906463915))) (node (node (lf 117110136283269) (lf 954848892238331932) (lf 7453376406470775062560) (lf 117110136283269)) (node (lf 106114751766673) (lf 7084324435803647606824) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 1117024657037197370) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059))) (node (node (lf 990878240020267148) (lf 1116991671687872523) (lf 7969930285327948841008) (lf 990878240020267148)) (node (lf 8120705077) (lf 963862685945610280) (lf 8120705077) (lf 8120705077)) (node (lf 52232909840411) (lf 16643981402) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 7453250299084138692628) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 117656804900950) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284410613892) (lf 105565196386356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643271) (lf 1117024657439916144) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 3244399) (lf 8560181045397803286550) (lf 2214731789)) (node (lf 97318390243469) (lf 100066027552796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 8855301946572114755638) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999))) (node (node (lf 1543675913) (lf 11275395112) (lf 7231916400593078714404) (lf 1543675913)) (node (lf 3691405331) (lf 810740298614734888) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721031) (lf 8486457142587358347328) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 7305658325498614562824) (lf 958549) (lf 958549))) (node (node (lf 4362346525) (lf 1138746) (lf 8191327254005001420868) (lf 4362346525)) (node (lf 94905178124558541550665754) (lf 7896017206044386557996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 1117004865827717196) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244301) (lf 8559964867118130970636) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3440925) (lf 7453277316283856453644) (lf 548869)) (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (node (lf 96114251527134608856825886) (lf 105564659515436) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332287299617) (lf 1117009264277127252) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 106507) (lf 3375437) (lf 8560262109091584475156) (lf 106507)) (node (lf 26940786647049) (lf 136348502524004) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 918833286741590068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 1103512759717183496) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 3473785) (lf 8191102050933888303130) (lf 1812111379)) (node (lf 11879702699) (lf 10469720092) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 954868679756480570) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 7231790284410349322248) (lf 1974385) (lf 1974385))) (node (node (lf 85231410240267290920763402) (lf 954857688331354156) (lf 8560199068592405823526) (lf 85231410240267290920763402)) (node (lf 4228309015) (lf 8265006128515753967656) (lf 4228309015) (lf 4228309015)) (node (lf 135804116066455) (lf 116561923440716) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7674701293364533772296) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3195179) (lf 7674521155976508391444) (lf 1204363)) (node (lf 55528894275589) (lf 16107233392) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691323553) (lf 8265060173910305767468) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013430876934635680) (lf 1117010363788755030) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112711552868493) (lf 3359063) (lf 8191093041535610290198) (lf 112711552868493)) (node (lf 128104984289445) (lf 7084306414808068325404) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495239061920104460) (lf 8486466143189543338036) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132506789404841) (lf 1103509461987557396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3556941843) (lf 3506559) (lf 7010555469509138186272) (lf 3556941843)) (node (lf 91880723694654925561987088) (lf 1035913683048022044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 1035944469373550650) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587536) (lf 7674521149379438624776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478020867438799962124) (lf 918833285130780683) (lf 8781559999676346351658) (lf 10478020867438799962124)) (node (lf 4362526773) (lf 7896125290236420390952) (lf 4362526773) (lf 4362526773)) (node (lf 8120901717) (lf 14228111444) (lf 8120901717) (lf 8120901717)) (node (lf 2007261) (lf 8560262102494514708488) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 6272631656766815633428) (lf 4630683653)) (node (lf 1368103) (lf 116554273030155) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 819754094939258932) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 9150621011627589025888) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3424613) (lf 7969849206241004863510) (lf 1187979)) (node (lf 1417261) (lf 810733698726395932) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1116991671688265780) (lf 1695823) (lf 1695823)) (node (lf 15235375275) (lf 1103492970789290026) (lf 15235375275) (lf 15235375275))) (node (node (lf 954862087049461892) (lf 85771235917852) (lf 8781559994178788212768) (lf 954862087049461892)) (node (lf 132504104607913) (lf 8264916056523206393896) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330785989) (lf 117660629778496) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 8191075019440519381000) (lf 2007267) (lf 2007267))) (node (node (lf 4228128799) (lf 12214255623) (lf 7969876249829001691198) (lf 4228128799)) (node (lf 532521) (lf 92367433187368) (lf 532521) (lf 532521)) (node (lf 12765696388194831515674) (lf 136354475212896) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3350935) (lf 7969786154746709934100) (lf 319495)) (node (lf 8486285992611741450374) (lf 9328951386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 864790091213045812) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1103466580228128776) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 3342703) (lf 8560226081394077073430) (lf 3288473609)) (node (lf 792728653582860428) (lf 963856087936090140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 117659958689846) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574767) (lf 6124949611188743929864) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972959255) (lf 1035920282600914984) (lf 7453340379872779288612) (lf 5972959255)) (node (lf 12282388643) (lf 810740300359565352) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 963875880085143616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 8191102041038283653128) (lf 2007221) (lf 2007221))) (node (node (lf 6509830161) (lf 126453166161978) (lf 8781650087062056714310) (lf 6509830161)) (node (lf 4094124061) (lf 8855247897879028072492) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701855) (lf 9150621000632472748108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 7453376395475658784780) (lf 548875)) (node (lf 11476983971) (lf 14362001419) (lf 11476983971) (lf 11476983971)) (node (lf 105565935550638) (lf 9150449846254446313516) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401054597152) (lf 1117010363385856086) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155211) (lf 3490125) (lf 8191048005539336503318) (lf 1155211)) (node (lf 57727112224777) (lf 1080990363466727526) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500821782538) (lf 918833288486420532) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731273498665) (lf 720652914045222924) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10134659219) (lf 3375485) (lf 8191210137324945391642) (lf 10134659219)) (node (lf 11745452199) (lf 131951865233436) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 1080969471201902650) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 7969660047360073564168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85772310036618) (lf 94564711235595) (lf 8560262118987189125158) (lf 85772310036618)) (node (lf 105015642841255) (lf 9150449844055423057960) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 13691027532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121032793) (lf 7674728314962298044424) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597587) (lf 3326251) (lf 6125012668180596998164) (lf 1597587)) (node (lf 95119098552483) (lf 16643981323) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953452704) (lf 9150548925446248644652) (lf 12953452704) (lf 12953452704)) (node (lf 6778806307) (lf 1117015860944044122) (lf 6778806307) (lf 6778806307))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 7453232285785140805654) (lf 6346382602072256233604)) (node (lf 1044931881915957412) (lf 8264898035527627112476) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121510062301387) (lf 1008905279020679220) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117024664621465768) (lf 891795197846405142) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 46732801187861) (lf 774704907143184412) (lf 8560081971703559094304) (lf 46732801187861)) (node (lf 106114751783085) (lf 1116978477548732444) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 6711623738) (lf 14430134467) (lf 14430134467)) (node (lf 1085497268139327664) (lf 8781325793804024987656) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 121506840682651) (lf 963869285364187188) (lf 7969849220534656024624) (lf 121506840682651)) (node (lf 4362526761) (lf 7896161319033439420456) (lf 4362526761) (lf 4362526761)) (node (lf 136904298930391) (lf 126458199326806) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826438225983) (lf 6051198665889813790732) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 7305649324896429572116) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1035944471856726100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 954862082686664756) (lf 1613893) (lf 1613893)) (node (lf 65427989127239) (lf 1117015861346893920) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1433739) (lf 3359079) (lf 7305793441184017317910) (lf 1433739)) (node (lf 33538393350181) (lf 7896017197248293535772) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 9150666023434607001652) (lf 7449747535) (lf 7449747535)) (node (lf 129757540335786) (lf 909823890007081008) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3691241495) (lf 1080949681804935196) (lf 6494001601647080685604) (lf 3691241495)) (node (lf 8855301943827497320616) (lf 810740295796162600) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311307415701) (lf 126456722931776) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 954863185621057590) (lf 7674755366246876266558) (lf 6375596059)) (node (lf 11511308769138041061416) (lf 1116985074618499112) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 14832804045) (lf 16643981412) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 6272568601973985820684) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3195205) (lf 7969876226739257507860) (lf 1368199)) (node (lf 1384489) (lf 9060728922) (lf 1384489) (lf 1384489)) (node (lf 12027736546106338197510) (lf 112162266251316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 1103475376321282056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 3457393) (lf 8560289131788860375062) (lf 5436219409)) (node (lf 1062946280693858444) (lf 1080949679992553500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 126456051843126) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 7231754255613330292744) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214764553) (lf 1116985075625295912) (lf 7453277330577507614758) (lf 2214764553)) (node (lf 4094074917) (lf 864783491727310888) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748167) (lf 105559827890240) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 123705863938193) (lf 9329164346) (lf 8781650092559614853200) (lf 123705863938193)) (node (lf 4094074925) (lf 7084369473998944649260) (lf 4094074925) (lf 4094074925)) (node (lf 105785658228184424664121374) (lf 8265105231896812109908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522835) (lf 6051252709085342334988) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 8191327223218675843084) (lf 1106053)) (node (lf 15235113123) (lf 15033171979) (lf 15235113123) (lf 15235113123)) (node (lf 12819284142) (lf 117659287601196) (lf 12819284142) (lf 12819284142)) (node (lf 123709890961617) (lf 9150593984532266614870) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3244369) (lf 7674566193072293806102) (lf 1155085)) (node (lf 7046766601) (lf 1117024658043895920) (lf 7046766601) (lf 7046766601)) (node (lf 13893198019) (lf 954862083760619572) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642341) (lf 675621316220600340) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403111059) (lf 3473789) (lf 8191264180520473935898) (lf 10403111059)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 14227767354) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192107241) (lf 6051207670890045292552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 94566456066059) (lf 8191210146121038413866) (lf 1286173)) (node (lf 135802505322663) (lf 117659019165736) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 13691240524) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437720) (lf 7674755336560062316552) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 872488965) (lf 3522861) (lf 7969687075554907602964) (lf 872488965)) (node (lf 95119098552453) (lf 963882479772155980) (lf 95119098552453) (lf 95119098552453)) (node (lf 5570601027) (lf 1116987273641754668) (lf 5570601027) (lf 5570601027)) (node (lf 1859779) (lf 126452293746778) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 6494019608349008805910) (lf 7527046286980775231620)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 98964502954036) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355549880488) (lf 1103500666699710496) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 117110136283283) (lf 10470088732) (lf 8191210140623480274976) (lf 117110136283283)) (node (lf 132504104607919) (lf 9150666010240467468316) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 136347495727162) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 7674539163777948139528) (lf 974931) (lf 974931))) (node (node (lf 121506572181645) (lf 1035926879670681652) (lf 7674755358550294872112) (lf 121506572181645)) (node (lf 8120623145) (lf 9150539916047970631720) (lf 8120623145) (lf 8120623145)) (node (lf 136354006221012) (lf 15033172058) (lf 136354006221012) (lf 136354006221012)) (node (lf 14093884496544365527102) (lf 7010429357724455305228) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 7231871355800711905300) (lf 13221601413)) (node (lf 100616656707747) (lf 117656804606038) (lf 100616656707747) (lf 100616656707747)) (node (lf 11953940561512599404548) (lf 98962757861428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 65427854647335) (lf 131949851967588) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695919) (lf 3228009) (lf 8560172038198548529174) (lf 1695919)) (node (lf 11068316686594672459788) (lf 8486313007608072929308) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6375989319) (lf 105565330604086) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 1103509466014089296) (lf 1941677) (lf 1941677))) (node (node (lf 100065692762246) (lf 810740300963545128) (lf 8560036937906308562980) (lf 100065692762246)) (node (lf 8855301943827363070096) (lf 7822230227550390878248) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9002984002601856041108) (lf 7896125303430559924288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 8191093033839028895752) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1116992772206690358) (lf 8191291221909447508030) (lf 1318945)) (node (lf 34638576115739) (lf 7084360466799689891884) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 15436071014) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 7453160222693544607756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 8191246162823429537812) (lf 92918464454789)) (node (lf 57727112241189) (lf 1080987065200279648) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393151171) (lf 123157382692916) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941351) (lf 1103490769484300296) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 3391859) (lf 7010483408616565243930) (lf 14026940557)) (node (lf 4228259887) (lf 7822284264148849655836) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 918834386253217846) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 5534689829625983565832) (lf 16175194343) (lf 16175194343))) (node (node (lf 729109) (lf 94567328596012) (lf 7453340380972290916390) (lf 729109)) (node (lf 93091568025196665124454420) (lf 92365688094760) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1035933474257403968) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 7453277314084833198088) (lf 8523800631) (lf 8523800631))) (node (node (lf 123156108116112) (lf 105562445217856) (lf 123156108116112) (lf 123156108116112)) (node (lf 35738356244535) (lf 11543199788) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340878) (lf 963886876946251860) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293463) (lf 7453205258689818394636) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90117) (lf 3277083) (lf 7453232280287582666764) (lf 90117)) (node (lf 2617548835) (lf 13691314252) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 1080958476085575724) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1117009263874310228) (lf 1843297) (lf 1843297))) (node (node (lf 92368641532038) (lf 3195211) (lf 7969930269934786052116) (lf 92368641532038)) (node (lf 7046766631) (lf 126453166162020) (lf 7046766631) (lf 7046766631)) (node (lf 1035941177349128326) (lf 12080627764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 1103500665089097736) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 3408249) (lf 6493992588950267789338) (lf 14027071633)) (node (lf 4228243495) (lf 112160655638556) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 100064014663734) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911055) (lf 6272559592575707807752) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 11543085067) (lf 7674755353052736733222) (lf 1269787)) (node (lf 134152566636692) (lf 7822284270745919422504) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653068487) (lf 1035933475868033088) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 8781442887394336833544) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204359) (lf 3309863) (lf 7231799298206673846292) (lf 1204359)) (node (lf 55528357437477) (lf 15436144742) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356162593) (lf 131952938975276) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 1035945570495938646) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95117487743109) (lf 3424597) (lf 6272631657866327261206) (lf 95117487743109)) (node (lf 128104984289447) (lf 6346436651858344083484) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 963869282344288308) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004648) (lf 1103496267847827476) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 8191093047033168429088) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 954848891365916700) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1032250) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 7231799291609604079624) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537319477269) (lf 864790093830291508) (lf 7969903260431649685546) (lf 33537319477269)) (node (lf 1107989974220161174) (lf 131952670539816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 126458065109076) (lf 8120901719) (lf 8120901719)) (node (lf 1007675) (lf 7969930263337716285448) (lf 1007675) (lf 1007675)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 7453205263087864905748) (lf 2483134469)) (node (lf 810740302977712260) (lf 1117004865827602443) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15235326147) (lf 100067638165556) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170596) (lf 1080987063388242016) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 647199) (lf 3514795) (lf 7231979443291280621590) (lf 647199)) (node (lf 11745468587) (lf 9150359765465805717532) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1008905281033994292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040878283) (lf 1103492970520854566) (lf 16040878283) (lf 16040878283))) (node (node (lf 810733704834072708) (lf 963856091493089308) (lf 7674755349754201849888) (lf 810733704834072708)) (node (lf 132504104607917) (lf 94569274638376) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486509076) (lf 136347898544186) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 679987) (lf 7453205256490795139080) (lf 679987) (lf 679987))) (node (node (lf 990879889489035404) (lf 1116991672963498036) (lf 8191327243009885143088) (lf 990879889489035404)) (node (lf 434217) (lf 8486466136592473571368) (lf 434217) (lf 434217)) (node (lf 12765696389844703002698) (lf 1032282) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3277119) (lf 7969759133148945661972) (lf 1105927)) (node (lf 127005875298467) (lf 117657073336406) (lf 127005875298467) (lf 127005875298467)) (node (lf 112163408068740) (lf 7822284277342989189172) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608643239) (lf 1103458883646619656) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 3260783) (lf 8781541974282720559126) (lf 3288473613)) (node (lf 130304007577765) (lf 10469457948) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 9150449851752004452406) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 5682227753418909384712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188437) (lf 11274616843) (lf 7453277329477995986980) (lf 188437)) (node (lf 12282405043) (lf 8486313014205142695976) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 8855392024062220468288) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 7453232278088559411208) (lf 958517) (lf 958517))) (node (node (lf 6509830173) (lf 9328869434) (lf 8560262135479863541828) (lf 6509830173)) (node (lf 4362575931) (lf 810742496966901804) (lf 4362575931) (lf 4362575931)) (node (lf 69825498701911) (lf 9150593979034708475980) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 6051225687487578062860) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 8560081960708442816524) (lf 548871)) (node (lf 11476967587) (lf 14227767307) (lf 11476967587) (lf 11476967587)) (node (lf 96114251527134608588390430) (lf 864785693166534700) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315920) (lf 117654455795798) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 221195) (lf 3391821) (lf 5903651740395191353366) (lf 221195)) (node (lf 57727649128485) (lf 136348770959460) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 8486421107193269551156) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 666609718516678668) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3506553) (lf 7453250302382673575962) (lf 1812127763)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 963875879145439290) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 7305577260705321746440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590831888008332066826) (lf 963864887586111532) (lf 7969930279830390702118) (lf 85232590831888008332066826)) (node (lf 3691307031) (lf 864783494143279144) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 117661435084876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 7969849198544423469064) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3244331) (lf 7969669061156398088212) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 16107044875) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624206496) (lf 918828890439909420) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859683) (lf 123152013983834) (lf 1859683) (lf 1859683))) (node (node (lf 95118293049477) (lf 3424599) (lf 6272640665065582018582) (lf 95118293049477)) (node (lf 128104447385737) (lf 92369446043676) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495237412451287052) (lf 8855401024664405458996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136904835915945) (lf 1103469879702585366) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3557007381) (lf 1105931) (lf 7453277327278972731424) (lf 3557007381)) (node (lf 91882494649641645491191848) (lf 1008892085149630492) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430150867) (lf 1117009263874179130) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 7969669054559328321544) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478020865789331144716) (lf 954862082686615559) (lf 8191327239711350259754) (lf 10478020865789331144716)) (node (lf 3691421737) (lf 8265060171711282511912) (lf 3691421737) (lf 3691421737)) (node (lf 8120967257) (lf 14362034262) (lf 8120967257) (lf 8120967257)) (node (lf 1941725) (lf 5534689831825006821388) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 6493992585651732906004) (lf 4630814725)) (node (lf 56628540137507) (lf 116557561413716) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161633475) (lf 9150404814656219037748) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 1035951068054077536) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1187975) (lf 3457381) (lf 8191210135125922136086) (lf 1187975)) (node (lf 26941055131685) (lf 98966515908636) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 98964503035956) (lf 5436465227) (lf 5436465227)) (node (lf 130857723248842) (lf 909820591472197674) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 954862087519248516) (lf 1035913685262712860) (lf 8191327234213792120864) (lf 954862087519248516)) (node (lf 132503030800529) (lf 774711501595705384) (lf 132503030800529) (lf 132503030800529)) (node (lf 121510330785941) (lf 12885639232) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007251) (lf 8560009900915381501960) (lf 2007251) (lf 2007251))) (node (node (lf 6375612447) (lf 12214919222) (lf 8191237178713918963774) (lf 6375612447)) (node (lf 8120705065) (lf 1008898682219397160) (lf 8120705065) (lf 8120705065)) (node (lf 15101305045) (lf 15033417824) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 5682272791614206427148) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3408193) (lf 7453340371076686266388) (lf 581639)) (node (lf 8486322021408760414342) (lf 131950724382810) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834057990211) (lf 8855301945472603127860) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288199) (lf 1103469878763061256) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 3375473) (lf 8191327228716233981974) (lf 5435957257)) (node (lf 1062946280693907620) (lf 1008892084880883740) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 12214550582) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291535) (lf 6272523563778688778248) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 188425) (lf 1080956277062172679) (lf 7674755351953225105444) (lf 188425)) (node (lf 12282388627) (lf 7084369471799921393704) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 8486466149786613104704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 6510092321) (lf 131950724382778) (lf 8191327260602071187536) (lf 6510092321)) (node (lf 4362575925) (lf 9150395803058917769260) (lf 4362575925) (lf 4362575925)) (node (lf 69825364451415) (lf 9150666036628746534988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 7231817308207136849932) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 7674755338759085572108) (lf 286739)) (node (lf 12013854883) (lf 1106010) (lf 12013854883) (lf 12013854883)) (node (lf 12886466742) (lf 864785694911365164) (lf 12886466742) (lf 12886466742)) (node (lf 123710025179345) (lf 1008923970986836054) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1269899) (lf 3539277) (lf 7010483406417541988374) (lf 1269899)) (node (lf 3288670217) (lf 1117019160485757030) (lf 3288670217) (lf 3288670217)) (node (lf 12175256455500754599946) (lf 7896161325630509187124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 720652914447876108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403094675) (lf 3391869) (lf 7453376403172240179226) (lf 10403094675)) (node (lf 12819226795) (lf 136349911810076) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 1116998268757737530) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662138960) (lf 8191020976244990836744) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10470252682) (lf 94567328940076) (lf 7453277332776530870314) (lf 10470252682)) (node (lf 105015642841239) (lf 864783495888109608) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 126457528238156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 7969876220142187741192) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597603) (lf 3440941) (lf 7231817312605183361044) (lf 1597603)) (node (lf 99517145063587) (lf 16644137080) (lf 99517145063587) (lf 99517145063587)) (node (lf 1597507) (lf 1116987273641672748) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 136347495727194) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3440987) (lf 7969741119849947774998) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 756690506016423964) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793849541) (lf 98962758123572) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957033582760) (lf 1103500666028621846) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 83418980840616371454885892) (lf 810733703893778460) (lf 7453340377673756033056) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 85770363502620) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 136347495645242) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 5903651732698609958920) (lf 974965) (lf 974965))) (node (node (lf 88521223348365) (lf 963869285632622644) (lf 8191210149419573297200) (lf 88521223348365)) (node (lf 532535) (lf 954855486019764264) (lf 532535) (lf 532535)) (node (lf 136904298930389) (lf 131955757547606) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544902529118) (lf 6124985642184786214924) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3227961) (lf 7453223277486374420500) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1080980468130512980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042021443) (lf 963869282075623476) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1117019159478976612) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695883) (lf 3408231) (lf 7453367393773962166294) (lf 1695883)) (node (lf 26941055082509) (lf 810733700873879580) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1116991672091082804) (lf 5302214727) (lf 5302214727)) (node (lf 130857051963562) (lf 1103500667773452336) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5838921751) (lf 1116978478555529244) (lf 7453232293481722200100) (lf 5838921751)) (node (lf 8855234388183685070992) (lf 7084360464600666636328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330671253) (lf 131954281152576) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 963870384875814966) (lf 7969903271426765963326) (lf 4228112407)) (node (lf 34638710399019) (lf 9150620980841263448104) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832803997) (lf 1032292) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3227973) (lf 8191237155624174780436) (lf 1630343)) (node (lf 26940786663461) (lf 8456454155) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736550504384708614) (lf 116560312827956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526567) (lf 1103478674856214536) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 3482023) (lf 8781650060673777647638) (lf 9731940489)) (node (lf 1433647) (lf 1116978477548388380) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 131953610063926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584177088541343790) (lf 7453115184498247565320) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 270357) (lf 1116985075893731368) (lf 7969786164642314584102) (lf 270357)) (node (lf 4094074901) (lf 11274764328) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 1008911876358930496) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 7674611221371986198536) (lf 8121147447) (lf 8121147447))) (node (node (lf 123708011454621) (lf 12886007872) (lf 8560289168072744091736) (lf 123708011454621)) (node (lf 4094074909) (lf 100067101294636) (lf 4094074909) (lf 4094074909)) (node (lf 105785658228184424395685918) (lf 8486466160781729382484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 6125039685380314759180) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 8560262104693537964044) (lf 1138821)) (node (lf 8338730055520019054755) (lf 15033524320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 11543461932) (lf 1581121) (lf 1581121)) (node (lf 123709890961569) (lf 1035945568885309526) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42334217805837) (lf 3293521) (lf 7969714098252183502870) (lf 42334217805837)) (node (lf 97318121824421) (lf 1117024658312331376) (lf 97318121824421) (lf 97318121824421)) (node (lf 927853687049044106) (lf 8486457135990288580660) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454227497) (lf 1103473178103300116) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013723795) (lf 3506557) (lf 8560262112390119358490) (lf 12013723795)) (node (lf 16040583343) (lf 954848889621086236) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670224) (lf 737338) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074449) (lf 6124994647185017716744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236565) (lf 819754097288069172) (lf 8781505956480817807402) (lf 18143888236565)) (node (lf 135802505322647) (lf 11275026472) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 117661971955796) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 7969903241739952013320) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 6051252713483388846100) (lf 1409359877)) (node (lf 99517145063557) (lf 112159514902604) (lf 99517145063557) (lf 99517145063557)) (node (lf 5033746499) (lf 9150666019036560490540) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 1117024657037197402) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3375457) (lf 7453250300183650320406) (lf 253969)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1008905279289163828) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960227) (lf 1103509462792863776) (lf 16040960227) (lf 16040960227))) (node (node (lf 99516339626117) (lf 10470121500) (lf 8560145022098342395936) (lf 99516339626117)) (node (lf 106114751766697) (lf 1116978477951549468) (lf 106114751766697) (lf 106114751766697)) (node (lf 48933972254741) (lf 8456536122) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 6051252706886319079432) (lf 1007715) (lf 1007715))) (node (node (lf 720662262378037388) (lf 1080962875944468532) (lf 7969903263730184568880) (lf 720662262378037388)) (node (lf 991287) (lf 954855488435683368) (lf 991287) (lf 991287)) (node (lf 136354476007638) (lf 819290) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 7453232284685629177876) (lf 11074183301)) (node (lf 127004935774371) (lf 117657073041494) (lf 127004935774371) (lf 127004935774371)) (node (lf 117111747289283) (lf 1080962874132086836) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 136347898544228) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837190414745734) (lf 3309929) (lf 8781532967083465801750) (lf 927837190414745734)) (node (lf 97318390292645) (lf 8855247889082935050268) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7527136373262611120182) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 1103503968992739416) (lf 16175177933) (lf 16175177933))) (node (node (lf 117657878806662) (lf 810740301231980584) (lf 7231889378995314442276) (lf 117657878806662)) (node (lf 1466419) (lf 7896017203845363302440) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 918839883811356736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019663920054450) (lf 6272640657369000624136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6509830175) (lf 100064887291958) (lf 8191327250706466537534) (lf 6509830175)) (node (lf 34638576050203) (lf 98967589650476) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 136355548954736) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 7674521151578461880332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756683911430455428) (lf 3260743) (lf 7674755343157132083220) (lf 756683911430455428)) (node (lf 3288670247) (lf 1117015862219309152) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 12080414772) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 909801899371872264) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 3424627) (lf 7231844337501482516506) (lf 10805715081)) (node (lf 7449485359) (lf 7896071240443822080028) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 963870382527004726) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 5682263782215928414216) (lf 16175194319) (lf 16175194319))) (node (node (lf 270345) (lf 864785690750451719) (lf 7969849215037097885734) (lf 270345)) (node (lf 99517816152213) (lf 1116985074618155048) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1080969471202197568) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7674638242969750470664) (lf 7986798679) (lf 7986798679))) (node (node (lf 123158188531868) (lf 1035933476740448320) (lf 123158188531868) (lf 123158188531868)) (node (lf 69823350956091) (lf 94564040261676) (lf 69823350956091) (lf 69823350956091)) (node (lf 15034212566) (lf 1008922871206723668) (lf 15034212566) (lf 15034212566)) (node (lf 3326231) (lf 8560009903114404757516) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 7453250294686092181516) (lf 155653)) (node (lf 2885984291) (lf 13690830859) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705567) (lf 1116987273641410604) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 9150621005030519259220) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 92368641532036) (lf 3244363) (lf 8191291198819703324692) (lf 92368641532036)) (node (lf 57727112241161) (lf 131950455947364) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 7896125296833490157620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 1103503963624030216) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 3424633) (lf 7453223280784909303834) (lf 14027202705)) (node (lf 7449468967) (lf 116558702215196) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 1035927978309894198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911023) (lf 6493920521460625080328) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738724379) (lf 11543863340) (lf 7969903258232626429990) (lf 50031738724379)) (node (lf 1499191) (lf 7896071247040891846696) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9150666030031676768320) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 7231979435594699227144) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335431) (lf 3326247) (lf 7305586274501646270484) (lf 1335431)) (node (lf 55528894308389) (lf 15435874315) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362477601) (lf 136350985551916) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714698912) (lf 9150666042126304673878) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 95118293082253) (lf 3490133) (lf 6493992586751244533782) (lf 95118293082253)) (node (lf 128104447402121) (lf 6641584557038233780252) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860044840) (lf 1103500665894404116) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1220629) (lf 3441023) (lf 7453232291282698944544) (lf 1220629)) (node (lf 62126769446957) (lf 8265105201110486532124) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 112158642372666) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 7305586267904576503816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10477894764999764770828) (lf 12080701492) (lf 8191264189316566958122) (lf 10477894764999764770828)) (node (lf 1107986125593821334) (lf 136350717116456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769429) (lf 131955623329876) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915397509180) (lf 8191291192222633558024) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 7969714097152671875092) (lf 4630618117)) (node (lf 810742502000967812) (lf 1117004867103031372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624729795) (lf 7822239241346715402292) (lf 13624729795) (lf 13624729795)) (node (lf 13134604253569890156580) (lf 1117015860944076896) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647215) (lf 3375461) (lf 7453340372176197894166) (lf 647215)) (node (lf 11611234467) (lf 774704906270769180) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 1035926877187637300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040878251) (lf 1103500667102363686) (lf 16040878251) (lf 16040878251))) (node (node (lf 954848892909928580) (lf 85770967482396) (lf 7969903254934091546656) (lf 954848892909928580)) (node (lf 132503030833297) (lf 7895981175048344272936) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237843) (lf 112163071557696) (lf 121510599237843) (lf 121510599237843)) (node (lf 111830139851395718072385586) (lf 7674566185375712411656) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214846491) (lf 98965375664180) (lf 8560262124484747264048) (lf 2214846491)) (node (lf 8120606761) (lf 9150548923247225389096) (lf 8120606761) (lf 8120606761)) (node (lf 12765696389844703002650) (lf 15033204832) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293443) (lf 8191020978444014092300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 73735) (lf 3309887) (lf 7231916391796985692180) (lf 73735)) (node (lf 127005875364007) (lf 123154631229530) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561454579844) (lf 7896071253637961613364) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805726957799) (lf 1103463281693196296) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 3285391) (lf 7674755344256643710998) (lf 5435957261)) (node (lf 130304007577741) (lf 918820090991296540) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 112162400469046) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897103) (lf 5903588682303826657288) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214780937) (lf 11275427880) (lf 8191147092427720228900) (lf 2214780937)) (node (lf 12148170915) (lf 8855247895680004816936) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 9150539929242110165056) (lf 52232641470535) (lf 52232641470535)) (node (lf 2040053) (lf 7674593206973476683784) (lf 2040053) (lf 2040053))) (node (node (lf 53328528777233) (lf 123154631229498) (lf 8191291226307494019142) (lf 53328528777233)) (node (lf 4094124085) (lf 8264952087519248678956) (lf 4094124085) (lf 4094124085)) (node (lf 53332690001951) (lf 112158642569292) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 6125012663782550487052) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 7453340366678639755276) (lf 155659)) (node (lf 12013838499) (lf 14228217940) (lf 12013838499) (lf 12013838499)) (node (lf 96114251522628260181950494) (lf 8486367059599694495788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 1035945568885227606) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 352267) (lf 3440973) (lf 7010456384819777716246) (lf 352267)) (node (lf 2751766537) (lf 8456536075) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 8855355988668131672116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243941) (lf 1103463281961631756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5570256915) (lf 3187075) (lf 7453277323980437848090) (lf 5570256915)) (node (lf 12819243183) (lf 10469802012) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 105559827677242) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 7453151213295266594824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590957989897477251082) (lf 94564040146955) (lf 8191291208715307974694) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 8486367057400671240232) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 13690945612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117028512710705334) (lf 8191210127429340741640) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597579) (lf 3260715) (lf 8781325800401094754324) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 16107266160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567408) (lf 8486457131592242069548) (lf 12953567408) (lf 12953567408)) (node (lf 6913040483) (lf 1035951066443415642) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3490135) (lf 7231871356900223533078) (lf 112711552835717)) (node (lf 128104984289417) (lf 7822176177757792567324) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495239061920055308) (lf 9150548929844295155764) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136905372803241) (lf 1103473178237517846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5704491029) (lf 136348770959367) (lf 7969786161343779700768) (lf 5704491029)) (node (lf 91882494582086001678942224) (lf 9150593952646429409308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 116556688949306) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 8191029983444245594120) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478020867438799912972) (lf 954862086109429812) (lf 8560262121186212380714) (lf 10478020867438799912972)) (node (lf 450613) (lf 918826689671823400) (lf 450613) (lf 450613)) (node (lf 123709622509781) (lf 123159664394326) (lf 123709622509781) (lf 123709622509781)) (node (lf 16376496348) (lf 5682263784414951669772) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 7010501419716539875348) (lf 9463472261)) (node (lf 56628540203047) (lf 116554944118795) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 12080070708) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 9150666047623862812768) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 3506533) (lf 8560145016600784257046) (lf 1433745)) (node (lf 26941055131661) (lf 7527082315773431414812) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150620987438333214772) (lf 5436465223) (lf 5436465223)) (node (lf 130857723248810) (lf 909823889604427824) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1237015) (lf 1035913685531148316) (lf 8560262115688654241824) (lf 1237015)) (node (lf 132504104607889) (lf 9150359772062875484200) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237829) (lf 123158187999296) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007219) (lf 6125057697579801018376) (lf 2007219) (lf 2007219))) (node (node (lf 2080595991) (lf 12214255627) (lf 7453376422963449479230) (lf 2080595991)) (node (lf 991297) (lf 9150593959243499175976) (lf 991297) (lf 991297)) (node (lf 15101305037) (lf 15435874404) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 6051207673089068548108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 3547567) (lf 7453367392674450538516) (lf 1122439)) (node (lf 8486322024707362447494) (lf 136348770959450) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630687883331) (lf 9150449850652492824628) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288167) (lf 1103472077786349576) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 3408241) (lf 8560262110191096102934) (lf 3288604689)) (node (lf 1062946280693907596) (lf 85768618328092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 123157516910646) (lf 14966972615) (lf 14966972615)) (node (lf 13503584177088541540430) (lf 6493884492663606050824) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 5972877321) (lf 1080956277062172683) (lf 8781695104366632828964) (lf 5972877321)) (node (lf 1482805) (lf 100066832859176) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 8855401031261475225664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 6494019600652427411464) (lf 8523817079) (lf 8523817079))) (node (node (lf 87046201075363972919820304) (lf 136348502523962) (lf 8560262142076933308496) (lf 87046201075363972919820304)) (node (lf 4362575917) (lf 810742499382820908) (lf 4362575917) (lf 4362575917)) (node (lf 69825364451407) (lf 1117004866230616140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 7969903243938975268876) (lf 548899)) (node (lf 15235080355) (lf 1138778) (lf 15235080355) (lf 15235080355)) (node (lf 12886466734) (lf 112161729380396) (lf 12886466734) (lf 12886466734)) (node (lf 123710025179297) (lf 8486511197877514797142) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1400971) (lf 3178833) (lf 7231844335302459260950) (lf 1400971)) (node (lf 7046832169) (lf 1117019160754192486) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 954862083089530932) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243881) (lf 1103500665357533196) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013707411) (lf 3416479) (lf 7674755346455666966554) (lf 12013707411)) (node (lf 16040452267) (lf 10470015004) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 105561572507706) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657386792662138928) (lf 5682272789415183171592) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85772310036618) (lf 1080958477897957420) (lf 8560081977201117233194) (lf 85772310036618)) (node (lf 100617327796375) (lf 112161460944936) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 131955086458956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 7453376393276635529224) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 7305604288900155785236) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1106046) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 1008900881242652716) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8456536154) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 8191102048734865047574) (lf 7527046280383705464964)) (node (lf 1044931881915957384) (lf 9150341751067296202780) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323589) (lf 1080962874132348980) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355080093864) (lf 1103492969715548186) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 99516339626131) (lf 810733704162213916) (lf 7674701306558673305632) (lf 99516339626131)) (node (lf 106114751783081) (lf 9150620974244193681436) (lf 106114751783081) (lf 106114751783081)) (node (lf 963886882651390098) (lf 8456454202) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007735) (lf 7231817306008113594376) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 98965375369268) (lf 7453367408067613327408) (lf 121506840682645)) (node (lf 8120705079) (lf 8265096200508301541416) (lf 8120705079) (lf 8120705079)) (node (lf 123159866687700) (lf 136353804124246) (lf 123159866687700) (lf 123159866687700)) (node (lf 14093884496544902529086) (lf 6272559594774731063308) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 7674584206371291693076) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 1117009263874179083) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 98962086772788) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 126452293746788) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433735) (lf 3424615) (lf 7674728322658879438870) (lf 1433735)) (node (lf 11068316686594672508964) (lf 8264952078723155656732) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989323) (lf 12214288438) (lf 6375989323) (lf 6375989323)) (node (lf 1974509) (lf 1044931878828441648) (lf 1974509) (lf 1974509))) (node (node (lf 84023517546408279781031942) (lf 1116978478823964700) (lf 7674593222366639472676) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 98967321215016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406084) (lf 136352327729216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 7453223270889304653832) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 1035927978913873974) (lf 8191264200311683235902) (lf 6375596055)) (node (lf 34638710399003) (lf 9150666016837537234984) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832738461) (lf 131956831289446) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 7010438364923710062604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2751602697) (lf 3162439) (lf 8781532965983954173972) (lf 2751602697)) (node (lf 2751782949) (lf 9329164378) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504854511622) (lf 117659824472116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 1103486371437723656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 3506545) (lf 6051252716781923729434) (lf 10805715085)) (node (lf 3288719403) (lf 85770363158556) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 136351656640566) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332299202606) (lf 7674476113383164837896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 172041) (lf 92367432777739) (lf 8191147093527231856678) (lf 172041)) (node (lf 3557072917) (lf 954855485616898088) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 8486511185782886891584) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 7231916385199915925512) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454609) (lf 12885426187) (lf 8781650096957661364312) (lf 123708011454609)) (node (lf 4094009373) (lf 819749698637578284) (lf 4094009373) (lf 4094009373)) (node (lf 105785658223678075989245982) (lf 8855401042256591503444) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227927) (lf 7231844329804901122060) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 5682272796012252938260) (lf 1204357)) (node (lf 1351717) (lf 1106020) (lf 1351717) (lf 1351717)) (node (lf 35738356260897) (lf 123156845821996) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709890896033) (lf 1117010363385938006) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 8191075027137100775446) (lf 80999653353768227677749252)) (node (lf 92919941079177) (lf 131950724497520) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 1103478675661520916) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3539325) (lf 6125057710773940551712) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 8486457122796149047324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653840) (lf 819258) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074417) (lf 6272568599774962565128) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236557) (lf 98959939239943) (lf 7453367404769078444074) (lf 18143888236557)) (node (lf 135801968320663) (lf 123156577386536) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 14227816532) (lf 5973401685) (lf 5973401685)) (node (lf 136905574121688) (lf 8191264170624869285896) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 6125039689778361270292) (lf 2483101701)) (node (lf 99517413499013) (lf 112156897542155) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 1116987274044571692) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264581) (lf 131949851967578) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385041) (lf 3408225) (lf 8191120063133374562326) (lf 385041)) (node (lf 10994466657705893576714) (lf 7822194192156302082076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 8486511179185817124916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960203) (lf 1103500666968145956) (lf 16040960203) (lf 16040960203))) (node (node (lf 117108525670533) (lf 954848891969896476) (lf 8781505950983259668512) (lf 117108525670533)) (node (lf 97318390276241) (lf 6641602578033813061672) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308436063486623812) (lf 1117019159478976570) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007699) (lf 6125039683181291503624) (lf 1007699) (lf 1007699))) (node (node (lf 990879889489084564) (lf 1116991671687872519) (lf 8191264192615101841456) (lf 990879889489084564)) (node (lf 4362510377) (lf 963862685274521640) (lf 4362510377) (lf 4362510377)) (node (lf 136354476007636) (lf 15435874394) (lf 136354476007636) (lf 136354476007636)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7969741118750436147220) (lf 13221666949)) (node (lf 100617059377319) (lf 1008923973604081750) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 1116991671687921716) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 1080990362862747750) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3342697) (lf 7969885235038023893014) (lf 1187857)) (node (lf 130304007577771) (lf 9150395794262824747036) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 8265006136212335362102) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 1103509466550960216) (lf 16175177901) (lf 16175177901))) (node (node (lf 963870385950048390) (lf 819747500218302504) (lf 7453250307880231714852) (lf 963870385950048390)) (node (lf 3959857203) (lf 810740297943646248) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 9150503900445091135552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 991349) (lf 6494001586253917896712) (lf 991349) (lf 991349))) (node (node (lf 53330676293663) (lf 105562444922938) (lf 8560262132181328658494) (lf 53330676293663)) (node (lf 32439015923739) (lf 7527082324569524437036) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 16107159664) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 7969669056758351577100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79174032212100) (lf 3293511) (lf 7969903248337021779988) (lf 79174032212100)) (node (lf 26940786663433) (lf 123154363039840) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044291) (lf 126455917625396) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1103492968507588616) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 3539315) (lf 7305631313796454940698) (lf 11879456905)) (node (lf 3154468903) (lf 864776897073512476) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 8855401025763917086774) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 5903624711100845686792) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972959241) (lf 864785690750451723) (lf 8191210143922015158310) (lf 5972959241)) (node (lf 134152566751396) (lf 92367432925224) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415255) (lf 1116998268758032448) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 7969786148149640167432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1008911880453062800) (lf 1080969471201902599) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 69823350956087) (lf 1008900880973905964) (lf 69823350956087) (lf 69823350956087)) (node (lf 15034212558) (lf 1117009263874228308) (lf 15034212558) (lf 15034212558)) (node (lf 3162395) (lf 7231862344203410636812) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 8560054939110678544396) (lf 286725)) (node (lf 2886000675) (lf 13691347020) (lf 2886000675) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 94566456180780) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 9150666041026793046100) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1138699) (lf 3342667) (lf 8191327227616722354196) (lf 1138699)) (node (lf 3288670245) (lf 131950724382820) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575865442438) (lf 8265060178308352278580) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266164902) (lf 1103509461182251016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3449251) (lf 7453232287984164061210) (lf 1204243)) (node (lf 7449600047) (lf 117658213859356) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 12885426234) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317645164718) (lf 7010429355525432049672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 50031738740763) (lf 954857684640038923) (lf 8191264187117543702566) (lf 50031738740763)) (node (lf 4228309031) (lf 864783493472190504) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068439) (lf 1116998269160849472) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 7453340364479616499720) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 3162411) (lf 7453160227091591118868) (lf 1597575)) (node (lf 55528894341157) (lf 15436177510) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779502624) (lf 11543756844) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1013431976446263456) (lf 1080981566769725526) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112710479126669) (lf 3539285) (lf 7231862349700968775702) (lf 112710479126669)) (node (lf 97318121808009) (lf 756690503197851676) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920104516) (lf 963869283015376948) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905372803303) (lf 972858891627593748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946329107) (lf 3473791) (lf 7453250305681208459296) (lf 1946329107)) (node (lf 62126769446953) (lf 1008892084881145884) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107619411) (lf 963886874261880890) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 7453160220494521352200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478020867438799962132) (lf 12080021515) (lf 8560199070791429079082) (lf 10478020867438799962132)) (node (lf 1107989974220062870) (lf 11275321384) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288981) (lf 136353669906516) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 8191327221019652587528) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 8191075026037589147668) (lf 2483200005)) (node (lf 810742502202318980) (lf 963886877818667092) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161600707) (lf 7896026217641687826484) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219358924836) (lf 123153758847072) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 81605370723245044590002182) (lf 3391845) (lf 7674701301061115166742) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 6715425576528734748700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898083468) (lf 1080962874132430900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040681643) (lf 909820591069544490) (lf 16040681643) (lf 16040681643))) (node (node (lf 954862087519248530) (lf 85768618082315) (lf 8191264183819008819232) (lf 954862087519248530)) (node (lf 106114751733905) (lf 774711500924616744) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311307530389) (lf 116561118134336) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023669) (lf 7969714090555602108424) (lf 2023669) (lf 2023669))) (node (node (lf 2214846487) (lf 864791193341919286) (lf 8781623053369664536624) (lf 2214846487)) (node (lf 991285) (lf 92365688356904) (lf 991285) (lf 991285)) (node (lf 12765696389844702937114) (lf 131956428636256) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3326271) (lf 7453277320681902964756) (lf 188423)) (node (lf 6715398561535624495238) (lf 6711623691) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561924366468) (lf 8265006135112823734324) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407277777095) (lf 1103464381204840456) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 3309935) (lf 8191291199919214952470) (lf 2214731785)) (node (lf 130303739076749) (lf 954848888547131420) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 116560447045686) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574799) (lf 6051162634893771505672) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 270359) (lf 92368305684520) (lf 8560081973902582349860) (lf 270359)) (node (lf 12148170899) (lf 9150395800859894513704) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 954868682575216704) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 7969741112153366380552) (lf 2007253) (lf 2007253))) (node (node (lf 53330676293661) (lf 9328951354) (lf 8191327255104513048646) (lf 53330676293661)) (node (lf 4094124077) (lf 810742497637990444) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701903) (lf 8855473095452583051340) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3178785) (lf 8191210129628363997196) (lf 286731)) (node (lf 15235063971) (lf 14362402902) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 8855301941074556616748) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457250336) (lf 1080981565830021206) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 3457357) (lf 7453178242589612261398) (lf 614411)) (node (lf 7046766629) (lf 9329164388) (lf 7046766629) (lf 7046766629)) (node (lf 12175202411205714526218) (lf 9150503893848021368884) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500755045) (lf 666609718919331852) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 7453340374375221149722) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1035933474257109050) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 7674512142180183867400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 94567328858156) (lf 8191327237512327004198) (lf 85232590957989897410068490)) (node (lf 93696104730988573316399126) (lf 8855301938875533361192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 123158993305676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3309867) (lf 6051225691885624573972) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 16644104312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953567392) (lf 9150539918246993887276) (lf 12953567392) (lf 12953567392)) (node (lf 6778806339) (lf 1080987063388209242) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552966797) (lf 3359067) (lf 7305658333195195957270) (lf 112711552966797)) (node (lf 792726454291169416) (lf 756690505345335324) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724082885) (lf 963869284760207412) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549880550) (lf 1103486372377247766) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5704687637) (lf 774704900767711243) (lf 8191147090228696973344) (lf 5704687637)) (node (lf 91882494649641645491159056) (lf 1008892086894460956) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916691) (lf 1080981565829988410) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 8559964864919107715080) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88521223397525) (lf 954862086377865268) (lf 7453340386469849055280) (lf 88521223397525)) (node (lf 8120623157) (lf 918826691416653864) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043093) (lf 14362116182) (lf 136903762043093) (lf 136903762043093)) (node (lf 69826975227999) (lf 5903624713299868942348) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 116557561495636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 918833285130829876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1080987064327864416) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 3539301) (lf 8781505945485701529622) (lf 1695889)) (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1035926878798266420) (lf 6376005711) (lf 6376005711)) (node (lf 130857723052202) (lf 1103492971191943216) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3691175955) (lf 1080949681536499740) (lf 8781650066171335786528) (lf 3691175955)) (node (lf 7084346957107568115856) (lf 774711503340535848) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510599237781) (lf 12885721152) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 6272631650169745866760) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 12214951990) (lf 7969885257028256448574) (lf 4228112411)) (node (lf 991273) (lf 1008898683964227624) (lf 991273) (lf 991273)) (node (lf 15101304989) (lf 16107044964) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 6124994649384040972300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3178821) (lf 7674728321559367811092) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8456454151) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664488512300269574) (lf 864790092957876276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608413863) (lf 1103473177297993736) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3441009) (lf 8781623039076013375510) (lf 5436088337)) (node (lf 1062944631225090188) (lf 1035913683047759900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 12214632502) (lf 16040714439) (lf 16040714439)) (node (lf 13503584177088541540398) (lf 7010393326728413020168) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 729111) (lf 1080956278874701864) (lf 7453250308979743342630) (lf 729111)) (node (lf 3557187621) (lf 9150404808059149271080) (lf 3557187621) (lf 3557187621)) (node (lf 122610110882003) (lf 9150548936441364922432) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 7231889363602151653384) (lf 8121147495) (lf 8121147495))) (node (node (lf 106113677893777) (lf 136348770959418) (lf 8781623070961850581072) (lf 106113677893777)) (node (lf 4362575901) (lf 819749694074175532) (lf 4362575901) (lf 4362575901)) (node (lf 105784551419033653416149022) (lf 963886874530332756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 15033491552) (lf 12013887651) (lf 12013887651)) (node (lf 105565935550638) (lf 116559775957036) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025113761) (lf 8855446079352376918102) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1663115) (lf 3211601) (lf 7453205264187376533526) (lf 1663115)) (node (lf 57727649128457) (lf 126453166358630) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980291) (lf 8265096207105371308084) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 1103509461450686476) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3441021) (lf 7969903251635556663322) (lf 14161191059)) (node (lf 12819226791) (lf 7896161312436369653788) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 13690830906) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792259289136) (lf 5903633718300100444168) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10403070090) (lf 1116987274916986924) (lf 7453340383171314171946) (lf 10403070090)) (node (lf 105015642742935) (lf 116559507521576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 136353133035596) (lf 1777753) (lf 1777753)) (node (lf 136905708437736) (lf 8191246156226359771144) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1089541) (lf 3506477) (lf 7453178241490100633620) (lf 1089541)) (node (lf 99517413531813) (lf 1138814) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1117019159478976602) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 8781397859094644441110) (lf 7527046286980976582794)) (node (lf 1044931881915941000) (lf 756690507761254428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121510062301325) (lf 1116991671688183860) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465768) (lf 1103472079396962336) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 117108525670547) (lf 85765799510023) (lf 7969849211738563002400) (lf 117108525670547)) (node (lf 132503030849705) (lf 1035913684658733084) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 1117015860944044090) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7453178234893030866952) (lf 974947) (lf 974947))) (node (node (lf 121506840682637) (lf 98965375451188) (lf 7453376415266868084784) (lf 121506840682637)) (node (lf 450601) (lf 954855486690852904) (lf 450601) (lf 450601)) (node (lf 1117015867454570708) (lf 14362329174) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 14093884496544902398014) (lf 6493920523659648335884) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 8191093040436098662420) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1117009265149542484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953868503918561476612) (lf 1008905279020417076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 1117024657037197412) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3457383) (lf 8191237156723686408214) (lf 1695879)) (node (lf 11068316684945203691532) (lf 810733701544968220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731147) (lf 100062269489206) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 1103509465208782916) (lf 1941709) (lf 1941709))) (node (node (lf 118209782145171) (lf 774711504212951080) (lf 8191102056431446442020) (lf 118209782145171)) (node (lf 8855301943827497287824) (lf 7527082322370501181480) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9003002018649834406036) (lf 12885934144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 7674584199774221926408) (lf 1859763) (lf 1859763))) (node (node (lf 6375858207) (lf 1080963975187660854) (lf 7969930293024530235454) (lf 6375858207)) (node (lf 33539064422427) (lf 1116985075021316136) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927826794610844) (lf 136354877866086) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227913) (lf 7231799293808627335180) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 7969885233938512265236) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 123154631262304) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 12080332852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1103489669972656136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 3359091) (lf 6125039693076896153626) (lf 11879456909)) (node (lf 3288719399) (lf 105563585773596) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434573) (lf 12214845494) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584176538181550126) (lf 7969624018563054534664) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5972860937) (lf 810742500255236140) (lf 8560081975002093977638) (lf 5972860937)) (node (lf 33538661720085) (lf 92365017006120) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 9150593972437638709312) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 7305703361494888349704) (lf 8523800663) (lf 8523800663))) (node (node (lf 105563922071696) (lf 12886040640) (lf 8781695132953935151192) (lf 105563922071696)) (node (lf 1564735) (lf 864785690750566444) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 9150548947436481200212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277079) (lf 7305631306099873546252) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 5903633724897170210836) (lf 1335429)) (node (lf 55528894275619) (lf 819211) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592305) (lf 11543543852) (lf 4362592305) (lf 4362592305)) (node (lf 123709622460577) (lf 117656200708182) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 8560009908611962896406) (lf 81000833945388945089052676)) (node (lf 128104447402149) (lf 136348502573176) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 9150539922645040398388) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 1103490770289606676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 3359103) (lf 7231862355198526914592) (lf 12013756563)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 16107044922) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 6493929528659879837704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15944730714125) (lf 98959939239947) (lf 7453376411968333201450) (lf 15944730714125)) (node (lf 855784546461073558) (lf 11275108392) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 123159530176596) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 8560199052099731406856) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 7231844334202947633172) (lf 4630585349)) (node (lf 810742502202319010) (lf 1080976068271767559) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13624713411) (lf 819754092120686644) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 136347898544218) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 3440993) (lf 7010555464011580047382) (lf 647185)) (node (lf 10994520702001000833034) (lf 774704904525938716) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8117504253868195217548) (lf 8855446060660679245876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906660555) (lf 1103509463061299236) (lf 15906660555) (lf 15906660555))) (node (node (lf 117110136348821) (lf 954848888546885643) (lf 8560172043696106668064) (lf 117110136348821)) (node (lf 132503030833321) (lf 774711498777133096) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486623764) (lf 126452293746746) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811091) (lf 7010483398720960593928) (lf 811091) (lf 811091))) (node (node (lf 990879889489084556) (lf 1116991672695062580) (lf 8560199074089963962416) (lf 990879889489084556)) (node (lf 532533) (lf 8265105207707556298792) (lf 532533) (lf 532533)) (node (lf 52232909905947) (lf 16107044954) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3211583) (lf 6494019607249497178132) (lf 13221798021)) (node (lf 127005338443943) (lf 1117010364392734806) (lf 127005338443943) (lf 127005338443943)) (node (lf 116561924366530) (lf 98964502691892) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407277777123) (lf 1117019159881777254) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 3162479) (lf 8191246163922941165590) (lf 1140957193)) (node (lf 95119232770189) (lf 810733703289798684) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 864791190724673590) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 117659959222406) (lf 864783496760524840) (lf 8560054952304818077732) (lf 117659959222406)) (node (lf 3959873587) (lf 8264952085320225423400) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 954868680830386240) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 7231871349203642138632) (lf 958565) (lf 958565))) (node (node (lf 2214830097) (lf 1105978) (lf 7969930296323065118788) (lf 2214830097)) (node (lf 94905178124558541550665770) (lf 7822230229749414133804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 16644030584) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 8191029985643268849676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 756683911430455428) (lf 3342663) (lf 8191264177221939052564) (lf 756683911430455428)) (node (lf 57727649128487) (lf 123154631475296) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023109831) (lf 131953475846196) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 909801899774525448) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940553) (lf 3252619) (lf 7453205266386399789082) (lf 14026940553)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 1080963973643976758) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058063) (lf 6051198663690790535176) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 729121) (lf 864785695783780396) (lf 7453376409769309945894) (lf 729121)) (node (lf 134152566751380) (lf 105564391079976) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976631495) (lf 105561572802624) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 8191147077034557440008) (lf 7986667575) (lf 7986667575))) (node (node (lf 123158188531856) (lf 1116998270033264704) (lf 123158188531856) (lf 123158188531856)) (node (lf 69823350956063) (lf 94564711350316) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269340878) (lf 8486511196778003169364) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p40467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b42983c4cb00ca4c1a9ccc06508e11fa63f480c6a72f031c3f2890d112a140296bd2d7018d1fa63f49395a65e01da3d7c7af24151fbe3f780c687b30f641ea920a8f8701943e153938fca031a9c8c0c70fca243441d938f884a0cba123c24704a123e648a88f90e894e363938356a7170f6c2035389a65e20fa9c3c423065d4e163038504a5e34bc412a53838f62102a431c8e510c54e06170937f8e4e0d4a9bec2c9069d4dee1868418a5cb005c06392e50f7d4de645c882ea6ef15ec344537580de15dc0ad5371839e022c9b8487391fe21ca9b9c20b05d921fe434887ea6e3101c0c48865117220129b7c7e7018d4db6187872885770f6c15d536b8a4e176c2e252c380e24b0a9b4c30d08294d9e04682baa6cb4af408981c290b3245442c536391ca20b29b0c2bd013a4d7e41788b90fc54d763378486a6b7024407b82e126311f1e3e3889ca6b3076421753578616099a9aac06f25bd1f3e3e788a4a5870c2c9615353924622c648a88b0920b241c48253518fda031a9a7c8ad118624a2450c91511414d36413926906511ede3bb85e30f6d4d2e9648430a6930134079923ca68f0d7c20183e0a59303d4964485787c21f463e88856923f248448f92aea68b01440405343986617ac618534189ca036a99fc4f10bf94cf60278080a61f03cc987533b82264af299cc0c725ca20a299bc90d104d49d60289274a66b106c1975333840e195c12b533191fe207a997c8ff0fad4bce03380c725e60552996c92110ad4cae08193298c3e07fa993c82925fa0cb23efc90f0fbd4c96966832ca4171d143d2920b11ed4c8e98f87b6a6431d74957931f8f4a482c48f531da3fe231298dd2570c85245e48b87a4a633015c058407d80de013403e5317811a01a41039309057a207498ac90f10514bc6978881ea62707cc218531180d24c2203ec0f300f94c3e048804d01614bbe026804f03811f2643f87c7818e1f243f747bd9036208c3de87c70fa621f497748798fd2031a3e1c0c70fca1fa43de87c30fa621e4977d2ef00ed4c3647f8878a617208c45c887ca613081c1285307887611c2982c04d00de01f296cc06d25b14c0e21d856708ed4c06027923ea45f014491752ff813a0ca43ef92fd921e20f297dc04f01f6021297cc09725ef137c06d47f591fe1fd297ac0ed084a4b3a979c7f525e323fc3f448438f8e210a977c00908e14b2604881b325914bb64728802a5bb4b7440d52eb884a0ca2974c90d103501ee036807a8fff243c3ff52e7921a21d2972c90f0fcd4b8e18692e18852105296bd2d70fd9064e0498192a5bf04440ac47f78fee239441052dd921a1f4a96dc0ed259d4b66026807ca5af093c96ac7c710454b4e18b83a4848f208c06387c70fd908fe11f801f048d065e0498196a5a3081c12741978232065a967c329259b031c41d890d0fc94b2e1548430a593015405852c7819a1062962c071062e4b0e1048266810301b404052c180e20c5c104826891e31c543e6c7cd11e14afe3b687b5240348043c9521d80a6487295ec093032d4aee2768620a5730c6c20a47998ece16bc3cc52b7842608543ad52838baa4a0a3e7c7cf12154ad63b387aca5530d2495452b383c61832958c185034d4abe3b69292a55b1e4c3ae92ab8f96240a423c915108d4a963b492a4a553076421847d18fa2244648887a4a54f244c30552a586c60dfa951c78525214a863068913917a1f2e3e589130f494a7e94a860ca53b083401a529b8c1a1d8429088bf114614fa94bc7650a5616bc94b52998ef21eda94bc13f0aad213e490884ea52b228448a88bca5271e7c3db52918eca1e6247dc8fb0e89202640488a3920e228a947c7650d4e1e043cb528d913e22be49088aea51704041a7528983e618a2943c89f115324844544849920e2122942c34d0672036a941c1ef014e06fa940c749242149fe18982c690df115c00b886f121a1eea93ec91f124223aa28ec60b120a241c45f45158a2a033c28e527b803a00c423052798b0a15fc09152778b9607e293ac06d05560202939c5cd03f149c61bd81150285164e222859286fb1da41be526f828600bc121526d865a49ae40d9269921a20ea933c0cf03f1499607d807ca4c721ec930c8e50fed497e241925d8cc219ac3ad525b81a6035c01a52598ebe191c92bc7a51192241c48b420d841a083c3ad525580e6139c24052538f0617ea928c06d020601f2927c0fb03ed49363948731061e492e27880daa493173426152478e9e1d542c752458f021e6a921c4cb0a05183e2ef860ea48303ec0fc523f81f648f6036807ca47704440a252398dbe1eb23cec7650f3948de30b923589c6146a919c6b90d661e043cc523180da03f4153807ea45f01b4155807ea45b04041aa522b90ea243444a5229861e1c1a2c9c09709ce126a2c6c5930ea21632913c61d0f5948962c7858d0f0e488a90ac097087e4852911c4e1244301cc21e8482a43f138428d521d80da03fc03f521b8c2e138c2fe521980da1384241521780da03fc03e5215895e137c24d521389c21202908c5d50f59483e2e1920d8f4a22bc905c9211221482610882c6a40f240c463c915118d0b5616a88358f4a20d44798918a40b1b7c901c5cd0f59480648091ff9242247a0c8c121032147f6296852f006947ee108831104dd47e63d085db0a4e170a3c9c75d0f25) (ReplayFast.packedGroup 6 0x56e037815a8abb1d9c2ae45598ece15622aac7670aa9156e3b3855a86ff1da41bf43838ed20e0a3cbc7650f2d1e6e3b2879a8323024c0c8419581260652242c0730909121e0398486890301cc24051fb888a4952840c0ff245d208e029923e900701c48fd446b836648120bbc4b90f59031e18d934080fb11ac0639179235e443c8cb82f70116081c0bb913301da01f480682cd04f610943eb407d82ee44cc03e817b1f0d1f5e9a682bc82ef465c103910f011646bc17b935520d605dc80680e3059a01040cf936082ef4d54835910f0fae3e1c8d7806f02be200c0e891d50aee05dc8e94803807609f4074808b05ee01a40bb91d30af615dc8e687e723a91f5e07a9304818f11ac41180c70fae200c7b89355105305d48304803a6aa0be40468803206e441c79b8fef0076081c074827d059a4e7415e4803811a4d5417c81cf07b6200c10382c1105623fc9684803811a400c82d82cd0212067c15f88030311031e41180c70faf44348b88159a326022c1ed8303040e1f5a063c82308d6031c88581591ee1209e0bd9126903f18e401a481b8dae1eb20acd16f00de056408890610076057c13e8069039e022c17c881b02ee468a40dc0e90af615dc8cf91a50fcf13643f440c7904611ac40d80c68faf0b0441588ff104d031e9ca80c71e6e1b960bd90fe818f01bc37292df018d1b9617c808d040e0f6c160882b11fe1f5c034810926c6066c7a180e904fa00ec03b40c785f2023410383db058220a4487883d0fce20ac47f881f039e01a40378f0d208603a413e8423018e4c249c384c90c921c2437290810e0e033497e8158a72b01bc7b1912502e24b7c82d481b904611ac40d9394a5a30be4413c81f00d20e1c9ee92d09037081c04682f900de0564017801d020e046c08893b51d6a3cdc81b80e904fa00ec9ce82bd06fe0b241658245220910061038069011a01dc3e9890d1036209c968840105814e76034939ca76b03d40489363033202cc05881f90dbe17343d687490da14e56411846b1ec6441c03781590222416c149803b020e00741ed81cf01d20194761808d240a06640c493951001481607a8091016602c490281f8a5fb041c00e83db011a0be404882c126c620a40cc890f016220f49da482388d6208c88692fd22e14e2e0378158a5fb464c181808b040e0f6c1608829121e217c0e792fd070e4f6c9c552fd80de4f5c0ac8199020e4d8a411c46b25fa4edc411912700de05cc0ac811120c14fce01b805122ba09cc16992fea76f0be40468207104601f49db8fef21fe0b3415e8829121e20f413d882ea7d74fac0ce819b1f7d4fae7fc819f208520be17c882ea76f081c046806905f20f6c160882b11fe207c1c393ea905f03b421183288fc70af4414882f121e22e441e87e30652027420d93b6a7df0e1c9ef53ed859a0b2c7ff5363811a073c1ed936303114f5e216924ea5fb0be48b79107011a073c1ed8823224a03b403e9003059a067415f882f11721f8c40293f4a4cb4bf4414482380de056400e87ed80de4992235d3d708d645e48d7910f232e43143f6816722651fb6103808b05ee01a43f6900d059a0af441588ff103e0e2c9f547ed840e0bdc034838b04f64b4440f88ff1056058c15e906b05924b22235c46b221a45c48c990c10116073c1ed810b0606081c1c682c1105220bc48788b910be20149c58189083607840cc924f225511ae17c934927e64fb488590bb200a022c0e7810b071a11ac8ae84f702ce449a27bc051247d11ae071806900da080c13982d30086093c411881b117224343f687c50fc61fe441d80c7002e02840aa832d086611ac27b855f233e484c8d053ed85f2023410393ef27da423a9fac09d000a06229f7c207011a01a417c838d27ea0e34103808d00d20be41ed93ef05814fd67f782cd057a4fbe9f7882aa7e70be48b791072162400c04681cf07b6042c16682bf105e22e44028189033a067c892930120b54fc636f84bca7df23fc40f93eaa7db0f6c160882b11fe207c03482f927b24fae13d92d0a7d3008c0188482a633023404882c1057e0814164931922a54f9e30f851aa7cb18540fc448980e612229b1c2c110074d8c40153d7a7ae4f949ec93e71ec605ac8584865917221929f3d3dd27ce3de40b590c0a7cf107c9ef90bb02d63dc29efc30300d2073c9c593df25a14f7613d93dca7cb3e1c0b590c4a7c7107c8c953e18606073c1ed92d1081a4f7e40f88ff10c14f761408f78a7b7107c210912aa7b30e1c1c490b0a7af3cdc0b5908e910f21a444353d58fba1ff648687fca463014491853d3854204040388082a7a308241205339a6720b029e7c053242d4eae03493aaa79b013492853cb80a2485a3f5c7eb018d4f2608284e101b54f1e08293c589c6036a03fc2ad00fd4f0e39386b2a783013491f408580a60ab404253bf8e1e14029dec6150b214eee97387d2a773019404787c9260d4e6e032939aa76f06640fb535d80e24d729dac2c906514ece21d8492a5e34bc406353b185fa4b42441c90f11054ebe04a830901b54eb608080daa7570e1c12b47e580ca031c3f2890d0fa601dc0038246868b0d1406d53a9820207e2934c7b11b8517d63d885f490eb49a443a44618b5a11829d3c0f7274b01c418580daa747106c20553a1870a10629cfc6030be54e7603b932f10554e6e13e832f24d6)) (q (ReplayFast.packedGroup 6 0x4c8441f47ff820607e2375c0e3059a0bd40468043040a0af43eb882b102e0efc11545ed85263d8a25dc44308821d6a20ec05705ce12ec05a440d82ea3d8a0c6c1d1099e21e20c4d3491ec63b0c0ba846b20b505c617a82cb008e05661028375057a08ac40b882a80fb01f41c2818900d205640b891af221a464c7668ed120120bfc1ed81cf0116081c160882b105a4c5499892ed10c6095c203840d0eea1ffc895819d01c210740c6936f0bda1bac763d31f0f651ffe8d782070bba419c17f83db070a0b044159331049e09c497d93dc8bbb067c1d3417182b2062403e838526c205c48cb9127073e17740bd8f708bbb40148938423221606749c3915d01c6073c0458ec71d960bdc9f9933323520674211827b01c60bdc003801326e20f540e7808b04aa4bc440e882125d21f7c3ff88111076027c0c581ed123a177427d817f254d4d36460860aa35319240bf91a324ea469c32786532352467c277934ca66709ec21182f700d2093c41092d525d248f44089351107603fc0f6933312394e1e17b827301c6010c16992fea6c3062413d807d031205c48858159200a038c1c293871ee200e49ca9360a733040c28b5361a32e40141cf8f7127c600e407182f7070a093c100820322ba4d8497f82c902ea4184088805b02b61e2c1d0837b04894d860cc819f26c241829cad2d50fb201da9c9c89111ed4e1e07d9385a6c645749b5c05124794d8e07182f70086080c169824f103a4ba43ef883b013a0ca40cc841b249d05c60c482f702b201f41c2820702e23fbc1669363057905c610382f702e24d8e415933104f6093a414d331260905c616082bd07b60b34806415983124d240b891af02b244320b8d34902e23dc44138ec908d620a29a6c57b090d11ae02a846a82e306249a4807d269a05c47c3817b226505c610382f7070a05c413e8f431e6e108c1ed930910bf0b0498a885e82e3081c04682f700d20e14982881d10424b5498a881110c60b0415e83db05963cdc87f910501d205c42118165039240dc205908f26a204449b0819903da05f42f3911726ea44629b0c11124aa4d760ad878b07414d3610382f7070a4d347c3827d260a207498a82bd05924b249abc17520d54d361c293dd040e0bdc982881d262a0b0415e83db05923cdc964934782ea40da999c4f923410e9e0849276873f0e7c3a983a6a6330954402d30b08e1062603e8385220e45e48b7917107b60bfc0c49003059a0afc4168863083e4c220c4d17922de45c403e838526923d8c0c4880182f644920c4d107039e0f6c98c81890366416a0c4d10707b6073c98c819905fe0424400818926e220141909379057d4c6607a82ff03ee4c6420d9323905a218c20348018076441c08480e9039e0f6c0cc818910024c8699780768faf0bd43eb52ff81124bfa123c069048d4bc603492f0a62f1e7c991525f80e6497a981c04f24794afe26993b8a5330bdc9cd47bd80d61ef293bc2ff26c549ce03493e08577023415d526f81d613fa490c4cf2709247617c93869237023c9d945f589ba17d248cc06b2665245626a9302921f1e7c990490d8baa49ca483c5d324ed23fe02d926e80ff01cc03f48fd80e64f2247dc4cd273123ce17e931691d31e8c9a348e78f3e4afa472c79f253101de03280768b8f1e842e345c38f42170a322c75f0c8906260458188849f01a412740a18112028215ec08d0579062e045818a831f022c0c7447380d611ca238c06b08e10276044809c891f023c247446f80d611ba23bc06b08ed11d60358474831b022c0c6425380d2094a12bc06904ad0946034825084ab01a412a415580ce0552246c08f091912460478490813f022404f44a789f6129a1bcc76306f1150e3b085428a831d842a0453f8ec214fa160c08d0581124e04784928f671e7c3d943df8f460f7a2e4c7a10b9117163d085c487c31e8c1f0453d8ec214f23dac79f0f691ee63cf87b8857f023415f46478ebe191a320c75f0c81190e3af864291bf241c47d48d5920e2352455c9071155232648388c8911724544454807922a201a3e0c8ff0f81236647f88d890a723fc429481791fe205a3f9c8ff0fe5230e48693928f7724343dd4881921a237a436c90d1101043e436810e909b21b4426483990da20e2406c86d1019230646188c0916b230c45a48ad918622b2452c8c31149224646188909017230c40548d791e6235a447c8f3111d232e47988ca8f8b24843e248d192422342434c86911d1237643488dc913b21a444e48b99172239a46dc8b911b5206645c8818916f239445b485591ca2152408c8e510211efe48787be90e3243c4384815921e20523d2c91d0f4923de48d87a48fe324643d2474591fa1d123e2c8f70e89043e3f8810e802f1f1400b47c18f82005a3dfc7bf002d1eee3dd8016a6130f6c0e782ff080d4c1603493b0a5fb03cc026807aa5bf13849ae52d180e24d5a94bc7a126d51ede3cf87b6a4ff174c94b47998f061e62938c09524fd49163b29244a4ab016c938521380e6484a90fc0ff243d48de08192368937025c24d40b9812202e205ac09101690e063b4838084cf01c4133426f80e209ba135c07104d509a6038826884db01c413642c7812a0b1a904c0952411155e3b38556890701cc241415f80de057a041c06d010502ce04880b28163024405840b7812202da0aec06f02b9) (q (ReplayFast.packedGroup 6 0x1c943d653d785c61eb28dfc61703fd46f620d9309070a4d549ec51bb8e4e146a8dbc5d10f593b36214830d01ee4d6c02b82e11d99469e21481f681f3416c964805501f20b943d651938dba0bba8b8c30d278d44ae0a2814b022a0df2886c707218318cc368506781fa48f2804c43508dd3b260208ec89ef31bec06d4ecf8abe056a766c0b506aa06dc36d87ac8fcf03f496c47dd840a0bfc084804724ee1f740ac407d80fa45c488691931d9e01a417e808b0fce3de49ee817b030205ac0ba912b23764304833846b26aa0444804838526ea056c06f9305237a15ec96a81d11d9a46da3f3d17127ae45c43f380dd234e44ac0b9930320cd469e06e919305fa4d248d347e7a2e2464c103808b05fa4d2480487e7225607140b9817f02ce067483391bb2182010c088937522c6056c8de92750af646fc8db865309b2091a3f3d17105fa1f9c91f53e180de031a9ebc27104ea4d148b151b98c92120a8dac15b006212028d3d00901ca46e49e791b5008a4c0491e906700a2458c764c2cf02b11f9e027805120ce458c0c4c19f008501f60c4806905ee01f4764910b011609ec8d38f7101d205ec0c0816b02ea449c8d190bb20c211ac088900502b64dd401c857b234a467c0e887e6a7831f4c03b5385897611928d3c27b2216022c17b8069270a449c07681c502e605fc0b39061234642ec088815b27164dd42bd8385234a467c26c935125e24b54329824f234e080c93a915ca70b4f0480280fb04f64f5c85d938501f60e149edd38b003a48f29ebc16327934c0483053b98fa20f7a9dbc251002a11c29dac4f120fd4ece21e8480a4970e1412a501787360e4c3ad501185ee193c38686f09d6b0c6c92547e388a608ba3ebd30b08e90b9e36a86d080fb062417b808d040e01f416680e3057a20ac998827b0fae0ecc982407d83120b9c7f7827b0fc601f40bd93491e6d1f8e75a80f508d640dc0ba92d91e6d0b9e046818905ee01a43f180ed038a4ecc13d817f02ce05cc80a8fd91f7e04449c5815b26ea0e142bd9017260a0b9c80853b38fc606249a4817b038a03b404682f700d209ec0bf816702e63e6c7938f0d02224e2c0ad9375070a15ec7ce930505ce3e5242ac8551041010e1678042a7630d741ef539d8e121aca9cdc4a5013d4dc62e885568313441c0c4916ea6c3161424044b789c2145a0dcc7210f5903e607c81b9096e02ca937c43d0aea1202936c03308c546be46187ef0fa621fc8d7407d80fa43fa902c20d048146be03b800908dd46a63b287aca32f0bdc327870d24da09428a2c56702a941fe18d87069da304d411980348fc7062413d807c82e310f4244407d83120bd403e80e91d4205c403e81890fc6040c074820705ea3b449cd907f059a00e415e9321105541fe034808d030205ac80a8fd926aa04441c29375260a405c0c6d33103193b4610382f520fe0b34768933705793b463e980e9007201da208c24f070a10423f1c17100fa06248a280e9040e01a417a808d0fc606040b590151fb24d54088838502b64dd4982857b202e4b547689010a28f154423251458312081c03e87e302e241fa3f1c0e905ea023416680390fc541fe0ba8fbea0fb07fc8d781f682e301f4074818905ea05c4750c08d02ea410c034818102d6451484b81112716056c9ba83850af6451c982914109730744173d2d51d9905c603e80e90312081c04680f5232e05d407a80e900d20bd40468ea103024dc40b5907d20a6409c02b9205036e05c40ff86030c3e185483d907f0f5a074426782e7118602d444a849d24dd05c67508057240a06dc07a80e9040e023420d87d70f5a0b2420e906d007e4e741c2807725ba4c1203ec189040e0bd4046807d02e23fe416680e326c105c625c80dd01c63bcc9b58fff02e24c047df44b9840e0bd404684b923523bca25cc0fb26d612e29cdc20705ea023480991a9859a4d8225cc20705ea46a49f684b880fb01f49a48f42a6e3081c17a82cb081a12e615e83b302ef20a4415407d81ea01f407893c11cfa3e642358f0d02e23d5402b9205036e12e43d6407d81ea01f40488189278239f42358f0d02e23d5402b9205036e4dc416480b502c63c9c0bb806f093a01a417a808d1f324e741c29305104a4b54974889d10764ec47d0870f09a20cbc9cd8502a7630c6c06d84c909e24d440e88f9ca73b17b49c5539b8c06106c0ff5371840e0bd40469361857a1f5c41593310766093a9afc43508e112e617384b901694cce06e923ca64f0c6c97dc4ef01b54a9e0ff91af8b9e07028d4c08d081a1f5c1668ffea32f4b240d982c90fae106c0fb518985ea4c9c15e4ed183a23b3626c93508bdb00bc08d837f048906260c485ed052a0a1c8c4927522a506260c491251d9a05ec7b14ecd831244940769349200606742128ecb859a0bd404692ff000e1f5a04ec6d905d9010e0218205013a4d7c15e47dd85920664987440d811a0b2c10287d683130bd403e818920060b34071840d0bda09c407d92fb20b6067c020809d0fba4cdc15e820522a61bae028807a881b400c37591531d96416c27b840c9d97400c9808f6300721bac8a980e3059a3b0c765841b1da20324065816b216204449aa815b07363b34088805b24aa07ec91d852b0b9616b4106875b0aaa110c01a4ed1807207dc766c199013a4c843f04ecb8072038c16682f50652) (ReplayFast.packedGroup 6 0x38496c8fee831b056402180bf0176037407c82fd040e01f40c683a7097a39f473d8e7f1e863d8c07081e9061a05fc0b38ef31f3e3e6c793809100de04449f091712716056c7d08f9d070a0e4c1cd855f0ae64c143ad881d104218ac98a88b7058217bc2f983dd07ae16fc3d744bda666010a1d3c2fd0fba48c406e8083247a09c40269419074e0384a0d418d82b2010c03e818d224a3d0c0778f98831b4e0406e92d90fb905660ac818d26023cda0c6c18d02b3010c06e80f905fa01f42ee8f37206e48c4882804704ea208c0ac8ec905923fbc98781b7009a494425e45dd8086037407c807d0bba4b8c33846e5885207fa338c2fd1ec648c4928804d010609c4a0b45dd80fa4b8c021807d01f2177407282fd1ec648c43388fff04ea505a338c07d01f23d8c3388199036e3b0a338d3dd249d063607c807d25c64c047b1404380860634372818d008619c407c46778c76207a338c2fd050205ec75044b98ce219dc3ad440182ea05ec821418d808603e403e8101031a05d481b84b9222a10040ff861f0302445a200c2fd00d202342148f87221e3fbc140818102d60e1c01c9117211e4c1408892d526ea056c88c84010af64d4426c9112897305d481b84b9101e4da4887480f8972040417e8069011a07fc1408181070e4c1488b92d50c2a446426781d726a112e617e8069011a10a47c3910f1fde0a040c0816b070e00e488b908f260a044496a9375223210042679350831b01f402180f9101e12e49b4807d01f2010c40784b9031a04040ff861f10bf1c940c091d289730bf41038069011a10a442f8281030205ac8e990c502224d540ad9375070a15ec8ea9305097247320c6c07d01f2010c40792e302023e5417e8069011a07fc39291d1050206040b591d3218a18540c693548e4b0a043924f9585fa081c034808d10be4744140818102d6474c862811126aa4dd40c6c38523aa06349824f8782024b240d9805505ca0b84059912b1eab174495a480fa5c6203a416c17520f5203e17e940f26ad062610382fd07b60b044168863039e4fb2021c0f905fa081c034808d00fa06240218f371e8607143ee880f020a3d8c0bf8167061a3e6c793811126ea4e2c0ad8f9d070a15ec7ca84d926de4d4498a92d5057a4c1448c82c904e23e8438f83529d9b174c3d6480f838a0bf41038069011a3e640bf81671f363c9c08893752716056c7ce83850abe133c303936f26a2230c3f5931525aa203c45b82c1260a17bc1e4818503d920062c2815a8fbb3d0c0b98f0c808701f407e80f92606010a392c2fd2829010e02190ff02e640da021d23101fa0bf496c93eb074e010c829817322410e9e7df81731ff1062607c82fd040e01f408087dd03124c0479b8e7d1d9a07dc0ff819903663bcc91380430e4a3d541718f63061a0d520c4c101040e062479b8f0d100206641d3842903fe187c0bc8f9a900304048d38f6283130bf49188189206e4414400819900864f347f7480182f2445c30f9240831348c40808801031210a40ff861d25b207020c4d3cd03111f7603e80f905fa081c3ee93011e6e3b349b48f6385fa081c7c3941107b6073c1c383c926453b362148f8710bf0f6c42f91bc8fbb01f408080f9040e01a42ee87dd1e6e3c340b181791e4e3e6c0378f6303320e9c2148ecd254d3d8e08093e503ee3e7421481d1099e454c7c347dd80fa03e408082fd24621f7481b9105008e09d40ac8ec910460b247f7804d261e06dc25ec4bd01691f7603e923101f2040440087dd031210a495347dd8fba01f2761c07d25fa09c40269231020203e417e820720d6042493b9169008e503405a8823097b1b5c25e4801a46204043ee91a703130bf4a0b9413100240340c491689003081c13a93fe8fbb040496c45dd82020bf47cc911520f648c48b5804704ea056476482c92026208c987804d0fba06dc05a91d1097a0c3421486db06a903e62ee8f6301f22002223c449088e1d6a07cc5dd1ec63b0c03e905b01d6037c8c1900302ea03e282dc5dd1ec606048c2816b216201f40ba905b02224dd48c3815b0af645fc26c910703a2157c032942725c645e2a13c08d05fe454c3f78015267321fc23745dd80fa03f498185dca2a7023417f83db2671449607e9302a0fb173425e45dda0b617740b991248bbb01f4918915320b6441c10280fd0fce400c2ee9179085241f296ed2dd04a1509645b85f2a8470a04982540f85025052835c207281e41aaa10c4e10905507e0a485d3037d4cce0279332a83b14ac2aa541b9ff23b248905381a70203840779012a7033fe407291429f3f09c413a82831eaa4e047cf5419a08603847df5417a82a41ac8068ec922d15056103940e874f3e1c1d38f0ca82709d482953dda7ba4c3aa08c2071f0e503e1ed838702ef05dc160540d840e0b2415e882b26624c141c3815922d1502e2778482a8131f5c129540786c60df2a02d30320c14e36082938ca80713b424454018fb6227428253ff9ffe177482953fd836e1eb29fdc6d70da13b362148e7d061a0bf40488ecd01b63d542648275082207447ce8eb509da3e847ca865711e64c44164882506aa21a438486f0a7f3006c03d441185fa081c046806910f24cc420853f7861e1c741a953ed88364fb29fac27100f54fce1c39304a7db0e1c20353e380de036a9eec33b25f94c8e99182c0a7b3)))) (q (q (ReplayFast.packedGroup 6 0x422c0bd8f14a2130614848d09107164422a35c0d10056099ca34c6ab04dd519e23284bea8cb0d4c2185463a0c250e2a30c5b120b5517e1dd89cea87b1734a1e545d812e0244016801b0dae5132a2dc4550c8151667e5838b1fc9515e10e9258a8ab229429e54538baa130aa28c6d10da61b54383544f88c6156aa1ec6db2879513623284c49097232c425544b812202541a1942ea8770244049943aa893172c2d68ff8a88f135c37a88b926a1511681d819d1f61510ea2189670d1e25a2a21c6970d3a2a0aa20c1a1211550fea1f8221044e259aa1fc95b044626daa1ec09701221434261543b8b9e07cc0df54398b4e50de291853e92832504096812b135d250649a812f1281507e290859d0a7d4a1e3bf81530b3a04b42b592870a7d229e42688a6a2070244014801b0126507c0dd5101812202540498fe322020b3488154358cbe1d6aa19c091012643dc81881a11fc950c63f887cd0e2550be36e82ec91e323c43f84a018fe2232c32049db8446445a4e3ca0113b60fec4e34a0187f2100c50047d789a61f5aa16d31f0f6925be34e869912dd50ae11b82eea85348c42184857830a215aa13c51b0985506e014938aa8331f3c29f541791be24927cacf95122d5056830853ca8271d743c989032823231c3e5873b0c85278e2ef89e2a81f0c441088268a81b0a6c9e854058616082414d8268a7ff016405a53ed8f96248c9ac4217842e08643ad53eb916222f430653e1811a0bd49a853dd89e21c1a9e6c209053e09a29e4c06904061eea9ddc4d70876195c23b53818cae11d29bfc08f09aa230a9b7c30303ae21e2115c277040608aa2f9c6050be54d663ba87b4a6af13bc24353538e4e138428c534786120b6c999c20b058d3e0601891cd23fa05127b5cf6b1f020a048bb532981f61baa7b5c29504f60a4c7b553238d323752987c6930d1e373a48fc91f1201207e2e785ad0a56207a96cc4a1093e3eea96bc7150f9a2422955cfc302da3eaa953d3530b894a7e36986d70935438e08180f51f81438687090e30c9e42ba3d7c4cd0f5e11d2418c86910614a6e02d8148a4ef19ec137524f812a0c4c06d51d58b26474e36b86cc823f047c95e51d180be00d28e6c6350f121d6a8dec3410dbe02a417651a785ea0ca49329366a34b0bd410282cb0579468e26d864d08e1468606c80cf233f09a48cec01f00f5461e387832ea30b04640ae51838aea13b4243506b89ce41aa8bfc30b05420d4a8bcc2e506b303dc05a435186b203341a85171885e06d43d6516f8baa02bc0e15169a2d245ac5b3869b199145ae34f869916c145a6668914996ca1a746635127a24e10c28a3c4f12451450e8ff87b2a283317c1f88c06a2670fdc9ac5127a2e218a2684cae707de3422890c599253544661c490b2a22f18b432151158a42166429f51138c5a1b8c321865d221f234446250c58a424312885c5210b32178c94f853ea20f231c32151058c1a43fe4608928a18b16643db853f1146249285dc75306fd42c62e587ac8297172c2aa4147829600740a34807900e22f284bc1130329423e36a87aca0d7111424144678ea24a4222fc45f0042119a830c8a511ed416e3c19290a0a7223c25450438bbe183281bc21d0705405645088c70c821cfc29e50138f161652806c78b074540161a4872aa00714ac2ac4ff98a56155a7d0c36307013e7e3b487ac9f3b07cc2174f9b8bbe171a7cac8a30a7d3e1e1a484309ee30c4c20a4f63901a1e927a1c871112d0d1611b940686670ccc1a241f183e2036a79bc13f07013c9e449883905ad3b262d187929d870d0c2184ea1a5561e4a73fc3430e5939ee0478089104d217e09f8382905b0cec216482789f612a240fc13f0aad205e36c87ac901f148c2e447f3862610623f3c06910fa4c3496a8879001e09423f1c08f09ae230a3f0c09101ea036a3efc7e1039a1f7a3f0c7e1211a075488847e183a6073c0eb90908fbf07440e790ca8fbb1f7c43b47d788761f0623887afa77601da392c10327891b960338567122a498c0aa46718ed2090a2f7c03f01d20a5c03b45dd8c661b2a203d35110ca101a2dfc5cf0385013602680b2897b04649c54401823206521eec6df09890f5e385864d0de10e9e154937e831b0d3c1aa871d0565062608f8194810b03f40424159847e09041b2837e8143039402284a5014101f63c886a480eb0b2c1029188808701f4021916f00ea3dc441380751ee20a040c0816b02ea468c85d90610222056c9ba855f0af646948cf84d91f0e401401c80df00ee1f4c973846f086610d48ce813380ba451a03ac0fd00ea449c0b9940480eb04cc8d0807501ca1f9c8024133a60203f4830817902c6468c85d861f24a21f9c920801d010607fc9c5815b055a0d243c58797038214542e885bc80eb48c48ae820300d2442c8d0827500ea4f2207cc08b00d20c0c0e792d680eb48c48ae808b0212011c1ba8823233a1f9c802819f094a027c3f087f3102e1f043f18132808701f407c804301ba02fc0ac807501ce03ac06f818921fe450c7fc8091080205ac39290972266044418693e127c64524270938b02b645041c2855f0cae1f5c982417785fa081c1ed838d02ed06260c681891fde3e1c9a3418983123e1c0c08725202a403430f86e483134b8c9ab885f03124ca20c6d0131f0e20b20acc04301ba05640c68f3721fe) (q (ReplayFast.packedGroup 6 0x149475890990c19053e0a8814f25c93cf6013801908ca05ac06a807300de435c86894950d561ab451193dd0cae436a04fc9d500e201bc8dd855f013e3cf40b594b121593cf64e5803f01d601cc038806f02d60edc8578077099a10d4780c7d325ce11ba04fc07100da01cc037802300323d8478d84cd02c6059c7808f3d028a06cc0cc8ee901ca52c47af8435008a129423787dd013d52c6013801908c952564e583b712c146ee2da90e6a1e3528c039807100de272ca4a87970f0246ec51190b521be194c878549582a6283c8bac7830f2d439e8ba807100de439c875918f07164a8c4e5518d8a4214f28bad17512c2439c948806f00e6163406b80d50f021e743568707141e46345148a230dc628d28c0c785293545d6039807100de439c2c69495230245d485a549580de01cc2c682811e8a283a8f2d1e50f065252a57c78323d14e269c4832ca3cb52548f491e4a92b283c2d08a16a3d301cc037852b0b21479650485a7142d46ee06b87830bfd3e5e0fc90449e8b01cc037806d1f4e3cb42b18f9693ab3d14039807100de01b4873858d13aa3e9c7968f691f2e0e2c2b192a313a527567a289d525214636039806f23ea47a42b190f2a2eb158c50749d59e8a439c06b80cb0f021e143ce917512c21ab428d91e5292a27528bac0d7019601c41408293231a46ec8ba50e781ae416c2ff4f1782de3c5a7a2d0e71e8952b680f94a902e652ae0b38ef8a95301bc80f806d294f3c5c0b18efca03f05ec0ba816b203d1fde12b87f702a9439e06b85fc9e8b3d143b280d70196439c28b91b723e3035c065851b0db6145a873c06f00da3e927a2c06d0eca01bc2da87830f2e3d147d280cb01ae146c28b890d03713d162da87830f2e439c06b80cb1e8a146c3568961050201bc0368f2d02ce3d22873c07100de01b47b4816b21693e96873816b1f49479632480d701aa032c03980710a361c1c8c691e50cae47c2a4ac07100de5252a52d14311754d36949934d1251528e3c28796a943006401286df0489527ea4f83ad076e2562a4fc95d0786266aa4ec5d50289526e038806f06c60e92a4cc38b1395426646f88be9e8b01bc03690991e52059c7a2509982f605ac84c5497877e2692a4ad18d0716439a338c67105dd08be101887710fa205496a88db045e094c1d786a2a9270ab40415491854201ec00f8266a91f107c13d832ea91b0bdc12353d58f7a09429cdc57b02b5042607281d1033e17049cd93d50211522e1019489860a0942a43c4ff26434c8444c5485a4b6120aa41c6330da5520633793cca8ff033c0ff547d8e0618cc33f547b86220b7436a8352a8f310fc24d41098212067c0c55477a56e099aa3ac41f052a0cba0c7c5c1031d042e0e6810b02a951ce03381d526a151c6298946f889a1d6aa36c115003e0d940a1546785fa095aa2fc1d302a94cee1e483bf16cd2c6e3b49238935b06fc99d85be927b24f4095812f163524f656b812d193124ce4d68933025e24f24d6c12d025626b2a2cc06f02b600a406d544180e209a401580da94bb026c1fa8a5ca5bb1dbc3c951098a5643563c5875aa183173c31250bd8eda1e4a813c73f0a72191280ec7ab1fd306fc0de805501693f2e3f8888f095929fe3c5858a94cb177c2e14a638dbe02bc1764a5d835a20242a04a5b812e02548604a3b885a0c7c38a4a398d661e5a4c7c8c911dd262e0488095067608dc1744989a5ba01da4c2c79f13e124c649889e09287227c454856a9263506c4e7894328762614a308a391316296c49880970052006c04985b3028a2624290812d02a64a1c80e90270b82263a51cd43b127642f4a30943b283628ec0c28a3914b7292c9484a3981260244a2c809b0052006c2d9814521aa186c30f8a38948f025c048802d0036519a51cc01b012e00b404a809328ba010c2328a3902a629fa51dd0bd28c250ec04b80950126010c52592910b66506c048802d0036119452385cd0c32296c51d81531fad291ea2e8a469497034c0688097012a1d3c3c09450948f506c04880290036051452d8a4b1476026c09681531f552916096941e930b250ca1d89cf28be265c4aa89850b9a1b5c95a945c930b506c06880910126291404d8a6d030a3f2c1c484191fd1250ea2f8a331436261452389cf14ca298c4a1910920b6165c3d18a0d142a148ca204a47939e2994531894322121e8c4c58a5d148e0f9c2d394410a46296aa20c7610122024c95088f703b222940dd9433824a14fa884c0910126174c3cc81c1027e0eb44d9494394c6299485e89cf283650cc3cc9109128550ce49d90bd139e506c0648029003607e40a290d5030a2852884c0d30126296c2fc9108a1ab024c048945928660e2ca20901c94c7298c3d58a6521aa1e5c0688097012a1b3ca36871d22f951b606980d1012e02548864a6394ca1d9453187ac930b0f9c4c2546b8c5a1d7c9054a638bb243543cb946b2836034c06880c9005a025420c842d06a61aac3838483253e1d542ca8a62a8d70344391917d883210b286ac78314c7296c52e85df14c529fe0488fd7140d29965328a7e9faf43547ed849f1fad435625084a321a929fe4e7855f217a506c06980d1083217fc53f50bd81a200ac137946b21231e043cb4a7f812a024c8488a7507b6054c85e4a75a1960e2c8be4a6594fe29942f18a7494ff176c2f58a7e9e2b) (ReplayFast.packedGroup 6 0x29060789186947b01a49b745f3899e17ca3d7c0eb0f5d28c607692ea8dcb075437243d789b60f5a515c27f232d287e0718eca942303fc9814a0581d64afa4d3c0e9253126661f492b093230c2ca48498d8b9a291a0c7c1d1031d261e1e6933a930b1d9c884422b807a08aa4bec4db2701251e3479322927f04149a9492f861a4eb2490c521250d0e9e08283a685770bfc15d491d81de248248cc0ed12392456269891a8beb075c2fa489386022462446c06b1229222602f94b4891b132c24645258baa149241cc5cd28b920de07e917e90671a3488b480d863249da03fc0fd00fd115e33184568b8f16bca5745378f462612255c3112411064636a8191145512a6354848286ef195c9ea42d789e206be18a80da835313b493741a589f6182a0c8c191134e20cc0478089011a1b640d281af0f42263453381a9044e115416b8377095506a60d286d9011202344c68a671492089c79381a886ef20e444941a58db21764045808f07e20ddc0d2888886ef20dc36c8833011e022425581a908aa261a0d7c9a7032217643b1808b011e06bc90685c6835f269c3b19393134e20cc0478089095606a41bb8a488353023c0448833095213d425584511cf6286436c87ab0116023450886290aba052c96481af1fde1b047f341a5915e171c4c64191934e06444198763011e02240d286d90a6e20343f89053101a1d8c0d487f0901b0fac1f8897c8a6f1e7c3d08a72835328643d584f50c422844419808f0112223c2558a0506ee06a44fa437788aa287a0d4c3c114a906464d38191143206964198e7b111e224c41c8889115e1b640d483f1034906a6045808f13323e6c4c641a58ec61fc43cf8089011a26644468a8c8323269c41987ab06ee188431181d9020607cc29b81a9011e022441984f50952224c41c880d093a1eac045808d0db202dc0c88125034a251c49783f1111b089c16b41918116023c04485570aba064490a8fee8a6f12744d38537028e1b6405b812f011e02240468fb50d823efa1bbca1103520ddc50f48378db226421bbc59710661d8c047808908aa12ac446888f1192228c2a1853d0e7a409c1bb87f0835320cc3d5808b011e022404686d9130e29341f8822705ae20dc4058891095213d431281d903e606a449f4a118b2e16cc2d68a1f0db228f45188a1113061dc41f88227282528f634c8a30941707cc8604a058b66287c22a8a0a906720cc36b8a3c906720cc36b86d5148120ce41989830dbe2812419c7630112023411383f105ae20e4a6d808d0112089c1f882d710662324321868b0d1a1a6451290910dae290aa6ec12f283d536e39d87a4a9b329fc9aa54d78d5642424edc69113b55356017801d0485534e104826aa9a3230c008846ea99f076c12954cd8eae1a1294fd29f0d99532e07493d4a9931d641d252c385364b0aa63c43508e520be165882ea7ab076c9ea5467840609d41274d09840e519a57ccd0907c60fa457c4afb87c60fa457d54c58b96155aa61c77b0ee21ddc72f54c182f23be234ac6950d261a7c5d04695974a1a546eb54bf879a0f1c63054bd9ba21a7c5cf54bb88aa2e52a5cce0508aa37a2a5bc68d0d32375a987cdd1261e37324c7c98f0e2903ce1018303049d0136079804ca96b0aa416d94b384160902a58c75b097652b631b8034a4031db490087b2a95310f4909448d886e127c24654958cce502aa44c303070e4bc2090c121257906be0d78190a7bb03ec0414459809618fc22c53118dae18e424b86caa5cb4b949888ab9044a2afa988c22104462b5a972caa31566089c55251e9869e1b741ab51bb83620652799c10103ee07fc1a783570b9e3cca226c09700de0e741ca92b70eb6113401a502b841209ba22bc74f0e921d5415192b7061609a2072cf1102d640aa022c4a5008a039426684352376402443b930d10e2226422b85a709fd46ee252804501ca16742d084571e8613fa87ec59d0b4243c62d18e00a1cf014c91e50db81fa524a86bc0830102033c0108480a1a3195ca4450af8ba2156a856c5230a793bf61018efc9227244c30846198c321eb284cc2f725e1042602481088f8f16f42dd85d10a56156a281c7c70a053fde101824e9fdb1b8c32d47cf8f9e1e4a7ccc207048d3cf617e93109e671b743d64efd84e6523277acf9909463bd2772c7550e9e1642758c76924211a1e3c391e88d071a1c3a7868294073ebc4eac1c71f551eee3dd90fd033e3fda3ddc1a103363fb23bec76d0f65149636f80af098d13e601380190db6118a1b0c3611dfa3b7c0ce8efa86c30d84772819f1e650d860d0819b1dc50936113864683b7005400387c0813f18b4320406380c6460404f81da849701bc03694ac83b7008c00c814900de01b450b8a09134a277c3b0812f0f460f940ed901f295652a20edd0e70b2e053e0ec92a0813f01bc873807100c60e7c1fb91810b5e283c4d289df146a1d8c1f28777262d018e03190f113aa272c50b9495075a1ab44d28a2909f6280c2e886d71f3d018e878809f00c6053c0ed89cb12c2288c35680d500e601bc036838b1e5a3c949ee86571e61076e3558960829f0edc4e54063a1ce16d44ea80eb21e2027c87385970abe24ac50b89cb14122874a4a82710d561ab45118a290efa0934125862d09f23cf43b0807300de018c01f845300ee053c3e992e711861eec23781db06c2))) (q (ReplayFast.packedGroup 6 0x585e3c38680ac2b18043115613985e167461856119a92054c66c560f8b9e1eb2b06c4b50c51582e3ba8e2098db261c6365609819a105ab03c7532521581621e8484ac070ad49b582b0ac031a7434c8ba2977b14845de55ffabbe0df2a38c53128e2113aafec4551b2d57ee00d81492ae5566eacd8910a8672284a1955f98bb2282aafbc0cf0c014c7e1fe931f20a557d622a8d8c8a1f148c2938df68a0f143c28380daabe70eec1e38c48829f053c21755f18e224c92af7c7870eb652b631a94acabdb227c29f55eb8c6e00d2af4c45b0ab5579e02f846300660902af2d34f0ad517163a185c4abc70f3c5b455e18776310a620c3cd18815606ab79580abbf08cc11d8034abbb1e94426812f06f1576e23f8688abb314c48e655d781e21c3c17d9324915722ac2b55535844e54d2aeac4551b29574e22a8d8ea9f30fdca7c52a78eee149c2f592a725252d1e1128b46aba34e2c2c85105a20a4a4aa9ad53517d9573e2ea9558ab9b1d846d051f98bb607ac8fc55cb98d20fb45f353eb87e230228fcc5a127d647e2ae4c29f0f2d571e1bf805b27a1559e2e99566ab8b13ec48955c3877e3262a52d4a50c19383e2ef85e31c1d57061f69316a8d30abca3482b6ab7f056c1d24d71877e35c2adec3eb07e2302aaddc3bf1afd56e61d68ceeab6f2d5494bc3b7188522ce0a9877f0a4e176c94b88b30ad54bee03992faab6b353c1df8c7aab670efc63b55b187d60fb45ed55af8976118aad6cd4f07922e7aad5c455215a56a6a578646ab4f163c2c884ed0bf956962d08d9aab4716746d6552d8ec2169ca9655a18a621d6aaccc8a32b31567e2109316ab33566429f559d864a23c2acdc8af0b895666092837eab2f178c9b75595ab16564e02c81c0ab23236c351558f864a1c52ac6c12f2871562e0de81c101ea02d2ac4c5a71b91509e63c85a718e543f6a5f8c81077e3552878c091012e032406994269e4f43c479385ab21fa37da878d0f12b123722878d0f11be156262cd8dacab0f056c1cf558580da01c415a558389f631c2ac0cc4b076631b2abfcbdb07da3182abec3cd18c955eeabd8cb90bb632baabdc5e30bbe328aabcc5ab0b4632928b5c0f706a545268b59148aa7b54f463755778b761552881c0c903fe440aabac5a31b5955ce0498091038155c60ff81beaadf0efc1e383ad19c555b6227803493b30eb44ec556b89f636faab4c5e30eee3b1aab3c52b0b5e1552ab2c6e30d261c4aab1c4ef0901060e0c185c8a48b1aac9225561844e0fc492c555f83c65422959c5e3256555760f192a0a28724443ba86e30bc6450aa6fc52b29bd22ce45588b2aab74e2c2ca55598db646a2705c5df1c15555e11382251691537e2d794deaaab21243a0c74106f118de3c486370eb538662f585df1c31554e2ef890ea9c70f1ca7155518eaa1d44aa8552d87da54b255fc3f307e22afa5a3c227168d554613186889c2717ac709554f8f0e1d6a620c3bb1881553622881250ab552c63c494b09cff1b7473f554b844e30ba28ec51d2179552619f82f0a8ab515446655478a4655162908e10a417089c1128b408c7b18f4905554388aa5052aa0c455202954fe097853eaa7b0f2c5b441ad813606b2a9dc0f5016154e61fa8bda932303f44c8553791b621f2a8bd517119953862cb94e0aa6b08945a755338bc61ecaa98c785074154be1a4842ca6db4db4398552d83d6244aa95c789074950563b09414aa4f1d84a9388f6aa530fdc98b5487a90e0de2a93c8a529b954961a4872caa474a1421855218f0a54621a5c34b066e036aa8fc68b0e55547602b80b8aa371d4c3cb546f889651baa8cc6ad0f2d02ce02b80b2aa2f22942a155158b7a29faa89c2b7009a0bc2904c4df2411356e1df8d5aaa231a9c9915061a0c2150aa87c5211f29543622a918caa171e1c33f55098bc64a82a83c59b164954162ef9316a9b353642c655038f021a22a80c7870d1153fe1f48acaa9fb061458654fb8d3231faa7cc7770bd64c5aa7bc3bf1af953d60f18afc9c17178c70554f3a9e631341f18c60a9e70fac1f28d06a9e307cc4d654ef87820f145c954ed8042090aa75d2bd038153a619d82f0a9cf14c401a50278a8614f41ba9026a9cb00c40108148a9c70f3463454e18f0e162aa6fc7830b15536e13a865ca96b1504a57c8a5119952463aa874f0b15523e371869311cd521e3a1853ea51b47e49469114a8eb040c28d545d8d321c529dccf6303594e4e316868d14014e068308540a6df1dd437187b2a6c707e421853538bbe4a8299dc10506ad4c8e3c0867ea5ff1e5c3ce87830b6937be2ef85e31bdd4bae2918a64a57f14cc3ad4e158bd63852958c11107494a66299815720254a1e02f8464a4ef0f046e8526f81e24e5a906c8af11754826275872c987f31745a883b9187d465e1a082f09a5f0fec697518787f634e28bfd0bd0f261dc46575153914a242c85e511389021a22884c597252143061ae93b8a0a71b8c9ac4aeb87ca0fcc57541e783ce244a7f7c79f0f96240c85e4c5b95b60fa462d4fed92061e4a7cdc34308593c9e2d285991b692b9e1f283f315cd3b4662c83e915ad2b261f783e315913b2e0759486935b173c4d64a8d84763b42539c1cf22a517b608885ec94cf09cc9b14a5581c64bfa526c68d222519c63d3867094931dd47f64a4785f2523a521c2f928e9) (q (ReplayFast.packedGroup 6 0x118ab9ec1a1033a05eca5597211df55cee0b994ab83b2407ca555739872e10aa7f3c08d01163f9ab9bd33129154b3617d92cd1481469e10282cb234d5cd67db8fb1081a3ed2b99c03108c55cc60ec90e701fa10c2b97c0ff01055cb636c9630ae572c5458585df16115ca69c5801d01015c9e108831104cd5c9607e972386160d5ab90c11902b55c7e0278148ae3b139c2228488ae3708fc9e8971986c6016c1bf5717820a0a8403d57158c9e522c41288dd0d4108be329822f08e15c4e3f384712e23004400a8246ae1f1374268860aae1b137437b47b3a6920aba373c6dd05d5179e37385e70f655c2e088815cae130c64136538981d24e2403b57078bb61832294c5290f7d5c162658500ae07017c122551baa360df231ac63508fa1a128a9c5210b36454c29f57018ebe504c39b873526355bfe09f92a4ac330874a035417a82e4a4ab09d6192c2547363b491ccadfb1b5c8d44a3b8dc6445c98e88c707ee23b451d4855870e5af442a83d0adf7103c21656f9870e4c72b7bc261073d5bd63cf942cade718cc34056f1a4121bec36556ef8df61b32b76c3f704920e8298ed053263a20cab75d4d72946200c15856e980be59baa65c2f72995162e39284e10b154bde049810325ed4efe07893be8fd301943f4528d99ce33ac674928d19d95b9e337922088b3127c22c54238716508ab72c4cd0ac640229e2c0ff00da4f12b71c0950622036ab70c4d3087611ba10cc2c704321b2a8a2c1d522895b7e07f86132b115b76038806d003200941a48245055d5b6e19f8244a36f1b6c8db4f4581d201da52cca5900c526c652c89b100c616ea4d8ca5900c626c452c80d70bfe285c0378f450b42297e0b590ea936326c41e38a5eadb3136c101880494c30d741f283e094b3285c53085e30bbe2962b6bc42905695b561c4838721695b4e011801902915b464ec89bead9f087441956cd8f16526ab65c5d9123d5b263ab874f07494f263d192aca78300f49e493c0a83350643c956c78dba0d0c39556c58f12526ab61c67b1c215b069528242949b1dd4526446b8f4e11aa520c2fb14815abe3c196aea2c71b548b14dd5815e375269ac79f1a695afe088815a9f0300cc7c054478ebe4a82117c28f045d13060479446831b0c3c0c644bf89821eac25f56bd870e03cab5dc2f926a2210c52148058cae201486856b98ebe1f2ab5bc33f046e0adaa08c75f28210cc61a0833101b55ad60968f94ad67017493d8144ad63078440456af8b621e6a764c7711d915ab611b837cad57041421856a986ce0dfab53c10326815a961f68325084d5a8e3d183e90f952026291812d0a7e20244cc53ad861e4eb248fc91f21792d661e383cf16b15a862ef88e4a32f02948cb550189e654042fd569f8d9a12ac344568381260244b41569d8122025c262569ba47a0adab4cc1570b225a5e8d5858eab03586cb25550b88fe1bfca85556f93fe0efc4e151b183e63e1a896d12d2362109489b4c41ab0255bc62056958b56286ab49c7570e9e0e8ab48c2590435582e3b6960aad1f19e43ad568d83e616fab45c7890d095a260f78430ad0f0d24b2081ef1f0d597606681fe9c63070c0df8113253538661b592bc9bdf38646f78e30ac47032c06b8516ab4314c422754c38f165682636d4c32c45261e63689872cb92dae1e783bb16d547361b191ccad0b1bf4b3d872c9a6b1e843d18d34a57f17f42ca51638df21b328aec787257d3ffe7ff9163059a4572b41c0c92ae159be04b966ead0314846d54bef87fa0fec5f7567f89c617fab3ec6832c2e47eab3dc309061e1b32b3cc309058d59de37083f711cd59d61dd8cd8ace70f8c60340e581ca05d40b18f2aace317f453f551f8dc2547a9b2d365037d59be21f8034abc70f1caf14bfd87e20f945fe566d87ce0f945f6566b86361062b34c0d9058d219e4348866accf0d0c17853b187ca4ec2b32c44b0935598e2ad96618eb20dfab05d4c32c15597e18b8268acbb0f1c1e78b52a35713b424150d586c643524d3cfa72356470c4d3918ea6bb4d741cf5545a842502c397450f8a1e55146fe565b972e43145ce56418e625904395565987ce0fb468a56578f12586c3ad565587f63352b29c43d2c8955d62d59574aca30e94b27c11d0eb559360668414ac971e2c95f56498da21bf41635647826a00d2b22c36506ce00d2b0dc3692c35590e2be85730eb559062728516ac370dac01a558989c6145a708c31904d137c62d485ab1b3d37be2f18e1094fb37bc6f84a71ab12369a530ca7d14e2176c530553dac3e586aa77d53d29de2f5c1de8d86ac7f1e2c299836b0eb558f62e991fd006a04dc2ab563b8f724d6471b85df1c91514e0579452ac7329fc3c596378eb20e82b1acd470b4a3532896c41f084244b26fdc3bf16d137c66f885eb1bf556962d395a4a25f44bc20f8425227144be8d98421225d31b6636898707862e425b7d63507660f245b7563599c60edc5c84f6b9ed60a6414a82831eb958ce3c2962cac63173c8d4562f822a045c3ad562d86d60e82a9ed53d19a537562ea83dc8d2b1a545d18dd50d2e376ab15c20714e558a61fd9052ac4f02940df562583e2036c05289acac471dbc711556baad63632b10c51b098d586eb0d8d64ac3f16a46a3561d9b4e16746da4e259c0e1674712561b8b3a35baafdc0292bf5586660b859b1831) (ReplayFast.packedGroup 6 0x1a2c3988c8f0e9603ec0f782b5127a09844a3474b8f4e1a2c398842d081e1d2c1cb9602991f1da41e391488e975d9c3a3874d0e960e9403880db191e163c2768590991f1d943b387690e9616f430a8a0b202624f423f894698cb098435749d18d121aba3f6c4ef27c519c6084842d07ee05e43d389d10d1619c439686e111ce1da41e38cae8ce331940bc87470e9a1d9435c86af0ce209841d2815b003a1fb4682467182f2057c33849d198ca04240bc87a70e62274476e4c658eca1d9c2dc49d1878e20de3b48ca70d3232aa263d207106504260bc8109098e1d943b38837025e0efc2de8d652ef618545054837878e0422263c3751d7a48c468241099896042441b8769098e31ec4e8876929f60d24a5f44c782123b643d487a70ed205d4743882326923b5c74b84c7094a31c2625c7650ed232024e8c9d10ece1d943b48c9f19922d9c08081d9024a1d1c3a687a7130e10a40ba812d076e2b746259787201a0e84660830b2ed2319439483430dfe08fc5f5976f1df61a4475f4c6582021d943b4916919a20d4c76c8e8709f6208c2928c8e93a31d943b489d122d231943b4876716b21ea43d38175079e3a1c41192fd1dae131c22a8b5698cb1da41e78b6093a31e9c9b689d10e512b1e0968ac693a35d9c08089d1187f05d40418e8693a31d943b48987085204043a689d1201a4f8c37f83cf0ed25dcc5b049d18eca1da44c3949f2be64a14347869d0dfe2d8a41bc9d10eca1da461f8cad0ece324c0bc87470e9a05d409683cd07762b446328c4708520d2419d81f3074220dc2db8e82987f1d943b383c72ee904260848e63085230fc0b1817513a20ab47334e638eca1da44c382a902ea39b41ba957d195930fe0af815b0e8e58b415189d1af121d943b4812f195a0f3c5ad467182c63aca084c1010e8e1d343b287690ce20a8cbb38e750742310419a810927c630fc06d87670ed22744097899a821319c43b4876505461d1c3a68179055a341473a83a118820cec1a487690eca1d1c3a68e750742310408087490ece1d2c2de86af0c2a282c23f86890b2a13ac25e938b003a00c4058846502ea3a147408e7d1cd2398c0848e769ceb1d943b4842921f934160ba8e82987f30fc760838b1d5d19c63b28769130e1d94338871d0d7119c621481010e9a19c480681751a0a05e43b2876906ea39e473a95e319a539e608080829ceb3a0c7448e750aee1ec47424e6da1b639b2682c7650ed2020c35c8e6d068608fa338c17902ea19c261fc389070e3ab2338c67108521d94b9493dd187e341473c80730d6a1ae423f92849cf31d243a387651ce31a2435a4d058eca1d9c1858267005e06540f985bc987f39d43b287691cd23414b9392c31ce239b41ed8375187d341674487490e8e39bc1c381631cce15dc2bd8e851cf21a243d886571a095ca633887470eca1d2c74197772e5216442c784ed250a1ae2338c02b012a006c048867112615e2e101827704a5555e5af8cbb04462f9261ad557186a08845e557898eca1d9c3b48bb11bee0f14649578783e65a3497e8e6aaf0b07cc31157838c5a2802bc0cda7190204c4589577f8eca1d9c6d3577d9b421a646d2577b8eca1d9c3b48c9f02562c82bb3c1250f521d9c3b49766aef34e2c017826eaeef1d1c3a5806f00e61642bbac12f1bed5dce3478b62aee32d540988aaaaedf1d943b4976d825e3332bb5c7012d4d5da603781250f521d9c3b480db2ecf55cc4a052cd81e24b32b0bc6b92c2d5d963bc879f08060fa4a1657638ba25bf2bb0c33d05e1029605282f09d9b1d9c766575f8d125d641c8875aaebb0c5c962826704260df2badc57523f55d6618b9476aeaf58bc01a57558ece0e94b28898502b55d4e80a8feca4db007c936575180aa02e2ac0d58100694eb627893acae9f13c427485dcae9b1eac0df574b8bbe1df2af2c7772bca4a4aba4c7ab05d95cf6a2485cb0b5a4a5602e85548c1f50e494a860ea2c718cc8b157398ba6156a83ec50d20f95cc637c85dca9530e1ca545637812a0c54b534fe58342066c7f254ab9c42167470254a98606095290ac7512c6d45de3299712a2b3194c181931886ef136c1bb50fb89c2121a820d041052a0a3c1419150a083410413a828722ed41068b3827b22b140f613082b09feb1ab43ce4d6d8c42040c3114d2f9ada34bc7134feb9fd6067c0cd8ff49fd73fac0d090fa9e573cac7de4f0d9e1a3eca81ac2a12e7140c6819819d207d3cae820819d20693c36818819d20793c2e7dd8fb31f7a136c101843510093bee110822319912c1e5458997044e270a409c16702f605fc79544b5805a118a070c1d901c2172c2a886290c46138c3b384b48353085c16340e182e6172cb98973d28922c1c0ec86250c52106c301817b1e1e52ac0d48f0b099a0384b908efb038a07b4409889d09fe12742508f0d1df313a4a3c4b07ae625cf404c968d02f65d24a248f1329522c1c78585671df25c8477d92152e962c22ba4c6132e923c440b48ef8ae9717047865749a892172c30985570a5e056aba3c66904d15d164218328ae870b3417a8328ae83085c93844b5896a10c2846c1c9211912d63d684b52e855cf6b9e9741256a12d42e581d90aa2188c271876708625d0e9ec81050a314ad62e592b4ae7b5cc4a24973cae8307642e586290aa216b4b98973cae670074b99573f8dae))))) (q (q (q (ReplayFast.packedGroup 6 0x120c2af85850af619247e28fc30f62075c37a85f3116e238a7a3c6f104ea5cdc4704f2b8c1e1c2c3868fc11f6e0c3447e4f178cae10d426d84768953157c2c284a91f8a146c26e87b103ae4e7a6f8d3bd0b291996332943494e337c45384d7f86fa4a94681c05b0289301e6bc83bf19892fde3da876d2c752fd68c38d7c97e3340c6bf83f91a752fbe5f78cdf080634325f7c3fd07f6335a2bcc5790ae21d6a2c1c58317e22fdc2018c128b072fbc5fa83f9180d15fe2bf8583256d3b5e078918884db3b5c1364efb9df63d1c0b5909a9df7060478b4ee781be3f6a76cced9059e0b2c7e94ed99f9a0b348524ed7a0560ada769c5890eb53b16b0d900c95733b1455e812f15713b16095812d17bd3b0633d93569d7f0fac9f54ebd82f605ac84a4ebba5b241ba75cceb920f6128c7e04eb9894a127c7df4eb785f21fa2759c0eb264229d2757c28f173d3ab6a5c8e529d57133430485049d2f00842414897893e29d444b8883091d2a5e3d894ee94f30e144494a77893a117a53ac49f2e0929aeb61866f0e5129a6710869d1785294e029807a94a3503ca0282ee93f70c0437941e787de079a4fcc6f92de527deb6a8a7493d72c740978ad893d304bc0968ade93cf279c0f581e31551279e5c481e1156127761fe965493772d4c9058b8a93730fbc1f18ae2936f0fb41f78aba9327407cb9d94a6931703f4873495b89663be21e0c3c112b525fe295954e92f304fc4bc497793d626841f3897692f3174cab94967932a262c73a4951812e0254173494d89f618423d4c5210b3614fa307c60f0f52288434c8a2c8d3f148c096853e8c1f25e430789510f521a7c307809112f214dc049974d0eba0b244b3894d07da1f2c49187a9012e02548b186cf13761b843b689b70f69253604a9163129925463d483cd12a225fa4b3c01b0056259c7c38241280d1a7e307869f12f125463d4944b12a2257c34e89f892ff1ea44c9897f0d3a3e1c4ab49518122025436e942a929b1ea44fc868f13f51a7e29b87a90eba025c04a86d522c61b3c4a689bb12a21b8434f876d1f0e50b44dbc7a9136e1a3c4f383fb13f126de4f483fb13f525e64fb87a9012a26dc347916313711a7e1f783f507d2277434f8978949f16a452849bb8f522a5c3478a8e92df16a4527460f92de183c3d489bb13ef0f1c3d449bb93761a644db49eb87ca0fc44bc496f8c1e1ea44b78948932b024404a91929317006c01596db048525be4b7801b0056183ca2582450d16262c3d48a210d3a25924c5c0c900365a6a4b7c60f0f520d244b7869d078e26da4b7c3c712b52546a2187a892930f341e389a28c1f183c4fb83cd0f51183e4b3836312de1b544b394070d3e254421683f7254a03244a481f9027e04943d4898b132a1db430789eb0d321c2c5348a77149e1ed42d585232b3224924f5c9eb14d629e41f395528c1f07643d48e970d3229ac53c860f14a525be4b392a512de3e7a74bca6914ee183c527494992ce4a944b7869f024a25247cf49518052006c214940d26b925260f981d90daa34d43d4875d1316254434c8a6913ce3a5c4a4495193d629ac4a88e9787ce2a767b18998932b1ea454e8699151d25363d4894d0d1e25224c5c7a9132a1a644c9496f819200a400d81b503f2172c0a2469f8f52512c4c5869e92cf1ea44988e8128961a7e4b789670d3e2a1a4b7c96f0f513a560ad83a294af27bc53d87a10192024404989ff03fe5a0c1f181bb0ba6049452b876128c53a26048809501393a1e16782cd20953a1636c8a5a9d071b7c9084e81931624c273ec097012a520a73cc7530eae19fa73bc261056939d60488095285d39ce3c2879a9cdf5114817419f9fe243d40cf903a8c3318643984e6b81a616cc2d785f89cd3024400d80950056090c1744e67833e3fca3ddc7bb1e55398e0488095106f20dc7318ee705963bb2731c2cd059e3d42682c753299932e685d8796991f3ec431f8fba989703249fc4c4581a6034404b809528a12b1e29585ad0b21299e9868470906f3bac7a782d31ed91ea6519868b14961e5a3d3d40f08ae1b323a5c3f50f9519c634491fb0d9504260848179024a1e9cbb3867102c605d40b983c704963ae47558e6b0e96436c07e8ebb0f5215dc92688368f531ea43b2876714cd1d2e75c87a90eca1d9c2188ac70e9519c6084816302ea05cc7558e6b188a0dd41df8eb7285219c2622c1791d721ea43b287670ed232b4563c57714cf18942de493389d641fa338c7650ece04bc6b241098212312c097977e82130424338474b8ed20f1cabe46718ed252fa084c10902f21e9c3b486712be61d2c34586990e620eec679474b8776106c3b287671cc624cc0cc81f30b7a1d2c7698edd01064d249b582a51d2a3af49c38ec492671d9c3b483c7158e31123a5c7650ece323a338c671021205e43b287670e96398c49981f30b7a3b4c76e8d05070a020c9a4936b054a3a5475e8a671d8924ce0bc8109085a19c43a58e63081e5d9c1fb841b03b21d243b387a70ed224cc0fc80db0c0617dc264816302ea0f1c1e78e6701064d2491e936b003e53a49388cb911ce1b843664cb98ece1da465c8ca115be202462f4e6787ee399c7408e731d0a0e5c20080f11cde39a403482f70116074496687eb11ce5092736c4950d95398e3b2876703ea03ec647c5bd1a091d2e3b387a70ed2) (q (ReplayFast.packedGroup 6 0x3eaa2bfc2091f624674109ce8d003e00cc10a821322d2084410e80cf01f603fc07e8fb705d208447da82cb1f863f047d7860900663a3424084830afe19bc3138fc705162d228b4c5790902033c03d4fd384120a741344fcd92b63f2407d83190cd20a948cf495b9e86256c7db4f43855a4f724adc0fb21ce3eec21a895b242e01ec4708fc092b703ec8738fbb12b601447d88f171f660a940414f1784e63c5c32b887d25aa522a4c8d0db1f6d256e07d855f12b63eac4c890e7086a3eea4adc56712b63f1486d84e31f6e3f347e0499181f6056c00e921700f63f0447082ad1f6d21c621d84d32dc211c43508fc90cae3ecc15293dc8d43157c350895b10e23eaa4adc55f0ac6159c7e18fc50c2a17e2438c0fb02b65c840af9459003a3eb41c2830f06360c5418c921700f63edc7dc8fb51f663f0413880f1040e03e2350c55f09e23f142b38fab02b6007491f422f886a13343078283009618fc7db80f10e2208bc3298fb306321a842758fbf14ea3d0c22c46a181f601b406d458d81d601da117c6a108e1012e14188231f7610d407d84cd24623ec4647804b051e08bc7d982a1132201ec7d0801f1c2219242388b6110fa0f1cac8428390463eec21a8fc903ba1c2c7db923110e23ec203ec0fb00da01f47dd84351fa60a0c7db80511f6216347e4870b10e30a3c535458d991e3ec47dd843508d2165c30784cd061e4eb47e2856108de21dc43884591f7e13ac9f1858d1b5d01f630780fb00a60a0c008801508763efc03e916909d6256c3298fb306324f8c0b78faa92b703ec03684cd08ea157c2b185611f563f14040972128b24eb475a82711f5a0c647db8fb9039e3ecc078948c80fb014c141843b1f7e165c34584cd08d23f240ee864d1f6e1e4403e84750abe158c2b08fab1f8a057c040815b12b639cc150811d0aae1a0ca55407d8e16193407d887d11b64fd403e4283a3123f240ee864d23461c2c7db887d11b601f41388283051e3ecc7d892c304125b028c4c0fb099a45a4238846f0ca6157c2b185611f663eac7e2831909e251628b4c60f01f601b443e92d52312464c8b48fb6a32703ec036830f01b54626986889910fa4b5407d84cd01b213c47e285610c0a461c7db923100f63ec413882a11f66194cb5e820328123ee41c28429082d461e07887110a093f4e0ee8fc90e2203c47e984f109d63f147df856114ea48acb704fd383ba3f2430780fb00da3f4c43e92d522d3036c179831506323ed47d982070ca609fc1284fd3886a03ec26696e5201211c47d5855f0ca6516418c8fb29f9b208c7dd843503ba3f1c47093dc9e8f208c7dd48e19f9a3f4c76f45e589b623ec983847511b23efc2f288e11f8929ae3268c8f23461a86a9b86a090630c0415e88310de112c63638fc91f8a13741848357069e0b6c2588fb11f660c143848f468963503c108830906ae47a43aa87511d1a1be42588a6b06120d5ca0786f90eaa54447e480710eb20d3c16d838123d24ebc7b8974f1f722a5c7e244b18e4e4f6433f84b10b25091e03487ef048e221c00a84929f3302347cc514984fe09cc13e8fc71f623b7c87a90811f8143d60ee8fc7214a49d476f50bba4d60952852c0f1060a09f41bb509b81da072c84a507b895e3eea808d0111f6a41ec79e501189da01b492780fb1f5e071c0cb8faa8ddf02ec327827f1e7a209443483f70e1a193c13f860f05ee404437784db09a213747de8fc11f8a01cc8528007040e3ed41898725278a3ebc76f909b00ee09543ec838510864cd420b50a58e1a193c13f82f71d1628ac12888252662237441f86a5065e1db4ae0509ba66220fc9c750958e1a193c13f82f7203e003c128907b904a21a4378501f85ee01a412393250402081c16492711f692626001800f1311290e32484ed00e619ec3338fb31f8e0bdc13f860f14861c9406d8fc101f63b7c81d901f1f7d40ee04784cb0fc9407e27680730cce3f1c3078a4301b603ec76f91fb0b0a3be60b58faa9487199c7e3867b1f6609fc324831b062a1c047dc8fb51e7a4cc441f92371f821c44521490f9d1a1eb2470c4cd121e2384440930d112a11c49df8435093a3be47dd490f85f61c3c26686f091b310ec7df84351f76002400881dd1f8e0bec38780f1099a01ac3f79397113a21a424e86f10de6192432b8fb311b23be47e248d981e21c3c17d891d0f623ebc7dc8823062e3b7c9e687e905123ec20eed01f03ba0a5452041dd852a193417d84cd03ba11c443e88b907ad077638782fb01e2407c19683ed0c9a1334035801103ba11d443e930d11b622e444c88790d4a1bd428283ff0bd2243a0eec0110e1e0bec078901f065a0fb432684cd00d63a2c0ee889911c221e428286f50bca1ddc1ff931683bb004438782fb01e2407c19683ed0c9a13340358e8b1d1e236435283d710d222043f788950a0a07742f2859f2541407e17d883b11020f5a7f8cfb705f61c3c13880f11fa63f1c7f988431fe20cba7f9c87d0fb2468c00480769fe3193446d8fdb879a1a927e9c2fb01e209c41bb8fb30e1e0a7c7d8803d00ee1f64421832d065e0b24165841f1f6a3ee410892709f9b09c415282ab1f665b647d84f6d865e10947d74ed7840e3b5c7de827b21a13b5e1038305245e3ec413982cb04a24c1432483851dae3f0490c8f6380624e2a76bc70f1dad3d3e18384d10902) (ReplayFast.packedGroup 6 0x1f47de84ef1e863ed406d828327ba09c47d980f31f8e0c6c1878fb91f6e03c43888387148e49ac98243d3850613bc9ee80f31f8e183c07d816f1f564f8c9b5830f05610a0e4118fc907a603cc7e38fb327ba09c427b828287a73eec0798fc71f66193c9ee827101f61c24385870d1f823edc1538fb1191e522c412887f11ba0f4c7e186a10c3e3f1490f84dd1f7a10d43e343d38f221a8a141cfb1191e5c52079c0f31f7a0a0c1e98fb881e703ec0798fb3054a485c246c02100f503ce07d80f31f925254010923c81e74f740798fb9055a3edc1c3848d1f56116622c816f1f85123607d922f1f624f7413880f31f725af4998883f055a3edc20f8a411f82138441088b7236a48f401084a887a73f347d983d327b90a0e4ad8fc902163ecc9ee82ab055a3ec47db85e109ca21c47e0410b81f6123403d848d062e03ec0368271053a0a947d88fc70c1e042c06d8fbd050613947e0822f845e3d1a141c28324a23f02246c31700da006c02880531f623eec246827105420a947db8fc702163ef421a822f1f821ca6b538fc90e1a29aa246c01f062e09a42468fc70cde19a47de895b1f91123602980511f62323c757410b80da03ec307831701b613847e084ef1f921c2c2738fbf0d16042c3978823097e4b646ca410b80da03ec307831701b613bc270868b08520a848f487292e4903ce24685e08107020c9718fb88107208c91890db1f8e323c7d8828f1f7603f40a683f702163ef4079923f0106157c01082a123f6484c1cf84bf1d7233e2085d0db1f8e208c7dd84d9086a012c7e091592e5e0a847d940f3a1b63f1c9188fb1051e03f408580830ff20a8496a80f31f6521ce8358fbe90c3120c21e8fba88b311643fac16b1dbd11660e980fb0d42208c9b5923d01063f147dd8fb10036008422c88612485116613887f5266221cc08580f30abe3ecc8fd9213054a3efc7e08fc7086e1162085c10b28be3eb408392bca48701cc18f82f9083e102c3d88fc909de502ca4a80db04be0ac27a1c4ef01f606be0368095035d0f4e07d922f1f6209c4b5e9331107e207498a82ad1f6e107c181820312b63f241e98fb5062a025407d806d2c6e3f0443880da87a7256c07d922f1f621a2c7458e8f05964d9c195832907a603c4a1845e180da03ec9278fb5245e3ec49ee82ad1f6e0bf4101827104924f6c127881d262a4692246c48d1f660a9433791a0891b139c27084ed099201b407d942f1f9212347a18fb6891b0c1407d922f1f62080c12480691f7e023c7e28fc104f603c438788231f764b649ed824f103a20949988883113a21e424685e1248550be18d949509de00b406d53278c1e194c3278fbd264e3f229edc38501f63ecc1c593db1f5541ee83d85189e9f3f2438784d101e2192417980d90abe3d3c7d5806703a61fdc7d983111f6a4f84979c8b90de11fde0e98067071a003443c92f32662004c12b400d801a003c3fb4f4f88fa3d3aa15c08d040e3bf4a468fb104e209f43758edea4df1c3c937416d9f563f0c066816d284b48f476f540980a64fe69558edea7d70ba4165828916854efe0e381c9277b3eac1cb8fb8a75b05947d5539f872e05749cbc11b2c9d4e3e10282fd04ee09429c3c0fd26db3b7c08081651f5d4cd60b29325a7163eaa313c55f0ace189a8c4c1d503a24622990c3971df148de0c08fc2a46b16147e252178cde4684241521180da03f406d5207872e47460b38faaa33b023417f8878a1af12ec8e847c98302481a3e3c471234619243298fc91f660a848ce8e108d43208c7dd861521ae3ef407d93e50f8e3f04266843500d601b491f808326d6006c00e82711f624dd41178fab1f8e256c86d82a51f923edc7d98eb50d4203c48cf838b1f720e7c23789cd03a61f223e3d6df246a573c3e350d7a30615d486b94d70b7546160e381c51f563eb42bb972091c303bc0ec806b0996023c86d8fb7233e238444c88790396071c0e28fc51f563eb408c91851d56481e9ba8fc2a30b1c3c7e484010b7e4cfa873c3971f652386265843b261a11c432480ef00d6023c8cf88e11f8a072c30388c3112a247487387090e1e033406787071f9123868cf84cb08764c3423886492dc2157c99881d900da23840e481c7038a3ee47d58fad012646141c283971f66195c13d824f260a3f241008fb5276a3ad49388ec32c99238647092751f6123868cf806b011e132c07788c310760c7c21d930d08e2192499881d911c2109414392cd16fe0cbc7e49207085523868cf8271054a23847d98fc9084a5af477e832f1f721924903c7092769467e17982f505ee0bec7da8fb31f920844152974690e309cc10182f7099a01ac07880cf09e213ac7e28fbf011e21c47d781cb0c0e230c44a90e7899a13fc87392d890e3023c266806b10e221f498692d510f2093c0ea81d1070a46267d584bd1f5921c621d887108e2194c7e34eb780d63edc0788289007a01dc3e992e725d23adc7d982f7040642941278fc9070a13c42758fc51f7e4dfcb7081d503a2157c7d591851f593ade7db80f1051200f403b87db113a1f6442187d325ce13248c4864923263f2427884eb1f8a3efc04796e10abe159c7d597792e420e5c7d68fb9039e3ada8c9cfb7051203c417d8ff10e1e503c19682cb1f69462626480f1260e3efc2758fc90e1e17962f28504a2d300f43eb462782ba))) (q (ReplayFast.packedGroup 6 0x36a12bc30500ce1344075820110f24cc41c58256a6cf00ac01281d5038e074c7e28faf1f7213b4497532186d2554431b50e780ce01a48738faaa4cb134426d84d71f823ef47df809711f9490e13882a31f8e183c9219261a74a4946080832aa48713bc15d8fbc81f301a4103808d01d60a041c380f9260a3eb49988a3d233a3f140e98fab02321f2291fcfb51f721f4c974828127e50e9e18483a69e8b09f47a2521f82020d4c90ec2db07a501fe277830f2422006c307807f1f8d48663078fc69e1703ac7d98fbd04064344412889d00263ebc7858eab0e1e1c2c7db80851f8d485e0829492a37f0c3c9a04a79802624560c08ede880b0ab4150868287b303ac18083d903ae07540e881cb1f723eac7d68faf061a0afc0498389080a09c41bb8fb305460a6c7e382bb1f6110167468f3287b303ac26d806b0602023446187d3080a245432b8fb3280a3ec401e83d900ed2456046830109b6101403580eb26a24b543f7887f0f861f1c23a8fab0abe0f647d98a7902bd101603580eb0fde21fc32487c30f8e11d41388fab0abe056c0af828d1f624a94a6a42bf88520caa090c30b05460d4c16486e108ae13342348e8d09d229cc7df930710ee21f498a88831172485c33691bf1f6a0c0448a8a050dee0afc20281871f723eb4090975ea37f13a47df930710fe1f6c07582db1f6200f48df5217a81e09a4625cfb504020af618082bc94e703ac3248c4b1dbe29cc7d9830b05465014a07944104d20d4c7d88fb509e20804164803d1f920c0415e882b265e46fe146807694e7312c76f8649099a03ac03586571f9213c418793b51f7246d49d780db1f6a024c1038a731f5946d60378ef89897004c1568faf189623847df84e9274a48447d9830f0cae3f2213cc2f305f648447db416984f209fc7d892311f6d03be0b48fae81d703ac0778eaea2d30a049ea51598c921c1a025c04b1dbd40ee26c8fbd09ba13547e6cfc91f7e1114a4a43a785b60e9a38fc71f0a353d1e9d68fae9e8703b40748eaf9f5e004c76f4cf98e12146a377c2fb0ddd29ae2dd8fc2947f19bc13447f59f5612343fa495b8fea3eaa46ec2951f6d208e0bf8fae8ffb172c2ad47f989b6137426b8fbd0fdb3f14bad8fbe8f8f159c23a479189ba0a941508fc71f6e0bec38680ed084a51cc421832e8e530b6c1a946ef8e1a0cba376d64b09011bae9d98fba8d4701cc30780db249e0c5c1868fb51f663edc0468207264e03a4377948c8d430c1414284c909da138427386f51f8a3f047df80eb207617a4282465181d61fa2325c07b1dbd158e1088fb50abe00cc015802506023f242b18eb51f8a159c7de867b0bc313bc244456385ea4e1c7db44598c1e158c7dc85e11f6a02f4179868b020a4e9447e84e509be3ef47e48fbf0c9a116476f93212e4e4b0c13891691f611166150972708b212322b1c2f9060e158a2f0c2f50602158e7db8fc9020a13949d244a9850a194ca67448d80963eaa22cc2a1243a3f1c1ca971700a23ec46478381051e2d84a5183c717a10f66a0283d3851a3ec21c4c10127c50aee266803d0b1a1f6c44e87d311024b9c07582bb1f921c2c32685050f5e4c1c7df84e91f8a178c37642bb807a16343e987fd25ce0c2c27584f11f7e3f1498396e10ace159432486510c96157c7d58e8b1d1e056cbbc9721020e0e5c7d6818f07b23ee2141c27106320a94151829f0cd23b7c7db8fb105063ef475b82ba865705ec7d742bb86321c1a141c03d0cd213d427792211f7616343e9933710da46947da86c71f7e3ae4265822f886e123a102c70b0e1e3f1c1518fb682173eec21a8a6a81e70a841528fb703ba3f1a025c01302ce3eba009c0f31f8e004c0858fb900963ef410293dd053a3ec41178fc10506208c6479251003a4e2c67783891f550a0e411801327ba09740258fbd040a03cc7e3829d1f6208bc7e082a11f6e183c0368fbb086a1ca2025c04b040b09c40798fc701f60a3c041c6eb1f61012e009804b27a63eda025c0fb01e63f1c30780130096020c7e4882302163ee4386828327ba107c10242839f8e3f2438682f9063e3eec26484ed09c2139c7e28fc10e5e3efc25f8eb903ae023c51f926e840b004c14e8fb102163ee417c80f31f8e183c07d806d01b65b8c12e8fb5097a0b2c1028fad0656499415d408386321fb2025cfab00964f7203ec48d2431012e009810b1f720a847db838908b1004e0798fc701f63ecc9ee8271050601f47e188230d423f140098fbd1e8648fc9b58fb5004200dc7d88c8f040e502cab186490af63cf47d5881d102a08b41658fb70716020a009c07d1f861a847e288231f760a0c9ee82711f6603cc7e3860f01f601b4329843509b211c443e930d25aa226479e8fb5062a004c7d593e32d4e13ac7e08fbf00963edc078871114e9004e7d993dd04e203cc7e3865300fa3f0c4118fbb086a1a847e284d908e221f496a887b24c20e2c1298013228901f614193dd04e23ecc0798fc70c1e03ec03688231f7601f47e084e507a63ef421a84a91f6a493c18a8fb90e4a4f8c7e28fab09b20e348ac44a99f6603cc7e383d31f7a194c141807d1f82208c7dd93dd04e2183c07d806d2d4e0c6c7dc84a91e7a3eac412887f298e157c2b0815f2e423f141c28fad237e106c9ef44a9871a4c14412887f0ac6531a03ec28301e63f1c30780fb00da) (q (ReplayFast.packedGroup 6 0x1a43f78887020e3efc7e484c90116012c03487ef110e21e4986818f0b823f142768fbd0cae10ec238418f899200c400e8493092210dc24e84631f75041e26484ef09e213ac7de8fc5031e3efa05fc0c51f6601a408c8fad0116012c0e780bf0316041c26484ef09e213ac3f78fbd1f8a3efc443818f8b82246a083c0bf031604647d681cf018a3ecc045811d0236012c0148e8d020e192425c86651f7a3f1c0f285f31f6a063c3638fc51f7e13642e082468be7012c10383db1e7a17c640e8587a62a0b020f2c27f050a3edc9088ede831f1b140c7875a820f00c405f8107031604647d680c51f66046c08e80290046036c2b080691d1a063c3ad86c50be1063e2c38600820f02fc0c581191f5a022c02581cf018a3ecc034803102360474014802301b615843f7888703ca4bb40838e8d1f8a17cc7df85c1031e0f6c7da86c50eb6124c21d8fbd0b1217822f9cfad00d21b1c2f8d62b1f69158674685611f8a136426a8fbd1f7e17843618ed28ac33a341028fbd099a3f042b084d31f7d158638385130d861d6c2c385fe840b16142f041e5817e062c08c8fad039e03147d980690116047408d804b00623a343f582051f8a079426684cb1f7a3efc2c284b92e390796018811b023a02fc08c8fad039e022c02580c51f6601a40c587eb0052008c26480db040a3f1442088211f82438c9e380ff1f5e3edc76f842304fa0cbc38481e51f7a134c7df87070c923cf43638fb483cb3a340f242059d1a13647de81e58972502a0c5c0230052037407580db09ca3f0205fc1191f5a073c0628fb30096041c01180291f92081406e80eb01b63f0427084e31f7a3f1432b87b1017e238cb8640bf81d63f042718fc509be3efc2e080bf25da22dc0c585f10332180c0f292671f5d08167e481191f5a073c0628fb300d2022c02582050ac24d443f5887925aa22dc98685f50abe17cc7de865708ee00549d545f38abe04647d681cf006216142bd8fc51f861ec42f994211f8117d608c8fad0116012c0e780c51f6601a42b09351117200c42fa8fc50ff6195c2428fbc8ff71ec4025970c8beb03147d9806902323eb4045804b039e15849a892d50062500c7de8657070e5224a33914905023ec47db92311dbd158608d811909ba136c26b8fc51f7a3efc93c971c840b08143c3878902bd081608e811b1d1a18cc3ad40f38236046401884dd09a2136c7e28fc11f7a49e490940c5823a046c74680c5073a1d6c31980c5072e3ee408c8fad004600a407980dd01d6036c7e084df09ca138c7df8fc91f8a170493440f3805e09a413882051f7a01ac08c8fad018a0e5c7dc81cf02360474746839d0eb60e14045804b01e63f242b08fc1099a4d4443285f5083e3edca0282a11f623b7c01e87e88beb4c243628fb48ac304647d680c5070a0e5c7dc82051f7a00bc13480f31f92008c01496a709ca3ebc06d80ff03cf05ec76f40f384e201ac0e7808b0096008c014802f09b64d443f5886510864bb445b80f31f82079c06d90e3020a3ebc7db8a3108420b2498482c71f69079e7e084db039e012c0838e8b1d1e137c2718fbf1f8a17043d8818b0bea102c2f8856103cd03ce26d827101e63b7c7f882a30f8619347e3420582323eb406283971f72073c08d811d1d1a0e743ad8157070a022c0258031005e19d413485e12e3a12247e48fbf099213842768fc11f8a03ac10285c10f6229bc71e93512a42219471f83cd0815031608e811b005e3a3413780c51f7a101633a867d0eb50316746811d023600bc137936d1f92192413381191f5a012c3fd80c509b603ac7e084df09c63efc7e2843b0b8211c443b888309250316746936d080a3b7c13880c4880b3f2426d806b08d209c40458013080a0a947d78fb71f8e071421280ed26a2210c37747fb9d1a047408d802f04de4db47e48267004600a406d87fb1dbe03cc07f8fc08ff700a401180db01ba047408d802f04de099c13881191f5a012c06247c79f8e1bb614f8fb0818b3a349b68fc909b61924045815f0f8607447e28577246d012e0178e8d05e64b843768fc9018a09bc0258fab023604749b642ff9f5e059476f40c58dda3f2417f8fbd25c203140838e8d070a0dac75786490ce61c0c9b6964b023a3eac3008fc5228a1fec43f87c69d5f1bb47e492e105e600bc1348eaf1f6e0be49034eafa80a0a841518fb11dbe3f1c92184591f811bb61808fb5060e3ee43f983071f723abc970404b82d6012a17fd2e11d1a0bfc7df92631f920c1c3768fb8a4c700c4017880d0cf61b0c1b593868ddb00a4179802305fe3efc27380db25c200bc17d8fb70dda099c1a396088ddb0bfc7df84e706023ed436480311d1a0dac37642ffa5c2498c903836b25c200c4746830705fe3f247da867b0d8a4e1eb2585e0a4c7122c97082f3005e09bc40686330bba1b4c36c82c6a40f3ee4757c3971f56481c0b58eae82ab055493196e08dcb1b947d5536d8ce65a3a9b3c6011f894b867d982fd1f6a0bdc7db83031f720c147e482f31d1a1064970836b1f5e1b14b28839b23a14bce2af86051f8615ecb708fbc842b0854108803309061a8627386d284af193c182828504a2209444e88690d41019e017932509a203ac324806726ce095c7d982110cde3ed47e3808d06021c2c979935084af4d9c015802504ae02340478fb51f7e0c24273921126da) (ReplayFast.packedGroup 6 0xe5c99d87c79f72106c9c146c980963b3a335cedf01ce3ebc7a18fb701d63f0406e804b01b20c3c18583091f923ecc7da864f050a3cf4412887f0cd63ef48d1897d087610d42af8fbf1f76056c25792ab0c3e145a335cedf1e863edc1858fb3050a0c3c7e483091f6a0c347dc8ef90ccb012c0ad938b0b0a0e147e287b10c9749cc2c445f39dbe039c7d785f31f66183c7a18fb701d63f0406e827100de46fc7e4864f2952209443f85f5066a4cac91b45f581ba03ac7e0860f1e863edc8df8fc911fa036c7de84df234610ec7df45f38c1e3d0c7db80eb1f8202f406e807106164e948df93c711fa137c7e48fc51f7a3efc3d8864d0876468c43e88b92e1917c620f86ee8bc30c34214928a8b134af47d6458782b63eaa2b0c30b0e4e0a8c133933b070a4e8a1ffc0712dc63ed43ec88430fa62204032860f01b64e9418c83171f6e3f247dc8f43052e1c3426b87e30dde0ffc4fd4409820a46fa1ebc04b0056006c01680970c1e3efc7e384d31f7a199ca42439b8cae4524135c7e72e2211da0c7d3071f7d046e2708fc08097046c76f80131f5e012c8e8411d8e121c3c9da8fc88237012c77c40ef802603ba062c0c500ed046613e8f45018b001c12740bf850a26249784085880a120a025c085017e3f241878fb706323ecc13d831b1f720c547da93f3010a02fc7e483191f6604647d6831b1f720c547da83db040e012c2f840bf810a02fc7db830d06120c2c7dc8fb51f66031440e811b0c920e1c684411b818a207404280bf1f6e0c2c7d9830d1f720c247da811b1f7a0e1c449411b810a03649f440c582323eb404280bf1f6e0c347dc83091f6a0f6c1858fb3040e012c2c340bf810a036408e811b006200bc74680bf1f6603147de818f080a12240ab826a831f03147de80bf1f66021406c803104be120a062c0bf1f66063c76f829300ca04647d68085062e3ee41888fb507b63d0c062808b0096136c9a888430736107c7a191a70dde1f1a1cdc1191f5a021405f8fb3062e3ee41888fb507b603147a1808b0096063c76f806509b61fac4318293063e107c20492cd16e21ec47e0842b048f486c7e2418f82323eb404280bf1f660c5c7dc83111f6a0f6c066801d27ea3ee40098faf08463d0c18f91a71f620a742158b70817f0214066801d017e09c413e864a817f3d0c062808501b204647d6808b009600c405f8fc509ba063c76f82471f7a46e47a18f991f6a0c4ca448fb8848f3d0c32b8efd1f6243d40efd3cb1f81063e062806902323eb4045804b10f24c349a892d5031e3ef432b90d125e200541c284770abe057a0c7c0c502323eb4045804b010a03640c5c7e50fd21924079c03f10c102fe01880bf09a2136c7e083d71f7902fe0348f43018a021408c8fad0116047408d804b00624d4496a80bf1f72031408c8fad0116021406c803126c23ef432b9488817f3d0c06c80cd062642547da8fc7040e3b5c8688edf017e3ef2062c08501b2033408c8fad023a046c0258031004600a405d80c303a207140e78fc51f5e3ee475a8013125e0c5c7e48edf1f6e3ecc13e80bf06ee3ef205fce8d0d4616147e3925d0911021608c8fad006202141238fbd017e07449b08fc4817f00a4011808501b603cc7d790e303163f241c48fb70e1e13440c780dd017e3ee40628fb302323eb4045839b203d03ce0c58fc901e6077a1ebc58524250e6e1238fbd010a00c48dc41df82323eb40e28085048e3ef401891b9018a3ecc03481191f5a022c02580290046021406d80dd26a222e41238fbd03be3efc0c58fc9031e02fc7dc811d023600c47468f991f6a1b24378875b1e5616247e3866b0911091e0c58fc9031e00a4011808501b603740628fb302323eb4025865709b6091c7d781c52e25091e06e801306ee3b7a0efc0bf1f72077c0ab841883bf077c7de818b1f92135c0c780290046021406d80dd017e3ee40628fb302323eb4025803109121924123936683bf062c7e480c51f66195c1cd418b831e00a4011808501b6037405f8fb9018a3ecc03481191f5a022c08e811b009600c474683d71f7e17840c585610eb61b1420c8fb5070a055c1039305103a4cc498a888310f20b040c381de831702fc0c58fb88bc33a3408d811d017e3ee41eb8fbf0c9212e41cd8fbc87af1b0c0c5875a8737063c0148023010a036c06e80c51f6604647d6804b09a65c4c0e28faf00264f5476f4247811607449d092f083bf18cc24985e108763ef20c7c029010a03147d9811d023600c474681e51f8e063c92f8fbc831f00a404280c51f66063c7e491491f6e4844083418f8236047404280291d1a03147d981e51f8e1994383871d04f63eda0c5c39b0831041e1408ede810b021405f8fb9018a0464075818b1f82041c76f80e901ce3edc7d78429265629e47e141079f5a03ac7e084df1f7e138c7e285c109c23f240098faf037603b47db8107242e1a0a083c0131f5e3ecc0758fc109c23ef432b81df1651021626480c51f6604647d6804b010a07440e28fc51f5e13c427680131f923ef476f865722d1021626480cf017e3ee40628fb300d204647d6808b009600749a888790fde4b5445c930d110e041c7e4818f09ce137c7de8fc10cae091c00a843521a23eec13891491f6e0f5c3788fc70e1202141ab82bf1dbd091e06788fb2849063e08c8fad0116012c26480c51f66)))) (q (q (ReplayFast.packedGroup 6 0x16220f6cfbd04e200347db82a71f620a847d984611f8e183c03681df01d63f042048fc90c9e522c412887f0096137c2718fbf1f8a4eec446855f0b0d077e0068fb7054e3ec41508fb3040603f413884611f8e183c03681df242213240f6830506060bf47e48fb91f6a01fc49793271f7a3efc21d847110fa4b5412983850fe507b62308fc70c1e00347db81df242213241508fb304e2004c7d781ed1f9201fc2788fbd1f8a194c0e5971283db11847e3860f001a3edc0ef921109920a847d98069054e3ec413880131f5e193ca45933103da21e40e58fc509c646142768fc11e163f0a0f6cfc71f66193c370808f144a3efc273868283bf00347db82a11f6609c42308fc700263ebc179830f061a0c247e48fb91f6a193c0e48f990ff2224a006c00d1f8203fc9b584611f8e077c7e4870d0c1e01b40068fc101fe07b427080db1e8609c47d8848d1f665b8c03a8fb4891b11847e3870d05e63d0c0098faf0c9e080c1288a2b26620b2c41f8fb512320c4c7dc41df88c23f1c307806d001a3f0407f81ed09c2036c18f831903be0ac20f6c00d1f8203fc7a1827108c23f1c30780131f5e01b40258fbd091a1fb44008fc909ca036c18c831506363ecc7da8fb91e7a108c0e48821102207b40cc819510474fbc7d648019f7a00347e0827108c23f1c38681df279e042a0efc00d03bd1fb60068fc11f7a3d0c13884611f8e004c7d781eb279e3eec21a87ed1f921bbc43a91a28fdb11847e380131f5e07ac301848d01fe3d0c307806d09ca036c1798319062a3ecc7da8f3d266220fc67c832e891b03fc2308fc70c1e01b4329864d1f663f2418c9340801b004c7d791d100263ebc0068fb308c23f1c3888271009618249c583971f72246446c88451f7a22742669186801b11847e3871104e2004c7d7804b05ee00347d5860901823ef40778845113a24744008fc481df3d0c0098f6c81830bdc2668653230e22649869331276d003617b8f4304e211847e380131f5e071c0068fbd099a45da006c0131f5e071c17b806908c23f1c3888f4304e200340778fc32722132c26787ec801b023c7df808d1f6a03040098faf038e0bdc7a191fb20d6157c324800d0fee0e143f98fb888c3123434588e10abe11847e09081035e3ec47e488231f8615ec86d972f279e3ef47db82a51f763c5c7d948238026208a230c0131f5e012c23081c50b1111862308990925f13ac187921091c3012c0ad4461802611847de88d99f5e012c0ad857b112705fc7e1446180263ebc4708fbf125e3eec21f84cd00d618248cf80eb08c2004446c88c31f92225427584ff093a126a304c0131f5e012c3038609112511860098faf11c23efc025892f1f76014c21f84cd00d6467c230930d1d9e11ba230c0eb0096226443c84ff143205fc24e815b08c23f0a497c4cd00d6467c0098faf01d6012c21a927502b64e2c7d8855f070a11bc43e930d25aa21e4212828728ce27d44b190351f65246e266935e90e3004c7d784cd09d613c47df8fc511c2181c8c38fc6818b3ef47d980c51f62080c4388fc9214a434476f9331002620fc7d784251481031617b806b01d61324067804b21ea3f2427584f11f7e3f14047843b12365c4c9a888c310f2194c96a87d3261a3f1c2378627070a03149178ede9237012c0e581d51f5e3eac00986c91dbe5b8443e887f25aa1f6c43980c490e30c7c06c88711d6e3b7a108cfc909d63efc2788fc5011e01ac07584c9041208447d88fb505ea238c9a893792349238e3f391888f233edc38884f50d163d0c277872f0f2208241088fb11f6a0a2c03a479189ce3efc04784ed1f8a13bc7e4871109923d0c025826f04d209c43f384891dbe004c7d78791084a3eac966903513f91f9e0ea81d727791226032808f05f6132493787e925b200dc21e925a842b08bc7e284cf01d650147d8803d091213bc2738fc91f7e08547e382910e1601dc75987db1f76227421e85050c0a3f0c242857b1df108561518215147d08be276822f0616122692892610fce4862117d18309da3edc11784890b0a4aaa117c0eb006610cc21e84451f763efc265822f04e238447e4870f112d08be21e8fbb007e11147df84ed01d608bc03b48b785320a347e38fb10cd25012449cfc326ea3f12443c2f700964cbc9988119255621ce1c2938a90cb10f47a191870a0a3f1c38794951f9104767dd803f04fa04747598872845f1f4c43684cb24423eec96c822e90c3488c7dd4829807a0bec7a1837700ee3ecc3e98071266e0bec8d283771f6a5b8c7d947eb863219a4a2041af90c23f1c27a81af21c603fc1958ede835f3edc38d84e5035e3f0c414886501b602547da87eb1f6619a4383486580da01bc9fc47eb84f63f0c414871b09ca21943f5842514f23eba432d1591e791fae13d82f71e861faa414cf4305e60c6c18a83191f723ed47d98387083e09ec98287eba66220fc19482cb1f62420448a41af8e36139428d85191f6e3d0c309861f1f8a3ebc81d81cb084a21947d9806904f606bc32488870fd60c6c18a8fb91f6a0e1c414919c8fd71fac06d488780da01bc4ad48659f6e3d0c03883190cd25104b71829f04e25cd20d7cf43285605ec7da81af1dbd21867e3871b09ca041490b8edf1083146c0c08fc30c3e0caa3fdc5190b9a146a3f5c8390b661aba3f3c2a328811f961c287270546) (q (ReplayFast.packedGroup 6 0x13c47de8fbf1f8a4c1c047887d261a4b54029806b0fae00f47d8940500263eca035c00d1dbe0a141488fb3280a3ec2029c60f08123f040068edf09d63efc2778fbd260e21fc3ed887d25aa4c3404784f11f8a1324075830f00263ecc33c8053116e01da029c00d1dbe012c7468005007e00f47dd8fb12586082486b8385072a1b92009c00d1dbe012c51e84a91f720e1499a8417002310a47d7400d801a1924008801301063eda009c0bd00220034324807d1f7a02ec7e484611f8e183c03684cd0e2203bc18c80db09d621c47df88990876299a008c4611f8e03f47db8295001a02ec7e4807f1f6619e433984611f8e03f47db80ff1f821c4403e8fbd099a19240098faf1d1a00447d58609230e226444d930d108611d448c855f273e3ee2008c07f1f6611847e380fd1f6e03fc7e0871100fa3ef426680dd001a192403580131f5e01b402581c70182461c44c889b112a4c344218471123611d448c801108763eec7dc88c31f7e014c2b1966e818302ec7e480ff1f82004c7d786030c0e4cfc7e2407f80fa3ef42308fc701fe3f0426680fd1f6e037406780cd001a192430780131f5e079417b810b0181003603e8fbd08c23f1c30780131f5e01fc7d98653001a033406780dd01fa03fc0f28fb71f82030417b84cd021718244ea9712801b01f47de84611f8e01fc7d9865301763f2430780131f5e01b400680ef1f6e1024187892f1f82036c7df84cd09e210ec7e2847124562472077cfb300fa02ec7e484611f8e183c036827f01de036c27280c51f8103be2308fc704fe01f47de865301763f240098faf062a0c6c7da8fb91e7a49ac48c400d80fa3ef42308fc700fe3ecc32980bb1f92003430780131f5e01b40418fb70e2209fc7e084e501b60c6c7dc842308562e32041c07d1f7a02ec7e4800d08c23f1c30780131f5e01b4204830f125e3f0406d8fbf01d61334278843b1f8a11c4303930d113205a427f407f81763f2400680131f5e0c64b84940f1c223f4c9df8fb5003e3ec403d808d00fa3ef403584611f8e037407e80ff1f6e3f0417a82cb05161334af8407d81763f24006807d010603bc7d8807f1f66084c708407f88c23f1c05d8fc900fe3edc03e80ff1f821c440778fb10516004c7d7810b1136210c48c8fb911324cc47a182f704060cbc127841b070a5822077c08308c23f1c05d8fc900fe3edc03e80ff1f821c440668fd31f660bdc13f810b1136210c077410b810611847e380bb1f9201fc7db807d01fe3f043888f4309de042c24141eda46a3eaa041c4611f8e02ec7e4807f1f6e01f407f8fc10e223d0c307806d0096192433d8fb305ee09fc041883f108a4cc444e82510402080c7d88051006a042e21e84451f7629d47df408381763f2403f8fb708c23f1c33d8fb304fe0bdc03e80ff1f821c44077407d81763f2403f8fb709de00342308fc70c1e004c7d7806d01b60bcc18c831506363ecc7da8fb904fe081c03e864904a24cc441f882f010501f60098faf01763f2418d8fb903920c547da808d00fe3edc2308fc706323ecc13f806905e63d0c006807d1f821c4448c883f10764cc446193050996133c1c68fbf1f8a3eac2228204817700342308fc701761924327864d1f663ef40f68fb11fa6033408541ed88c23f1c05d864d1f7a193c7d98649001a07b4066821304d107b62308fc7001a02ec324864d1f7a193c0858fb283bf0b2c196410b80f6468474b407d81fe01f205dc0bb017b094c7e040bb81763ef42308fc703ba3edc07e870b001a48c45298fb1051e042a05dc00d08c23f1c05d80cf09c2139c7e08fbf017a3edc9188a53097e4b646478d90817b02ec2738fbf011e004c7d784ed1f8a072c2708fc10c0e11847e3870b01d6132406786e1001a0c7c17d872f017a25ac281816994a64b6205ec0cf001a11847e3828b010502ee2308fc70176237405d84611f8e183c07e93a502d23eca05dc4611f8e183c05d8fb3017a3edc07e93a4817b003405d8fb30afe004c7d780bd1f8a077c7dc81c90846094c7e084d103d9094e006972e83db11847e3870d063e1b840068fc10e5e25b44b592cc83bf11847e3870d063e1b84006860f00263ebc18b93c504ce3f0439793bf21ce13440ef40bd88c23f1c386831f0c1e09e4370800d00263ebc03684dd039602f47dc831701b6099c07f90e71f821cbc0efc96d084a4b3205ec4dd0f62246437a8881107502ee2308fc70c1e09e40098faf01763f140e581df1f7207b47db8f430e1a02f448c41ed81763f140ef8fb90f6211847e3860f04f201b407e93af1f6a3cf441288692e19077e26e84611f8e183c0098faf21363edc1869210817711847e3860f04f2004c7d780bb018607240e28fb91f5a3cac80840bb88c23f1c307827901763edc7a1870d01de02f603484611f8e183c036804b107e20ec99887e304a2522c7df82011f6211140288034817711847e3860f04f201b407e93af24223ed41868fb9070e012c05d864b1e7a207498a820707f60b0205dc04b04a500362308fc70c1e004c7d7806d04e200347db82a701fa0a847d88fb303be02f405d80eb1f8210247e4864f2916208443181ed09c223f418683370a363ee41c3842108161ec47e28613112507b6138800d1f6e0a847d984611f8e183c03680fd00263ebc02581ed275e48447da830d1f720e1c2108253a7be) (ReplayFast.packedGroup 6 0x42c7d8803d0f5e16343e992e7260e3efc274807f1f89043e0068edf020e3ecc08583d2820f0034083410bae364b0a041c01300a63ef403e80d91f8e003476f808302160d4c3918f9f051a08fc7d8410b801a3b7c48782e307a5020e00980531f7a01f47e3800d1dbe3a340418fc102164fdc2758fbf260e21fc3ed858d007a4f5c7d8410b89923ef40068edf00a6020c7e080eb0f7a076c009807d1d1a3f248688fb302163efc2748fc507b23ed4a3d87ac821713247de8053001a3b7c0418fc101d6076c3de8fc921a23ecc0098fc71d1a122c27981210e461eb2041c01300a601f426480d901ae034c7e381af0e4e4f1c26f8fc906a63f147df82c90e4e039c7d980831f620e9c4798fb481cf10ec0068edf00fe11dc43b887b262a218c08580e71df1042e96897271895039e3f387e5072e0c1c7dc407f8ace01fa041c2c92916080c40e93150d720af48d482dd1f6901f606c80d701a63f1c0068edf04e20aa41518fb11f6600f403e8fc929162094974887f0fa616347e093c709be3f147df888d277601fe3648faa80fb003476f803d009606bc2788fc11f8a03ac3d78627070a019a029c0131f8e00340298fb301060aa403f80e71f7a195c03e8fc9031a3a3440b40e780263f1c32480e71f821c9c27090fb0a36518435740e780fe003476f80131f8e020c1548fb1007a09c40298fb30c92039c26484ed09ce13bc7e28fbf1f920c140798fbb087a121404780eb001a3b7c2c687e90fa607549738fab0b024bcc2bd855714ee3b2a079c4f51d7210dc2c687d310da123a073c00d1dbe004c7e3808305523ec401e80531f6609c4324858d0fa64ba4b5e8fb9061a01aa03fc07f00fb004c0298fb301060cd403e8fc1001a3b7c7e382a91f6200f4138858d0fa64ba4b5e817b002300447dc407f801a3b7c0098fc701060aa47d8803d04e2014c7d98e8b1d1e039c06c84c900fa3f0407580f306aa0b2403f8fbd0cae196432a8a731f9216347e284eb0fa61f547df92e710da2054047843b2dc208ac9e085650ace0dbc3a2810f0b82124a03fcfc10992003476f8e8b1d1e13b42738fc500fe3f0c0858ef880ff00f4302858d00fe3b2c3ea8eb92f0620541b8822a8217012c9cd40f381d613240068edf05523ec401e827100961c2438e8fc90cae3ef42768fc501df03bc7e1816b27363eaa073c08300a63ecc32480131f8e039c38e83371f9201ac32b8fbc81cf039c7e087ab001a3b7c0098fc701060aa47d8803d04e2014c7d980f31f7a01cc9d782ef06aa1634186923e81e7039c7e087ab001a3b7c0098fc701060aa47d8803d04e2014c7d9865714e63f242c68fc5031a1f4c17792e7275e1b1c0378fbf1f56159cb7040e780263f1c39387fa8107014c7d9864900263f1c04180bf1f92195c7de906b01ce3f04393893f244613841a887fb07b9039e0098fc7010602fc7e480531f66195c7de864920d63efc26b808f00e60c140068edf00ca012c74680eb01ce0c249d791e9069e0d5c27682db0e123f147d887ad04ee080c01e80ef1f8603cc43c9331049e3ccc1c293351f5d03ce0e58faf0c3651fa077c60528021632073c0eb00263f1c04180bf1f92014c7d986571f7a19248358fbf01823eec91080d923d21b3a060c4d7086e4e7444b40bf8e3a0c3c1ab408380a63ecc32480131f8e020c384871d0e4e0ce47e48fc1060a195c7de80eb24ca003476f806500d641ac2768fbf1f8a023c15f8fb90f62075c3f788690de5020e00986490d663f1a03fc277040600f42c6822d10321f62035c07300d6036a03ec649035e3f2432b8fbd09c223f4035c02d0905014e32480131f8e0a8c02993c31f81014e32480131f8e0a8ca078fb500a63f24185944100fa3ef40068edf08ae0f647e28a7309d20b9a029c2a327ee1b645284013801a3b7c30780130c9201ac0298fb300e24984a028fb100fa3ef43268fc9081201fa03ec30b001a3b7c10a811a80a7004c307864f0ca63f247de830f25f5004e0098a23002601cc038806f0d163414a95805280cf5e2c01e939480a7004c0388fb300de52647d54013801a3b7c14c80131f92183c345800d1dbe01f40338fb30d060c1402993af01b63ed4335830d1f7219947d592ab03a60e343fc80be80cf01f40098fc90c1e1a2c0068edf00964e9426480671f7a39e40418fc109be138c22c8fbf1f8a03049c58ef88183003476f843b234621ec431808f06163a341c282610fce1f0c0738ef91f5e0e5c3e38f328107003476f860f00963a3407580831f624b0c104878921ae3eec48d803f017b21fc3ed858c80cf1324185860f009623f4276847b08fe3f047e280bd006e496c1318066817b003476f830b0c1e23f47e0870b01d616343ec87db11b6227435285050f1e180c3028a6a80fb183c0068edf00fa3ecc930830b280a3ec405e80831f7a23f410a8fc0817b003476f804b1d1a3be4bbc815b03020e5c3c58fc31f7215cc2f980bba56e09a2041c00d1dbe00f43eb8fbf09be01fe15d8fc080fb004c7e4860f001a3b7c1828053275e036c7da866b1e7a4ba43e9807d1f7a136c9ea407d801a3b7c079807680a70c14307800d1dbe0364264805327aa3ef447e8fc10e16095c1038fb5268e080c7d84053801a3b7c0258ef90bea21f496a924b2715004e307800d1dbe10241878fc101b603ac26484ef09d6))) (q (ReplayFast.packedGroup 6 0x447a1831f002609c414f841f2e69004e00283191f92020c02980d90022003476f8013017e20a47d840bf8412017cb6094d28107001418b8fb906223ed41798011001a3b7c7dd803f010602f67a1800d1dbe09c414f80771f621f6420f82cb2e89020e0068edf00a600141888fb500220c7c04194d327d63ec2041c00d1dbe3eec01f800506323f2426d83111f6a0234179801102f63ebc1498f43001a3b7c3f487e7048d014e00283191f92136c18880d900223d0c0068edf0c92198c0298fbf00fa3eec01f843500261f0203ed163017d014e24586d2802700341498ede800b01c4008800d1dbe00147e092f91f7e014c7de82930025014e0028fc100e2138406d802d0c1e3f1c3379420802700147e0807100263f1427180db0c1e06bc7e48fc709c600440068edf10521bb44b2401389a6023c0028fc100e200447a1800d1dbe004c7e381af1f920bec47187c30fd2192401e93cd1f61004e0088f43001a3b7c30780db09ca3f24326870d1fe6210c46d8fdb0ddd001603880111e860c7c0068edf00ca004c7e3860f052e1c4406d84c900a61e447de81dd1f92084427884eb04de3f147df83850fce023c0028fab072e5aec7dc40058ace0554b7080050179014e0068edf1f8e0044388829709ea3d0c18f804b00a63ef433d84ed09ce11fc7e4872f1f8a3efc5d1826104b6057403e848880a700440ee87031f91004e008831f001a3b7c0098fbd00a619243348fc91fe20bec3878067052601fe7a1800d1dbe163401b8009007a23ec7d8887d0412210c12082c90659019e38784cd001a3b7c7a187d30fb64b9c44e85e480a7004c7de8011063e003476f93cd1f6200f4144858d0fb2210c8c9805304d20844a20405380263ef4008831f279a3ec40068edf051200f42c687d91086464c7e48f4305061c2403380531f69019e17a81de80a701c4008831f001a3b7c75b96e2802700447a1800d1dbe012c3379481045e3ec47e2803d0512133c0098fc90e1e03ba009c66f09de01aa008c00d1dbe3edc0098fc70022019c7e080531f660c2c337821480fb07547d54053801a3b7c14080671f823edc008807300a6003476f807d1f6201fc7da8f3d103a4c5407380831f7e025c06d830f061a3f247dc84d101f1020e03e8fb100fe3ed47db80531e7a207498a80e70106019c7e0801100e6004c7e3800d1dbe122c26580f91f720c3406d89690cc2199c36940e7840e020c0338fc11f6e00440068edf01b2132427780f91f923ee415e82bf26f901fe04180671f823edc008807300263f1c0068edf275e01fc44484e70e123eec7df803f1d6501f60338fc11f6e00440398053001a01f476f408380ce3f047db801100e6014c0098fc7001a3b7c13882a905463ec47d9807d80fa1f4c974938f29163ed47e484ef275d01f60068edf007a1632033cfb70022004c7e3800d1dbe1c9c27088408023004c7e38e8d1f7a01f400881af0e4e3f2404180e71f66146c075968d020e042c1a9827100cd042e1848fb5061a3ee420d800d1dbe012c0ca82811045041e21d843520f63efa075c5190ff648e2073c013002206bc03e8fc705460c2ca208e7d2749020e0098fc700221c9c0418fb305465c8a041cfbd00263f1c03e80110e4e020c7df80bf1f7610d40d78fc9020e019a05fc4af0a31020e7de8013002206bc7e484db1f8e1c9c029843b08e221dc033931504e20d5c1a8830905923ed410382bc80cf136c40296d9040e3ec41d38fb4802301f47de805300263f1c0068edf1f8203ac26680831f7e4c1c9868899017e3ed404a93af274a3ecc00880670e121c742808fc925b20c14087888904ee3ec2008c06f1f56003476f8011140a0c0c7dc8429049500460e381d3002102fe15c80831f7e3ef47e0807d00263f1c05f8fb30546115c3f586d2817f014c0068edf260e21f496a82811e79020e0418fc080cf014c0068edf06124ebc1aa835700de0b6c1388fab1f620e2c033408380fa025c9d28fb31f7a003476f81211f920c3c8da80da80ff0c24394407d9f7a014c0098fc7001a3b7c74680d9099201f404187ab00fe039c05f938d06ae3f247e0870902163ecc22b8a51023619b4a8881691f7e13a47e283d91f6a12c4baf875b1f720d8c54b4169801a3b7c0759307261a22642828a750a02180c7dd849d08be15342e98fc303fa3aac7d7410b859213240068edf060a043c13b8fb105b63ed4103883081cf014c009800d1dbe039c7d9810b065504860068edf060a0a04087410b8836036406b80d3001a3b7c2148fb905020c0c1c394a910422094431887f02163f240878fc1278e3f143d881d70815043e0068edf01d60dda085c00d1dbe06bc275818f1f81039e03f83430f56004c029807d0992036406b80d31f8e003476f8a510cd23f24073810b1f824f1c7e2811b0fce098c0878faf243e10a47da8fb906021ec437b88670ac1046eb9392c305dd043e00681e6821701fc0098fc7001a3b7c0908fc507b248747da40e780263f1c3348fc900fe0d0c164805300fa003476f80e71f8204847e283d902163ed47dc9727072e10a47a340e78992036406b80d3278e137c7e280e71f7d042e183801300a601f42648fc7001a3b7c07581211f8a1ec40eb89750f8501fe009805300fa132406c8fc7001a3b7c9fb83531f921c9c7e080eb021e1ef40ed90d11f66) (q (ReplayFast.packedGroup 6 0x3476f8011000a3ecc13e80750dd501f60098fbd001a3b7c03e857b246d01f60068edf002200147d9827d00ce3f040098fbd00e601f47dc924f1f6a020c3248f3d25d21f4c03a8fbb001e3eac0e681d51f5a3f14049857501b650240b6408380fa3ee400780671f82004c7de800d1dbe00440028fb300fe3eac0ea8fc52442047203fc0671f8200f40098fbd000a3ecc0088f43001a3b7c2bd85851f863f14302906b110e3efc44c84ff10ca4b6203ec00f00263ef40e981d703d9003e0338fc1007a004c7de8073002200147d982f7001a3b7c13e8f4300fa3ed403f8fbb007e01d43f487d3011e003c9748fbf049e139c92783871f7101fe0098fbd087a01f47da809500ce3f040098fbd00e6004403f8483249e036c2408fb9062a3d3a03fc00d1dbe01940088f43000a3ecc17b80131f7a139c7df827d09da3f149bf883b00ce3f042778fc90e1e0cbc20d807d1f6a01fc7b88fb880ff00440028fb305ee3d0c0068edf00ca004c7de84e71f7e13b47e2937f1076019c7e084ef1f921c3c523407d80ce3f0401e80131f7a00440028fb305ee003476f827d1e86019404682071f324f8443c864926f222e499780751f7610f4a0584831f92036438792cd05821bcc20d83fb08223ee203ac03f0b19019e01e80131f7a01cc00880051f660bdc0068edf04fa3d0c03284e100ce06bc30780db062a3ed4046807510f23e6499786490bde218203ac06700263ef403984e1035e183c06d831b00f9019e0098fbd09c201cc0068edf002200147d9827d010601f49278fb500ea22149988067260901d60098fbd09c202f43248483086643ec03a8fbf010601fc7e3803d1d1a123c24e8519096e1c8405f8fc50396489c7d740bf8b0a185c50140bd80ea3efc7e480131f7a1384039808300fa493c7da80051f66081c01e801105ee003476f827d00963cf440e8825262a220c43482c10de21c2428c849d0922061c2c44083802200147d982f71e8601d47df808f001a3b7c01e80131f7a138413e818a80ff01d47df808f1f92004c7de84e1007a00440028fb305ee003476f827d1e860194386864f0d463ee403e84c10fc64bc41fe883b0ddd01f67dc84e103a6075c0e48fab1f8a3ebc2c286170bfd01d60098fbd20d6192403a8fb900263ef48fd803d00223d0c0028fb305ee157c3fb8fab0af601de7e1800d122901d60098fbd09c201cc0068edf002200147d9827d249e3ed4835864900fa3cf47dd92e9007e1f4c7a2403d801a3b7c01e92ab007a3eac26480131f7a01cc0068edf0ff23f2403a8fc5099e13547e08fbf25f241ac0b2870127ce3eba03ac7f91f9200f47d580c300263ef40088f43001a15d417f8a4326ad00f60098fbd00e6003476f8011000a3ecc13e804b1d1a4e2c0ad83850b0216147e284cf09ba13547e08fc91f7e06bc1eb844525f20c547da930525d21f4c7a285ef006e3eecb0d94b12445004e0258013018600f2033c38500960544992401380263f040068edf00223d0c0028fb305ee09f402993d4807b1fd4767803c80a7195c029403d8fea01bc03384d3007a3efa033c0131f8200440028fb305ee003476f827d1e8609ac1cd80538ca606bc7e4403d80263f0497c80131f8200440028fb305ee003476f827d1e860ddc7e481af062a194c7da8f3d104a4ba443f87d308e600247a2401388d200440028fb305ee003476f827d1e86429406284cd1f924f5432486531f8e004c7da8095062a036c0378fab007a24ac03288790fd246bc998800702a6093a01ec1d300a63ee2009c0051f66003476f801104fa0bdc2668f4327aa194c7e38649214a3f2423480c50096081c0098fb9063600f40298fab27c6024c04b8fad1f7e074421d8fc526ea221c41588850582061c249405380963a340e681d5038e3eb47e28faf276a1c648dd87ac807b00147d98207011a13340068edf00220bdc13e8f4300ca012c43c91af2662157c12781530b0d004e0028fb3040e0234266800d1dbe004417b827d1e860194025801310f246bc998855f049e0e342c34013899a003476f8011000a3ecc17b827d0096074c7d58013049e209497487d31e8a00240ad855f2671004e00283871f650016008800d1dbe001417983191f92004c7e080531f7a00f4324829300cd00f60068edf00223d0c00283191f920c447da83171f72004c7e080531f7a00f47d8831f1fe202fc7dd803f0526003403a8ede80a7004c7e08005062e3ee41888fb506323f2417980d900223d0c0068edf00a65b9c3378fbb20d600fc7df80bd0181014e00283191f9200440098fc10e1e0c447da8f43063e003476f8fc70e5e0a5c5d1803d04be3ec4835805280eb16343ec841f10862902033c31f001a3b7c7f8870f00ce01fa01ec03d051201dc3e993372349004e00283111f6a0c647e480111e86003476f80131f8e0a5c386808300ea3ec2041c011000a0c647e480131f8e1c340068edf052e0c4402980831746458c8358ba10c9a3ef2041c00d1dbe0a5c18b8fb906323f247a1825f20d63ef42f888431fe5014e1048011001a3b7c002831106320bcc06c80d100e2012c7df83ff0bde3eec02f803508861b4a009c00506220c5c7dc8011001a3b7c74680131f7a19bc96f94210892014c14f94d329860e5477c40539f6a3d0c0068edf1f620a2420f840c8027001418b8fb90622) (ReplayFast.packedGroup 6 0x195c98c41c98396072448f42d987ea026c41a82d883170c8c0c5438d8ebe57321a7c7650f0659943ad43378b5237e2195c6d10d960c5438343198b4616a46cd4301ab4a568c6cf42ff8ba2155213fc55104fd0bd630f939884f309e476c8fd0829f164408895d08027004c5f982ff075a2f6a086c05d0aa249ec0a4401385fe2f6c0928c2729461a2c0868c090026308ca9086a71686307c6108225222e233c4268bf9002f0d741f2837880274a8c2cb8bdb002616bc2d98c1d17f20f9460c85e30eee1e7c18095290602053a009cbdb024a004c1f28bf88027305c951879f002616c4a938c188027305c95185970d160c0460e85b51f2a1cfc1e18bf91686535c0098c21063e005c216410d85fe0efc5ed401787ca0d743d18c1f070a0c044c0898307ee309c3ba86e320a64c744918925124e08a410f88c710b223e446a87cd0c824ec41f084390cba1c5417a810d002e4b547fb42ffa80e0bfa188c3a3074a0c5c05d42ff85fe2fcc18886ad2a350bfe1958c230632305c17f8c09280e0c341be8bf30b2e0d941889461183a1e0c3cb94d700260c7c216843126020cbe157832d862e09ba195c32b05fe3022195c319280e0c341be835b0b2e30642da8bf90f462fcc60b8521024a0cac7ce83f72bda054c3bf8301109e22a43e2838f0ada0edc32a8b4329ae3082195c7a3182e1484092830115760fa47ca4319824a04fc55d830d0f32165c2d98bf9183230740f1830f18350c461db8b4285ff501c17f430f9332201cb83430dac0e0df2184c5b30f390c063af8c1e83af07ec4c941a383461832009c55f0d161aac4c189811842307c0098c09184e18b43ba86e30e2a23b447788eb11ea405446a91ff1182114c524865d20a6179c9b7846f06060fdc0eb930d085e21e40ec84fd0c21004e00982ff87662fca009cc1f0d5630843b0868b184e1b8c00987152b6223b4a0388c72d9d0be63cf931e85e7089c46388470e82190a16ec7630b4e04bc16e87632bb90b763a18f9485970fec3db42c1847e090c36e9372857f19dc17342bd8d32377a15dd5d51b490a9e09e85512ad90a5e19f872a852b4abc148c92310b222c42e283e0851f0fd41f48c04851701ccb2942898ec24182142cf9109423e3a141cfd721a509fe02e94e508c909e604c8ed921460b4c85c426b87920edc66c4267803e00bc0a2425b819a07da0b2cf53223e0594853425184a22e7a12bc13b026a52b2129c2d3059a456a128d4bb172d093e35594a2848f27ac096812b193508be1fc84031aad08b626f849a845716342668f00842b016c02b81c08427045ca7342118db246a2103c363239a57aa102c3e91539080e7fd84a3227d0806223848483fb177ca5241ed8c1a48342e141e781b20c3c184929e83cb55ac6dc41df8daa1b641aa41dd99c233742538cda83b737bc72841d58e8e48e20d7c033058e0c54988418f8b4a4ab20c6c02f003a09020c5c69b0dc6263c4ed418789f61c4a0bec5d12ab105c636d920282db1b7411c954882d31b741a1873082ab1bf47bc415188ba42ba090d719280d04761b1837d201a08f40ab803482371ce439a8f9482331b7c178410f86c6501c952842d0742016ca06410b8b9618a2083c0310042050a07cc0f9025a04bc56d40f9963e04ac64e40f3825a04bc56940ef812e13a406d400d801a402c80082cb200d039e073902902ea3ca2073c16302d63c3a072c5db1c4d031670685e31c59030e7178e0f1c790306060909d02d63d22060c17b02ce3cb205fd2670bfd02f63a887590745023e151842c811b4ea421640859d223a4c9dc408390263bea03fc6e123a501f62cd950c80ef174cabb4075867610c2033c3e718ad014e11e81410701012e01a91fd08b65ce201ec6df28a500563ab874f0741004e3cf86e311e10046072816f03025302007c31b01b500360069195059e459a006c2d3059a457a004c5730afa4ada003d30f128e52dc6ed40058e0e13ac36840038fea00140068edf24a223840018fbd0b0a3f142bd8fc3001a3b7c7db80071f66001406e8887113200247e084cf0c0a13fc2828865230e4b643878fcd1f8d002647080031f7a15ec7e1800d1dbe0014081817d1f5d000e7db80071f660bdc0068edf04fa23842af80030fa64b9c974800900a6094400a8472801323842af80030fa64b9c7db80071f660bdc0068edf04fa4ba40258fc1099a11bc00a8873049d000e025938b1f6e001c7d988e10abe0e140018fc50aee01da001c2f7001a3b7c13e800509b2000c0e58faf21c6163408c800926722092001c00501ba003476f806504d6014c0018fc0800f3edc470855f000a03740068edf00ca012c9c583971f720be414980071f7a003c3e987c902f63f147d784d90fce438c001d1af00061632007c0071f7a003476f8fb700964e2c1cb8fb905f223842af800501ba019497381811f864dd47e284d90fce5342003c04b27160e54470878b000a033c7468581088e0212002c04b00263ef4007800509da3f140ea8fab02b6003c0098fbd000a13b47e281d51f5611fc03f400580263ef40068edf000a3ecc00780071f56074c7dc8073249e3ed403a87d325d2508a003c07d00ce3f0401e80131f7a00440028fb305ee003476f827d009605741c280750fa64ba41278255000e1924b8e81711f7e03cc7dd407580fa019c7e080131f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4037881910b20eec157886d0ab611c41e3899a90db009c00c846329421eb240cc86707764a944ae468790ae2584517859b0cca172c408807100da008c00c88190b2e18a40f981431f3e0ad434388698b46283a343c6870c2613e435748198b361994408807100da008c00c88191416050c15a87cf0b961d9cb62908f0d5d2066408807100da176415a868b085a0fdc48f8a348ccb166c42b807100da199451788190a56216443382af0496032c0138019004a07e4b9c97030846118a433c3c712b1216695287ce90331994037806d0b760042332ca2f10ae199450b807100da258415a85ab0d1620643e7c3bb139519962cd8811019626c409f93628b37215c5178859024a19944328a170b3601c403689611412283c15a87710f9e4452432c81100460064432466590b2204401180190cca219698981448ccb28bc42c812510ae01c40368a172da6258450482b52d9a169434589cb0ee61e4c48188a10cca284a431c74b12052066038806f073e20641fb96cb1469216642c806f00da16f40084859945e01bc036801110b221861e389a490b32044039806f06fe10c43ac87531be216e242bc3cf145d20964128380909f04fc79b87590aad210e4088019004a210c7cf484ba6f610ba423c28d0502455a421c43105c6090221cc3e90871210636d8f9e907710a40414835836a3b0a418c3bb13ad2086408807100da0cec410482f83e6050a415c5d70f5920a63ac94c4904b1d642ad47c3827e1f0a411c6931501046605781188c7b18f4a0a4821846e0aba40cc07300e201bc2389012902b04fcb30973890271d84a874811902227cc1e68a2e8b37283c2cd8a088f9f1a2c3e7481193e620448c094969023272c1d989f28b8f16cc2e389b0900f008c00c96310289201613d8f5090033af479181671e811fe636e8f9e8fef172c31047f58b76020a3f7c62d0d1a19023f6c1ef2c4d1fae02e95928fcf1d7c9c947e5957e2f9c1fa8ad68fc72b041f98be88d0b1a2c15a86850692001a3eecba51bae1a446e847db80be05623ecc29f13a11f5e1f383e915751f5636586d1062a06a23e9c0d908311f265b983b919a91f1e1fa92588f87174c2ae470b986a555a0cdc19b1cdd06865938b250bd62cba0cfc70b0e22471a0cdc19f0342066c7f14729aaf61ca465844d189a24b323e0c0fb08611ef63de9601297a373a3decddb297a1a6c5d245918136000a14ec29d26890c9e3c585911dca1d643bf432186420c9c61d47b18ebe1d8470147afa3fa156a3c8c4551f951dfea6195808e8f0d8c1d144258842109485f474588964732141cfd705063f6425290e48e872f545a6832517211416268870f0a091d0666080171a6d144e1f483e515b9074e289872c839f1e7c3d18d42839b331c1df8d7a838f0f1c66341c5838a07340e381d321f107163a081c5039e424a3a0d08d21151cbe0b581631e0d0dde11b8382814313cc3ee80a085af025416b40eb8e4e04149fb84e501d5037e06f83768e53330c2f58ca48e3f384c72347178bbe176c6db470d80da013cbab44a189422da437bc223044a2fb237ac39706591bce0b190ec8de33a1c00146efa3de1c348e046ed9cbe39843468e5a83774af40dd46eb820a146a373c55f2aea16846e446e58eb214b429795df1e6d1b2622a951728b51a96aba8db4858b0b1431d9690843718ec10d46a38eea177c949467b83c6169c40446798f421e8c62a46058c0a240a339c4fb0e2d19ae4ee8d228ccb1694a1b4661841a090a25ac01b09690a562ef82948cb327a4591812b194119563ab87550c9f055c091464b8d3a353a31bc17f04090a560c282948c4f0344b0d86268c6b08c411c80348c4f1e2c9698ec48c13486c30446138a56052a304c52b244a052a302c8a1286d17d6056845d2c4117cea7d8c808be347fc9ac45b19c9a169c703458d8b6216322f7c5ef171e0f0c63545ef87920efc5b245ed8a1a1cc22f2c3cd1af1171657b81eb1615170e45383788b630f241df8b608b1b31a41e18b8a8b132fbc5f845879a9e49dc63d45859afa0efc664457f98b60f941f98af08afb1a6468e83e9161915d61f983e918a515b65758ad515d60fa462b456587ca1f2a2b1c767236d15866f78e3e818f040c06342978d5a0a5a281c7772a6514063b3897e89ff038cba144fd8daa5bc2100c74904010e6e082839a83ab17340ea44f3899a4022270c5d12bd1137e04893a685430a84b9244db8db641f226cc3430dcd135e3c3863489ab09d4b5e44898f1e1222269c6dd2ccd132e36a9730811302247f344c18a565cf2258c02d1f0112be1b5965089531b54b2444a789a2575a251c781222512861b69534893b00742f644918ed24352247c6d52d0912364a4956e89131db463643198632587223bc3690c6d11d66d58dc30bc636e2239c05b25390e3e182838e88e31d44a6442018e9e1d5c10043fd8c5a1a3c2cd83fc88df11542d2975288c31f340c344598bc64d3222bc6dd1d99114e1a3968885831b741a182c12ccd0ff61fe918c88871d847ca443b8b9e449c7ce4439830a566a211c6df1d99105e2e7928888231d84b5a440d8b9e5e12205c35f10ad102622f907087ff1d747f743fda95e19021f0c78125210f761fa891687b31154290812d14b90f5e2d192ac87a735b428c8620874f190c42580168737139438f438f89b6) (q (ReplayFast.packedGroup 6 0x64b74400f8032003a025c019009524ae00c8ec4923b0064b2b491b80325daa198c0190661246600c96a68b1700642c54915803259ba487c0192c7923ee00c96448a0f006428348f58032586a478c0192c49238e00c952291c30064aef44b1803212c246ec019249d0cce00c83328fc300643f041f1803207c2392c0190e49236e00c8a8c91b3006494248cf8032493206dc01901b500d600c80348f2300648fe45bf9b2e1a142e7838d1a6a233ca0a81250b2e16fc314809909ea1e42467c38d1a6a1a149c048c3875a336245cc3b316d922de1f58ac8915f16a444048a794e216f428a845f110b376c6cb8685110a372244dc9b715ee0fd460448998b6a4a8a44bc3e307d22bda44ac769211d224e11383a6911b0efc6394889803202bc8b785251baa4bdc0e048879a6a4ab239cc69908aa1ce4440446f88aa11bc39cc7370e725154320488589f6477a440d5411fd921fe63d83c3173d0ef66a58c77077a2e6a2e1c523025e170ca9f487d8766310a43dc22705b921e61fb8a6090ef0f1caf044f989f2335243ac48b0995060e0578dd50382122c0c145c98c665a7a26dc5231222505445784510b92122c26d48738baa5bf2438c3e707ca2f6a436c3e529fd21a6ad98d4a90cb354c1df8c7e90c3232439f864290b3347434c8d1e90af0eb467a48439092005a418c3c7188520be1138c72904733cc34c8cf490330ebc6394811846e0cec1c182b7260210c2403c3bb19dd1f3e1e38c7a8dcf06d421846a587ce0f8c60446859b4e57f46e846778eb6199600c86768c3b0064aff45c7875a31822cdc4551a8d159e37386a489f30ebc626428f8f42483a142c45b05fd092e105927081ab159c0504071803204ecb23406f80de59d46aa406f879a0ecc67a406397a20f1c5b04027a72e056a012c6330db21b4c255950280470a14778401980322044012802700c6008c8c08383061a16cc895886500db4dec7ce402380c60094a308063004a008c00c807100da16cc30a8149049501b6031881100de01b40118019002220bc041407180c6035400c8023102201c420681430cc901c60128785004e01c403687950566527a06ac0252522018c01285b30d0a283a013c025004e0354031c02500c6285c50985df14690356a308a0e81971a3451d4027851e009401380cb00de01b42cd8083002204fc0fc85cb1f3e1e74948875102961a2c3c0821d09f2204451a8a1d01aa28a22cdc027004a16cc50b80630bb6284a147c0270abe20440128023003226c42e392910b361d440f981432989009e013821d1022009401180190d0a460430e8a09139614840a987cf085e092c1fb837b028a0a3c2e79091108628d451191b114524c7450e47cf941220440378023003207cc0a28939025a277c74c83e9082118762af861c8d0b006401181490abe26c4408802500e201bc50489a5049614841e181f3075a258449c89cb29ae0fcc3c283a51446287451a8d3506b61dd4a35461d94b20092013c0270b2e479401240279022187401285970046166c0f9801925221d4c1bf81450b961d440a580272dfa118a30ec8110b2e166c0f9886c8b37204401292910ea61e74951828f2596527a147c811004a0dfc21882a910861eac2e5880681af3cbc0bd909e80e745e40e14025851e20440128073145e035c214824b027e218206bca2f00e201bc06b4073945e0a3c408807100de01b403985bd010610a406bc39f0f9d01ce0128a2f102207cc037806d0046006412580830292035c2dc4025945e01cc01280d7ad9a1f3a06aca3b144501ce00c80230286187400c802302860f1c147881100e201bc1dd824b1046266a012c02510ae01bc0388811051e0064011859b0286092c214839f10320d24418402580e6166c4d880190046050c125806f00da004430d87670f5a00943aa886880e701bc00c80230b36050c03685b90021009642b806f00e2204414780190046166c0a1824b08520e7c036881906760c7c06b80d500e6009c01288710ea20b1c94f86850dc24b5c42c48718b3601bc00c80230286092c03680111362186c3b387ad10d3156c01380192e7d215e00c80230b36050c30ec9bf051e2044038806f049610a41cf89d88b3701c40378857073e501cb6283f7043a166c147881110320d2454c8a89153e4c74549459b8046215c408807100de20641cf819529361dac14794070552087421496c50c3a21a400c80cb051e204440c833b01620d24037806d0f26240c463859b10e23c5484f819d1fc121c6036886782d6059c7a540df860a037a42bc7cf145d208e214839e90431cd439e94188c3b20441a488210c3a208c410c68f0d322a4230ec81106922a12147c28f1022187442b9313104216f242bc28f0c3a215c065861f03f1215e21888108c3b187442b887110ce25c2438c8710c3a0a3c40880d701964c4c4d8851b2c465ddc74196dc90e31874436c06f00da008c00c814300211996037806d00211876147866510222064218861f0c2e1da4ac2861d0372035c34383d290b30eec76489d2904347c47aa96229033215c4b046878dae17347cf459b929e2514419894a851f215c408807100da166c33285cb0d0e20644b89313056a0abc4a9868b043a2164410837f151227b414787590f46156c228925890b3172c3b3807100de5b4443684710ab5206603685cb0ece) (ReplayFast.packedGroup 6 0xd7c3af87791a6a061429188e910b6217446f88b50c5a102c40744f980960f5467a8d2100da37246ef8dd113a613e46d385d3112913e61af84031b821d7c3bc8d352d42177c2918923282e22c431692eb081721d46eb406d80da01ba1eac3bb00de102c02583d509f117b637c900489f326c4a978f8709b74b1c0fc43d599ee102c57083d519aa33bc025806f09b617b427c85d90eda1d74a9489d08bdb0f5467b89d113620d247c381f507fe106434583172c05136e6738a0119d61d7469a8523030a550c26d8ce4852b1b6c2f641ab8b5a184a0d3c3e9052903860d380e1035513e62cb85cb0c46188427c89bf26aa1822205c04b08161d9c25ec5d3211d102e037806d14e20eec025806f081601b4676876d13623e1ca9781d907ee44142ef8cea88170eec67b406d80da4c4a145c3e72d71060e23a85df0bd636b2025cd350816377c6e88cf51a421d7c0258b1307d21f146e0404b881633d46908ddb030618dc382868b0f7a001c03789d30ba637443af8a331a6a04fc40886e5102a0dfc2ab838306ce0d942cb805f00960a2c6cb958b1a0a12f4961829d26265cecae28dc88e0b102c67a89d3030604fc2058d210c6e374469a881507061144a2b463799ea0f9c1f28c25190204fc1bb83b71749102e43b83bb0f6a1c14205875d030634d4677882315c2277c2cb89bf0b5614ac67694c5024a18dc67547b58776060c205880719ee208c1ff813f0ba613e2382c3bb19a918f619d87b329d116fe4b480af132115f62ef81a488170eec0c18cd507aa0f9c1f285d317e6310c09f840b09f3165c7fc89be8817273c2e9813f104a114467b8cef104642f448188c7206e191a0c1c1830816215c640440b830615f40c195f3106213e420585a90b7d15f640c8ce689f30ebc2f9440b830653cc438840b10da0f946418c7318f6310c2f984030afa13e463b457d8b2e10eca1344f98a461db4440891f283231c42ef8125015e5a3463c440b89f2060e0c1857d1bbe33d46908b1308060fa4205457d83060e3469a857d0e0a216415e89dd2efa1db41af87c90d3236fc29185a90c791c162be8183071a34d42df87050ee61ed42d48d9d160a1f160c287c48f9334d44f587c58fa223a23dac57d140216fa3b9c5a91b5116fe4ef8773110d15f60c185bf10b215f41f48b108b7f060c2df870507d216a458247058b5234622dfc18307be0f543b985bf08061f5c1f4891f160a2c34b9588810cd62c0a2dfc18307aa1dcc3c98903114224141c68d351a322b8c68d83dd286e2fe409283770f910f7e69183e916290f5666a83e915c1060e03781830f7a216415e89dd08061c141dd8da71b82276429183e7184a27b41bb94331245060e037838d1a6a060c1ea8ddf1b4e374467a8d211b821de41af84030a46244498b87c523fe4cb42ef862b0f6a0f7c6e486e1057207cc36686d70b7d0f560c1806f0e0a0e344ef87731a6a3a820c1c06f0e0a0f546ef8cf51a42370420183e7184a27b40c189228e0b165c538843b83e650ec21d840c87ab1c143b98793120624048ff89f313fa26c41ea89fa8e0b33dc67790bd0e0a240a4f6d6a113da37220c1cda70a46374445088b1202a50dc2288685024a060a500c5a919cd0f56458870513fa100c1f383d51b52370c613880f202a550424584511baa36624fecd192a8227d468b41838baa060a4fdc3e713f6367460d9015067608dc08c95f493f727ec6d48c172d420cec9898d9e93f72284aa09437024a0ddc60a89f58dae3ac2382c8b11142339c66a8ceb0e0a40541f38523286e17542288bf3024a060a4f9cdd31a3a33bc6dd840307ce5a8460f8dc513db1b642e78f9e93d753f46dd440b871a34d467a8d211b82102c58949df87fe33da4eec82319dd27661c68d351b4e374467a8dc106be1de4291863c857b374c15e8ddc8e0b339c679873919c919ae2e68b1a87f31c0c38280da845f0fe466c83f9045e341a273c70328fa139c2ee43f98cd60fe44ee8cf692ff153c1bf487192fe21c46264085813602124ebc75f140127561df8b548b8f21f42e38cd893a70eb464049d1aa5e26c24e5c05f0f211a5e34b8dcc937f33d42d18ce89167061445949b9844e005a4dbc347066a036a4d8c3bb079e2db24d2cba5076e33d24cdc52b128920962ad88250a5e14b411e82350069225e4dc88971a0d197e334865f2ea9266606781f69323174c2ab852f29d5263e41b816b04f1262e1d68b6c93131994369449f850605ac011c0231dea127c2528ef293070f0c94b496b92d62d524b4c5d30aae1574297852d257a25a24c0cfa902d643b24bfc3e507e22fe24bec35705d125d664085a318e925c66e8896d8b4636ba43ec3bf10f925ae1138b4292d31fac23149638c5628024adc95b19012586159906705612576159898b05611a963528d0707da2fe242cc8591a41256e1138c2492b3319415b4953abea36ea4a7c2670701252e34e868f174125261f99538816f03dc05b47af98ee1a7c565401980321eba16bc01905ad0c9e00c83268eff00643bf4473803211ca372c0190dc918d600c86348c4f006431340c78032031a21dc01908750d2e00c834a857f006415f42a780320a9a077c01901dd047600c811c842700641094947803252b24a2c0192bdd095e00c8256840f006410341558032055249fc01925f124e600c90d6925f))) (q (ReplayFast.packedGroup 6 0x30a57ec37d06fe016c91d46758cea0e92099c05d026600c40a24a9da4ce51d2430d4a30f0a0d8c090940704820a7c40c4411953a0e0a1eec76107ea088c1ee886108212bee425843095e30a7c331965e95d71a34574c62d0d9126563b787711ad5046e08d92ac883f107c38a45a581220324068835705d90cce2d2861085df025404882ee85ff14ac17f40a5932a0ccc05280da95c70324068835495b71ed41bf4ad588fa2b4e2de95d09593560c63c4ac187c60fb459f45258a4a245401e49bba41626ec1118bd8957f08dc19fc6dd067e1eca54fc12d025e2b2a53cc30b04dd200e10e87b385d60bc440187b28fbb2a7c0f094f51ae5162e06c858a8f6b1d6453c46978e9e1ed21cac753072911be2d2846e8a0b1a5c3ee40f181e21412179c3f105e5213e2e9884e852f1b7414b47b18eba1ec2270c52d09c12aee0da854f028d0a9e2a382a6840b1e8c102411b8e66046a554c769040d2a8e1b18d7e8b17034c2c547a785461e9a4a5c94b2955215613a8854953f2bf40f58b2a937f26fc2d2859f162d2a7602e912a95335c2cb54815c904b2bec4128afb1a152a5e2d485a31a4d02a636f80a92ec12a163c38757150a23ea549c34514092a469a482f0951b1da402995ae928b1da42959449098204e44a24a8981a21052542c47d0d112a061b1878904c20e943b481572bb2238253ec97914a6116c40a4a7986ca1f240a888fa94ef1d642978a758a5a187250cca19154e0fd459f46ef86760ada0cfc19f0ddd27eeade95ca9237246c68683e518d11a3e72c868f1cb90d664fd82e185c20d62539c5a30b5237d2537d70b010529ae705871e82db02ac0b640a3814605b2533c26d05690af615e83ed07c6300250bcf0d1fca399c87b48e9942e23a2062c0c50bbe3852530c5a91ac1287650e8aa907da2a8a52eca5d07e60fc45514a5d954a0fd459e431786920adc15a902b062e10b20c4c189212e0dfa52cd66d2281294e523823b04662902528c75906ce5742523c37d070604ec47d4a43acb259cc6094a03940631641f38be6948323ec038837e947f0df41bf8a3d831a340a4a7c365129d25c64b882ea9477308c1fa8b10946b1e3c0374a2fa892041c2314a2b8dbe3d52514d5f70c49266e3b3899a944b38d42ed8e1e944723ec3e4837e93d727ac1f183ed180527ae60783e71a2125264a48abb07e22b2a3f1c7e313d60fd456d4a1d87ea0fbc5a04a1987d20f9c5514a1787c60fb45ff4a1385e2283e9a482b694130534502c78f0095097e066825f2c05280e1f283f117fd2806104826893fb58bc0a249fb80ae016c0e149f38eae0c424f6c5331321210e421891693d70db41f887e293bf0cec98949dd82c650da4ecc3c716c9274e1e389d1879e2d5a4e7d40f1c221b32380c7a31a591a063c4870104ca1a024dfd507163126463c5969892e302cc1764169879e2aa2063d6c702d2031c7cd4969a80a10b2284c5110a12036a4a5c5a90b4637ca48dc3e307d63162474cc0b07ce343215ecc0d07ce343a0a6c3cd057a05346a748df8842183215ec2bd0d1e05341e68d50911300cc010824090b70f1c667469d803a02d20a6c14d0c1e1a2c444885b0d3a0d247c380c7116f1b5439848b190ba421a05ec3c716c502ee05e80ba9113053434e868b0daa401243bc52b0b291c7e38f8e2a90b7053421683490d3b0af434bc94b0d2e2e7a10cc2190d9d184e42d83f107ca2cfa25cc363280e5c6c1d042bd829a184c15e869d111212e40a687890c260af434e88771113183c34596c712363b0a34ec68b029a184c15e8169111212e634e87890c1e1a2c3b48363280e04840c6971b128e0e94340968b08d212e2444c2bd029a184c345878902d221de34e887586c6501cb8d881890bb0f1c394485b96a20f9c59e4859968e2d7234ec0630d3a20c61e38b5480c71e3c1e78062904b0fbc57448238ece1e4448e477d94fa1df21cac759072a1652258c021096120661d2880f86c6056c088837e8f9305043e44613857a0f3430947b58eaa19d42ca464b80e24a92231c4c108c518de94a85568c27192c5bf45f38f561caa231c4630c2511a63aa85812d150af60a68469297e09843c4868b05790cde2d1833688d31a2c1a4903d1cee13dc7c342bd86c60e84b2693692c0505363c780070f1e1ef40a6878b0f6a1e3c307868b04c2135c31b83c70be505363c780070f1e1ef43da86991b6609843da86990f1e1a2c15e85a31b7e149c3c4814d0bd61d5c23444398a4e17ac21c45698f3e5422145c7a3051511a63b687892d161a0423486e10ad24d3c3be47b58f1e001c3da878b0f1e183c34587bd04c2135c31b87ce900f35fc1338157064d1f2609c80348f6b1f243da47d78a4210423e8c34708551f266d7878f0f7a1e243c78261057a25c41e38c7b06c636ec0a6c5eb0a4e0e841d283f7029a57923e2c15711c118de1b192a5256218da3dac78f000d1c1625795be8dcb0fec2f191048c6f2384a0343b596d60ed41e58b6c8c1322dc57b83f318c113e675f957e881714c44a2440383ea0f561a3843086bf2c3c1fa8c2081c31754444404b80960f546ef8cf51a4201bc27c8b1301c237246e0829187d2100cb5085df030a0a42070cddf1ba234841af8b131b820fa4201818511d2217440580e1254e36d2070d4490b5a184c09280e086bf2c4c6d38dc107d2) (q (ReplayFast.packedGroup 6 0x1da41b685b90b6a1e3c58c843111fa180c343842d065a18543ca80b916c61064189831b0ca21afc4fe80e70d06035416684ff107e2114429889d07a20e2c0788f3081ab03547ae468382d605d45974651893e2e346728b031b1224846c542cf806e19440758411059e145420185190d06194e18c86af0ca51a0e01b80eb085a08dc58c87d281bf1a0c0c0816b21ba43bc06f8fdc8d0706040b590b2859f1a1c16746518e2e16d2240c45f08ca10fc36b93110c720c54368424ba3f64d5c10086d3049610b2208c0eb0c66535c58b42fd8db253a2167ca9d086100de0758b8b04e2106c1a4834706760cd42409407129e10441be83831d021d5c1b396792256008401b80550d0609bc15986af061a16d43438747127e10bc9f28195000a1f7c06d84c90026262424f86bd01122c9c0b582cf05fa194477387e8859f428485582cf1f9d1d1e30f8419085d1a0ea6b804a890b47ecab186d2890303ac1a482a9090a16e418c84810ca7001c5f84481890a16e4075883b1d020aa414d8335068e0d24319865303f21a1c3a380db07f21a0cb3e85dd08f61eac240465398361216075883b1d020aa414d935b046608ec19a833b068e2e2c138841b29ae1e5c3ce92ff0ea61a1c1bf845f028a00c40898485182a10a49f2861f01b659e44c48653164f2c9c5a384a51e6a3dbc7af93ef1f09194e0b5865309d6306624f898999ca2e344fb46538ca63f7c85a90df01be43ca329c989171a438460c864d0ca642da60cd0e921b212947f04c1581d6535c11d82a90f2e1d4c1bf814500621d3c41d823306760d2449f842e9827127c607cd991b2a364c0658d90971b36646c685eb1b1526266ec8db10bd636f249fd6790fa641fc94f483b81d60aa414d8b8b29460e7c2dc883a865f535c19748fda946535c59f48678a32139449f80d313111d1e28c88fd09ca1a0a2f9d3570da511d63a8803102ba18e4227848b24a6060c94690eb0716463a075cb2308ea30743a384750ed203ac84786d510ce17cc398842d0dfa3062433c74708ea03ac0638b8b08524d1c6099163280a2e323a3c43101d60d0c23a8b8b182616e4041447581d61d1c23a8867147b501c36a876906fa10b43ab8c0e90cf11d43a3894f01d61b541a18c15061a59e461d44758e8e253c07586d51d8610c41be871d2cf211d23a3c74701d61b543b48867254a0dfc3ab8a3d085a303e3ff848f083128f63a380eb0daa0d0c9a38c15181e30ea433c74701d61b543b4812504ce016c0a28029147a10b41fb87ff0e5a1be4708815503ea16d44334a3d868628f23a3c74701d530ee8b186b48e8f1b5476184310e3a28f41bf934708eb1d5c36642e785ce18ec12040eb88ea03ac61d44758d7203ae3a3894f280e1da4186951b06fa0e0c3ca85b50eb21d5c895801b00421acc075861b03ea08441fc887508ea47ec21696790da521d6a81975f25a210b2075c7472a361044359838322560154010830d0b6a1a1c1be87570eb21e545c594070ed210bc21884750dc203ac381849b071a127c68b8d9916065d946724005800a1b32433c30110cd1d1e3a3887518770c642dc87bd17e10c5618a82c6986b303491480050c72496a606c6cd0d9e025c33248758f3a1e5ca51875306fe016c57d85b5028a186c108818c8e8f1ae43b49233181a1d1c21686b30b6a186c0fa821110e91d1e9a386b90d661e045c59291085204042da87950c361d1c10892c327ee1acc319950323f61b4a606c6b90ed248cc5c58c35181a2bea61ac7950ed208f4359863313fa264a613d3010705307ea8d804a983716e460d4c1daa362fa260dcb8b0105306608181f90a16036c20c80291545120624092bb24cd2c5e58b804a8fff489c3ff4c0f981e4a4260ac5b90b6a2d3630d91a8818f512c063465780b64812166cf751ef63ddc7c18eed094a195c6c940d59ebe3ba47b48f651ec23c6c7ad82cd01a9219e5a68305860a09ec1408f7c860b3d9c149917286070c0c1c5838721910c0e88c917a85fb0bf418283032335035e43380d698271e5c607c753147d3036952812104ce0902605d2c3258a10b2601c7530eae013c4fe4c01a29a059c8764bff806200840a24bf9a2560e0a5f8cb8b13012fbe06681f887bf0f7c9564be9a80e012a5c7c4f728512e361cf804a97172a641b18afc96e3376c6d38dd71ba22bac6cb481986c61e2440c4b178ed22c5a5b5c293051a0a048a847178c3e10c223ad75916e1060e0c184750e2e372a43ac78110ea28fc3ab837b16d52dc63e984a2962336a46e98d992b56370a586cdc7161a2c425b5d2c502b224c401087d3001e128a5b1c5b516bb186c3d6403b807600e40014b4d974e596c5cc4b279eca3ce45938f72968f3ba47778ee327de3baa59fc2b5065a10b2597c003205a409406f902096573e8c0b78f28965305bc1c58f66964f4fbc7c4432f865e10b227fcb271652058c78e84ff1e3d017602e805f07052ca678184ff1e092c9e770816300052c969b5923d02820e0a56dc45b15b51ed63da861c96474cf49a28382833f067c8fb91c50e1e47b258dc0d916352c7e21684db08612c6e067926728c9039696192d106fa51b41c140c381ca030a58cd4070466218258bd2a515461e24b174b1599e21a346774b0f9ca2078c59d40c39c2e393c2f580c2961b347c6ee8cf3052236fa072ce0f01ca) (ReplayFast.packedGroup 6 0x2a640da808281d71be42e440df833609dc50b40d59a6a0f7a01bc03701aa2c9459183470f81035601b841b0ed2035406f87090daa423c2b18f8706924ad44838a3d24ce4e642fc80c9047608cc398952514ee288c35686a9053e4d5c01886390b76159c0ad801106f6154c3ad844f0f1a1b1c0c18385134d037e0ac8be90636035401b823301be3a0425a92a50d0e1b5c07540df81aa037c01b831b0466149c23d82b500ba288c1cc8b3f04be45f22a4c981030205bc797439980621da41b183991271149e02e8097087e288a23dc1590096035419a829b04660c6c02e80df02b200dc9528819027215440039347186a1b5c25a86650da61c1c8a384e50fee0b3218dc15917d2037c06a8037043a08ec119847b06362cfc15a82490e424a9409c83630ed229dc332875b07330e64216431b81aa037c23d82b5046608ec18d8159006e39dc12f8e8114ee288c27f848b140a30946e88b131b6a37046ef875f07ea149c2f5828e89ff18cc3b4844f0cfa3b040d486d288f70354119823b006e0cd41a3847b012e0b9c511447b81aa0d1c19a829b046608ec06f831b006e13fc7408a77144618e4227847b2cf2092a23dc63908f6113a27fd2a5103204e49a3815b06c60e94238874f188a092c2278a22863708dc377415981be035401b951b06121e5c84894a3043a08cc54c88fd2586494c0c184ff018210a44fb40e58306030206fc0df17d2056406a823701be180c10e84510d1634d45028dd116261f1c61240df82b200dc06f83830aa20c3206fc15900ba035401b97632e6612d4332926d122a535cb028271043a08dc14f82a9107602e4218842d1532039406f84030fa6011206fcbef24ce02fc38380de82b305645f4868302b3035401b94d702b2501c1be8383061a3a043ac875706ca05042a78a23065e084419a9679068e092c22782e78932036a125d1fb0be5056601b976301aa535c138821d046e08ec119829f055220ec49880b90f2210c42168a9901ca052c9488bef24ce494c383848701bf13fc0c180df16523cb2072c5b309b5035601b876901aa501c1be83830eb21d4c3ab81590daa423c95a80e50a9e0c3412586b50635092e36a86f90ce1056606a9407183e1ae401b838302820df41b287570ea61d64a038769061a03942d985510a9e08448d486b31262288c0ac91fb0cce1b4c163974117de10ba0acc7570eb2113c35e950281ab00dc3b481590daa423c06a85490aa615341bf87530eae0d9c1b29291125e132c3ea86b5018f031c76140d582b200dc36a92b50ed2423c12580f10b76214c06a86f922c60504b6394b281e31e5c078879c8497056401b86d5256a1da484782e70b7603540a081390a96092c35a94b322c5092e36a92b52896092c55486b485cf1da401b81590ac61b5495a855910762a6412588890e8e0354948814124a6060ca5980c105ce499c24d47478daa158c3b4908f0f2a15142a7837f0eae123c3ea81a909475bbc24d424b9d86136c7cd4159806e128c3a3824b108a0564430424b806e128c3a388450ed21b64858824b0ed521163cb879d0ea615441bf47478e8e211402549218b760b32422c4a3006e1d1c54c821d06121e5c3ce90912ec614543a9837f0282153c1088889163602e4607849b093d128e35c8747108a00dc25186b2916733946c78d171606362c4598d8c8947302c31983e10b66222458d84a315f6136c216810127ed211601b874715321da436c90b10d721accbb191a907c2302c2a785fb0a2a060c5868fa5108a060c2fd898913ee227627d8cec908b136c4c94747806e4a9441d86b90e8e154442288618f7a579c34382cc908b00dc2a887690db242c43b5c7bd05991d1e01b883b0d724a9409c836302421da43de88452e36090440c863b0e0a1dac42987470b2e34d44308f6b14324ab45d2486182b60e7c21480d690a716ec18d484586c6048495280370ed21b6411a90b104960c6c3198e850962208a41dd2a50ed24a8c3c2854f0a8e083410888608e331c6473840e58ed20394bac842c8fd326c44d247df84c220623a3c14b0ea24a443aa85cb2cc60dec0a0821d0ed21c1412482090f22503430182411cee1c865108a2d146e29345134717a58225a2341c6030095194e9a18c3c8ca34d6c9a546038d721abc14f88188ab31c8439387ff086113fe6788cf719de032c679447b88f6036a208c0c901a20d4a0acc05f0aa205621c5c1830bf603021b6cbef08550cb67b58b9f174e2e840658ba286371e74167c505059b159c0c185fb23e5092e2dd8797235203c63a9897e81d7154c22d90f10f910356b308558806f1da401b80d506fa300c1c140d5971e00da022d271001e1b4a01bc0eb0ed22e2c01b80450daa423c7c38a3d04761ffc5b1872d01aa00440a2802902aa100c2eb40d58ed203ac0228f87006e1b5451e823704762d8c11984810ffe1cc439686fd0df61f847fa8319053e1c245c5841b0d0e12fc05f81830d8e43ac8c7838b134d011601b80eb08220114a03894f056e0cbc3574045882200dc0758b8b04e2087411d8233046e092c24082cf01aa03c405c82cd163210b41968c0f093e24cc06f831b165605bc7928f23008a3b8218dcf931dee12947d142cd8822035432940f181aa2e2c34383010bf6060c52f8fa681ab0b3c075823b046608dc24080370822092c5c582710836)))) (q (q (ReplayFast.packedGroup 6 0xe0c1a3833506ca59e43ab875926aa036c2ca84e909e21b4a021c043006e19d4a0392a502420f84218820301aa1da40b8878b06c606ac5518afd147e00c429983a51be20a7c1309544835716b40d584bb08c5080e3c583630ed219ac1a2860315462bf42998df104060c42301ca8d0355035633a9407006e1e2c1b1804307c2180c1d28209254a10b41fb812502425184b8d82610d062a8c018853313221a1c2cb80d48d071da40d58139158e12eca424603806e501c3c583630ed2055c57e852b0356083449c868709690f8601b86750f160d8c02183e10852180c08781ab0cd62a321f0c675008600dc3b483e10c071e2c1b18121254a501c3b48aa313fa2bf401483a50536501434b86030bee0cc21f0c5ad0b9606ac1f0960d0f5919d6021803709b7518402543e18b5a172c1f04043806e1da402187830f321e5c26d9407254a04841b1826713fa2bf4b498af1074919465dd8b7d179e2f2433d8ab68aa72ed42ef8bb289c7339c33d8cea834f00b423285528087010c01b804b254a04840d383450ca2512c063856309c61ad2328c04b280e069c11a80430dbe0d1401b878b06c6048495287690cea4e142a9821309c62bf4188455381221a0c87844e38f16080c271447594b60d620d3c03700960d8c09092a5280e010c3b484750aa60d24a9785630b7a48ec1fb840f034e0c9a2a9c5530096010c33a80370f160d8c3b48121270a501c11992a50dae1eb432886830cfa1dfa341c0970192034c3fd84be8cfb18e43aa86650b7a264233ac04b006e0d8c09092a5008617444c281390dae43c43324553809600dc3c580430aa6158c2f9860386c628fa2f9c3631f0e1aa413081888aa7012c1b18121280e00dc3b4855327a2090435c952b08d211da2acc1591545101628880f5097d0cb615b866f055d04061cc86ea808700dc3b484db280e4a9409083630f16010c3cc94a313fa2bf41d2829f0cc61c5a021c03709b61e2c1b18121254a501c3b48043088e040419691ab0b7a27f457e9246865b00dc26d9407254a048402181010f16080a0d3ca3313c224ec50d8a15034e28da101c3630ed227f457e867482030d8c3c58769088e14ac09c820d02b25212021c4db02424a9401b8203080a136c0219407006e15643c583630ed214ac4c2820d0d6e501c10e85f317de07e41348101065917cea038121254a04e401b878b06c617cc2078603083a1992301c241268e0b8c61a45f3874250142154559806e136c09092a504060d7e1b1815881ab34d40038b7106be1dbc06a92ad291e28ea021c4db080a154c00386af02424a9401b80430407051401484e28087136c9528363006e261409c8043040603240fc4203824219920c4d6d70741010e26d940700860a6c218404389b64a9409c8363006e26142958405068a1454a03951d046608743c581210ed20e840c49271181e010c53f85fd01a61992021c5510a9e1eb435f8023008605ec101455386c600dc130952b02b22bf226dcafb09b6154c21645018a020a3414091548aaf33cc44e8ce48aa74ea457d454b8f061e5c9fb810115f514d62de912b004246ac9aa858e86c30d841408a168a033d5c13a8f64883b03249b14405806e1da420287830f324a3ca8c841d06c62a8c57e85330621107658f8343126223643e99267085d101601b840506920d0c20e9407254a11d61b18475147d138e1b187690b7a201a23ac78b0ed214ac32b44418f0e251c344441d880a0d340fc884b080b10c401b81f9019210142de804b254a04841b1898502721992202c42d086207e4064926717de00dc3b4804b280e4a9409083630f160c9c91d8157072e14acbaa8473089259c2193c78b074a082419382132902111c2029544881b4d54b54938a87c318a4311810527b2138c28c43d58aa25aca185c30b28ed0e6606c80cf06a5037e06f836086bf0d7c1ff8dd886b318cc166d15d081600d213bceb91d7641b20acc6330a01047e36a861880e713dc6134037806e01cc5c78382806f01cc01b813b26024cf41ea923c80e700dc13b8873006e01cc08f93130b9e07cc1c183592d19047e01b813b04ee01cc98985cf03e6047c1709364823f4c4c0f9837d2c6245e408f974c80e700dc0ac85b50ba604fc40a885f2e663e7c03981ef083a53aa039c5d3027e3e7c40a805d00e610c213bc159006e16ec9898f9d0b725bfc9bd4159806e09dc948875306fe0c341f0879d02b21acc1548431036a5bf413b92910f3a0c340ac83e10d660aa4218875306fe00dc0d992a31d02236c14f843b027e0c040928a99043a0e6428a847523f6304a13bc037059a103420b843b0ace2fa402f827702b2119401680310882012c9528aa9000e11eeb5f8980882f25e409f8ada881b0b341cc803687bf29e415b4399840e117c25a926d027e213c4e5855686373ea40bd914c859b00dc4fa803702b20b340f9840d082e138cb558518859b00dc3e1831902b209dc1678a05029a0b32167c515110909de0ac86b90d5e1f7c025425f9bb6365c27d8dc8840f174c2ea845e82b3225401b85d30b9e16d401b85cf0baa1eac12f968704be031c3ce8159006e174c2e78769059e06344448535059a012c3078121040d097e01b825f1f0e06d413b425f84be09de9528a990021097e0ac80370f5604d409d81b508623b0c38e94b318190566a0380370706) (q (ReplayFast.packedGroup 6 0x2c9436684ab055d054e13789610d5a01ba044c37d070604541b287c9032a05043a9875907be033406782c7271617f42a5857b006e0224948806e81130b1c0a080b90112145401b841303f607143e485fd04e216ec2a8815304de1c1c17080e5091648440ce822f03ba059c13c90bf219e431c212897b094d0776894913d0e1e44d20cec0c313ee33846808cff23f233f20a9c0b9006e07ec13886ab12c213fc24580e50542054c0c190a902ce448a0a9c515082607ec0a9822f033a07743ee863f0306472a0eed1290e2244d20ced0cd02ce44ea0a9cd350826030c0a99111201e44e48cc91b3225e067450f41539136104c69785890b061d7c00682790fe244bc31f8153111e07722bdc7570ea621dc222847d0e0e1b4a1efc383164a0df41b287c907be2c941c1803703f65c2c1c54579890e59a412543df870605041be8365006e15e423e879907bd15e61be875314a216bc03743df8d5e0f7c4b04571aa8e110a2b0c647222e11546f3454b8eae0c9c47d44db8f421e8c69844bb8d1e1a4c34c8e548313062406144b9a68e30d2002c2c7000911a67038b391c7620246a044638c1e28ec92c8a868377252c0dd43d99c5237b472d8e0907b22cea20cc6f32111102e622877e87c318e4606925b0e0d0c9e24b93fa86371e444fe42e18c721b4a101ce050b4e39220edc4551c0d06ee71b94371c0906260c480c50d1a382c51240c5818a38e42ed8e22831305dc346871e82ef0314725410f9bde076c2b085db1c51012e8c891ad21da446c0bb91dc808b4dac91e804f0705010e36c82f0806f010c01b923100e610c2021c03707064c042188037224a0e0a01bc03700860114a038121009607cca1d85cf26263e74207936501ee0b8406d85070bee282a025c043008a4a940258189280e0484087802b04823e1c0da8894831320d43fc410f8096011495280370f160d8c09094070ed2043c82d951927a2195c2b983a4821f011401b878b0096043c090836300865bfc3b49385254a501c53885bd037606249e88657074a11a4282831b23223ea48f181b5050221041284189808a103c01b878b06c6048495294070ed23e1c1a485f30466062437a8326837700dc022878b0096043c1fb8043254a0d8c09094070ed206ec12093d10cae1ad410783a50b021c64aa88f9f0e3a1b9a0ddc68b00860114b7f85bd14e20d8c01b878b0ed2012ca03821d254a294c7c385f30a62111c0ec81b529b221042ec81bb1622247c88287751bad012e02280370f16010cb7f836302421da40258345270a0f8404b8dd50406528c74286b287c301140908363006e010c3b49407009608d418586390efd012e02292a5024a00dc3c580432dfe0d8c09094070ed24e14025802b0122025c06480d30482146c25f83e120b6535c2cb8a2d140e289c5108aeb14190f8604880970f164e1406480d30a3612fc101ca71146628b45038a210e722832025c04502420d8c01b878b00865bfc3b49385254a04d4a03804b0972195c9e894b3081e1d541d296430b024a8c53882030f7a4644b458fa923c60a0412880d58dae0012025c04506c600dc021876914a618e4a614045806e136c021804500961fe41a18ec31f3606dc3f997488097011402180370ed2012c93f8e830a2a117c06a941b065f025c048849f140d03560218037009649fc02287691d06117c8ba8783061603540198031004214c4359894708fa21d4ad084eb15f607bc007833108590c2e5238235047a290206ac043006e294c11b96ad0676204401980310a62217c3a980d480af00c43c38ad4808b015c022842d1262010c21881ef0fa6003c02595cf0a2e1b54396406b87ce3352022c03700d6010c022837f027604d41be8057126200dc3b482030f06416c216830b11b611cc3598c0b0ae259ac220430b8a6218e43ad42038ed21ae4357840b14a5011601b806b0eae1d4c3ac80571262010c01b8769008a1acc218842d03de5d04bae87d3001e2a14010929e808b0d9402b8931008600dc529843103de103421687570fa60404222804482031d4c3ac92be81ab0cbc1578ad30cde1aba02bc03700ae01ae8ba804a80af015c021806b06fe0ce43b48723083245c2035c93100ae01ac1a4888911b21d5c3a98759031a035401b938b0202542c8ba85bd2d2e2b4a080c0570eb21da419c875303521d5c38e87230d99015e498806b01aa4b0c02180370ed2015c1bf813502760404120820f0fd2416c8ba85790d6611049fb81ef15f506ee6dc8d9f1b8a56ac6c7410180860dfc09d81352586087401b876914a60aa42059175000e29c42de9191140a37446eb8cf51bbe5be46ed405780d64b0c01b87530eae0d9c1b2837b0616090408087db00ae06ec10184bf0096416c2bd849f07c1080e3a9820300d64b0c3a9875706ce0dec18583650482015c0dd8889268e105ea4a91d487c32e541db8ce48623574c6cf41bb8086080c35c86b32a064fdc0f781ba86171d4c15482038f2e012a06ac0430ba604fc40a837f00ba105c1b382e129d501ae4988043006e1da442f838306fa291c09a87590ea6035419c834d040611e423e806a84072b4c46c87970fa61c8c8b840d580860df43a98759070604ec49880370ed2012c3cb80d506161acc2a58a8481ab010c01b8931148e012ca6b8335068e035423c806a81ab0df43a980371262) (ReplayFast.packedGroup 6 0x1d5c1bb43d3839e1f2c92c892303bd0dde2278c4514a50d5631c80ea86970dec0e1433f94ae29b219ed4d703110a46008809714a610fc40a84eb006e104c148815f0b6a0cfa148c7690d86004404b8a53067a00dc037843f05210cf6008809714a61d4c19e8a5102be10fc40a84eb006e104c19fc301045e01bc8648ff5248a584438392292cba44b219ed33f0022025c529843f102a16d43a98011012e294c22580312ab505de3cf8ec6818b03140bb43158f3e1c02181c3ef15850a8612d82f924ae0a8217ccdcd1b9e374c67782f91a9d0ace69a8289286e254a150c6470ac220cc22a8d9285231e0ca38426f871a34d43f888cb054209e46e68dcf1ba60be4677425b871a368c6d28da91a8e0be467341df9a72395c6be8e5b2c52394a0ebc443286e5a020c0c2b714f20aca099c75f122e232488b8dd8823f1b5c9fd83150d95046e7148e090fae2cea08ac4bb0dd9042e1fa83ed15fd03f60f181e11aed01e6410811a80971d546228790802300dc008804500f203f40258bf905560452025c04b002201cc02280ff021603f6008804500f20cfc5fc82370022011401b8079067e2fe415580cf019a03f40258769266601bca6b87970ea61d3c1bf8bff023e1c1c94f40558b9a206a021c49f1719004602580370022006c01480c901a607dc18181450b9606242d994612c29004602a837f008600441b3938a80ab00dc021841326aa08bc0c084130831010e148803700961da4099823706ee44ac02a81d704b6186c02187ad067a077a0ebc1d706ed04ce148803700960d2c12d861f0c2a186c0998383046608eca9d840d00de535c1378481009651843b480371036104c11789890e5e039c7ea84a5218504ce1a58291031204cc025861b0ed2206c02594d728c21da430d861f0f5a1854847803726aa099c12d826f08264b243b4922d055e299c11d879513fa1afc60c434b8096075c1bf8367031251840ae899283af012c0c494612e1600dc0eb429180960cfc148882906fd0a4619f804b0b9600dc3b4813906aa15541a5829113320f7c30083d2883343240b58f8a87a7423c1e943dfa8c201ba0c0c16f03023c82196c6290c4657dc19643558eb229d2148c33f05210d2e22d87b4867f012c2d98188865b146406c82c710cd012e01b804b01922a24022941b01a607ec2fe81530182271c4f289e313e10c0ea0d8992822b1e7403740f18c5a09e2044c0cd04dd012e01b81fb009608dc1bb814f01e2022408a8291a6aa020a08ac03703f604540ebc413033b08bc0a9c15302f6059c7904153a12605ac79f4115806e16d42bb8413045e054c0fd811482a7054c1d98d071a9a355c1488d4a82a733b42718cd481e308dc19f86a92d6d022602596ad0eb20d941bb8141144608dc3a9814f006e0d9c3ab86d903f60224078815d0105053e022934901fa010a078c14f088a11e423e832a8113012c1bb86d90a9e3e7a025c0890096013c7fa8188809f16d42de87832a31012e027823b033a07141bf808915fa1b5c11980370ed2054c02592450476051408b803103ce0c0c02bc783029d012e0448a710ed200dc0278233047606740e2837f15fa054c0a2811303f603c402b804b0fe903c60fd80f082a7051408b80310dae08742da85bd0f060d644fe862b1136079c69a85950bb208bc1c687cb0fe21e5c49188cb0d16054c3218cee838b23ec0d7854a833b02240c4819d0d5a4bfa0cec189011206740e281d706070c0401b81fb082608bc8648167226d075e0c4819d20b50716b038afc833b013c01b818904760224119821d0ed216d43c181c503ae23ec01a837f2c5e18ac44d8d35071a1fc4465819d07660a866a78d450b3619120cecd3519b233b40ce8bf284f31d7c98d41e78906502c83580d90431075e01b823b006205140eb82ab25fd071624e938a822b5cac2e29138809708cc01b8271008a48c4155829d019a5824163804a80af1da402b88fb06b103c600386af1801015e53885bd006214c40a28057000e1abc20c4089809e022436a80f1008a48c415580ff0e6103c604486d501e2013c119823b144600c401b81fb038a0452078d1a90d5a03c20eec75f2a0907163cc8189806e01ba075c6d509521b2a044c04f046608ec5118791011203aa08ac15d0fe903ae018815d046600dc0fd8271082606540758045269248c4155829d01fe033406782c70096535c31c82c7064e1c1c17085270f3a165c2fd8413045e060c45991d9201e12948e5404b8ace16ec89683030096338c670869919bd03ae018815d03f6264c018815d0c7207ec3b4837b0eb61fd43c085fb0182020c0c4879501ad022601b804f046608ec51181fb01120dfc0758993008a033406782c70bfa15ea075cf631445022651186390f221da41bd875b0f0601ba027c03703f60e0c1be81150eb21d4c1b280892256013c07595190b7a29bca8c912b009e2b4c29a832d2cf2458a075c089070644ac027803703f603acb8585b5010503ae04483832256013c010803706fa0d943ab87530eb2045407580cd019e0b1c9c595a70bfa4a7c2de85950e0e203435582b2833b155ca968ce682a70ecc4728d5681d74e2cad385bd01d603641aa946881d717f406d859503ce0cb4241408986fa0e0c1b287c902821d5c3a98759006e1da404486d50faa126424b859301d60d2c0a980cd0dfa))) (q (ReplayFast.packedGroup 6 0xdee14182e1057e0aa41b3c23b04660d8c01b87690f16102c1d283a10c72055c54488e085531e3c141814d063200dc69a86a505510c361ce80d6857f0b84119823b06ce0a0cb7f814d06c6040401b876911360afc3c5840b0c7206ac95281250f9214dcb4a830c857f12ac14e829f047608cc36a92a5256a00dcb7f81fb00961da409c833d057e113406b43678ed20b8411d828306c608cc1b3840b053e0a6c08086d50f1e0cac55186652c1e0324b20432ba54a1da41b1840b0c721b54014832b0c3219f21b3c2e1053a0a7c141814d0f1e4a941b2c3190b7211ea1a5c1550d990c7614d829f0e550aa624492ac83cf34d418641af8cca06bc01a410185060d8c0f3831d05060aa42cb81e70696501c10e852b254a04e40a080372dfe05341b1875d130a033433287ab019214dc2aa889b08a25a54231810109ea4964a188a8f0dc62a0a1a5c2e1043a0aa401b828303ce5bfc44d814d0696114469a925912d90d2e0f382e1047608cc02582a90b2e1e3c0a58566867b2a24622815b2d250cde14e80d683cf0a0c1b180370ed2079c3c48261074218cc25787052bb22a2430e432da63a5bb4526426f882a40320f3c2a9050605341b180370ed2079c3c582e1043a08cc11d840b0c5618e469a826f14a62a24527896f074209e412489eb149a290a137c769006e0a0c0a682a903ce0d8c17082330476102c31c862b0eaa00dc44d8d35043a0a0c0a682a903ce1e2c2cb826f04f217644b787c50b1d09be3ae83cd0f962984491832d26de09ba196c5a91acd0cae08b899083cf1e3c19b8a972a7a584c539894b2c521b8c0f341c58f3e1e8c39e8d25038a34b218ec78904c218ccbaa430d8eba4ab41ff876f166e34fc71c8d8303c20812181cfa1028206bc3e482590d5e2582159c64311962424159879285c3501c14142a985060d8c01b837d05521e24130952b0742203c5448a80857b0d8c1be8233254a04ec09a82910dae20e401081af0c950aa6141836306fa08740a68037055223a426d92ad0ede1792154c2a90e6e1cd43b782bd04f10aa63c994131206231c15442b3879a2652154c9eb11d220cc15e42a18c5a1972148c0370baa5a0c2064283806e28d2137c5a91ac5096e36b8f54849707ac0f08b2c840334541f48b0081fb03f40f881eb165907de08791e08217042c608810b060507c607e8afe83cf49f4ac741c588aa52d4a2d418987da56720c0cd2b07c6359208dce291c12167459d8d8707de046a0b0c27700460584141416f967630f46c381e107b10576100824a816b380c7198d3916625ac46be406f818647ca02cc0b500b253aa02ec05d00dd054e83581e700660d520a7c597283a159a080c1f70c51033631d8020811316cc233814a808b012c2ad403f88aa362a010c66507be02546064011807e00442e78769211e0082021cc0102de05fc84f4021806e104c01f801100420dfc09a813f031258c4a3086d702ba117c117808914a6025c0648a4b008a010a044c03708260044010837f027e00fc0c4837d2c621b5c22f9461067a08ccb5686390af208bc2e7807304761da409a815d01121e742cb8d35020101ce0228073142228a2044c6390dae117ca3082a905560a7c044844f0ea2010e94881530366185430f804304dd022601686d70b9e51bc24c86bd0d821e5418e81f106590086008833d0eae31145298021007e173c0668011067a1d5c6228a53004200fc01b838310be0224b96830d038a34d42cb972d024a1a9412d408980220cf43ab8c4514a600841b286af011103361bd8237016b0d9c0e282f8811306044b08089008901761f383ed1a2500fe0088037007e294c04a801b00520174b4187ab181901be60283e3182100fe01b8011007e0a44037403f80ba4c4401f40578766354201fc037002200fc02e842508920084018803300ad00fe01080310066017400880370c7200fc02bc6cb05c21eac36c82c7019a02d495e9570807f00fc0c48011087e205402b85970f361e0c1804057807e017431c81890656004421f88151a6a040402b8237029d015e69a803700ad040640a8033006e060411b80578d4a096c0928cb8807f017431c8189065610fc22584330d16040401f82ab061900fe28a8011102a34d401b841304e208bc1c6803f00ae087411b86a50541015e1c18057060100fe8eb8f8b239e472401f822b0abe17ec0c191da84b70e3412d88f7114a0aca080c76903121e54a378011087e205408085b486571aac9914101893200c49c5810080bb00dc008805d084a0cac2ea968314a610f420c432b8022017421280370656294cb41809501a213bc3d5910d0996120a195c01100ba109401984490656132c55f80ea86570174019880d002206242248021084a13bc01b876929ae0f84914832b090e1eac36c8783016a01140ff844706960aba212c097088a294a20cc6d70baa5a746ea840d94a60dde31c81af835e0c9a02ec01113ea00440c4805d05233fd4a8c875306fe04fc027426fa19605ac7c6405d8312004402e826f08be04fc65c426f902a4bfa02ec18905220044355805d2d5a08dc1bb885f08bd0176008826f00ba117c1039733027e0be695e958a84df0624355868b006e0a443708011102a0ddc1be821d1a6a08bc352838d05f209bc099873728590f8606680cf0e0d0f7e33286c50d7603441f043778eb2) (q (ReplayFast.packedGroup 6 0x3d67618f9b24ce03d446e444587e60f94576440b8ece102a173c63310460b9c2ee443f8ece174c40b443da81e1ac48204425915e325a209ccbf08de3272205c6d921610f7e645845519350f6622a8da887971e2c0ab85332b4d0f061ec83cb07810f664d183c512bd0f4e2d48c7281e7150c85680f2877355e41e28072875f1d544f9437f8ba6007409e94ea86f71a74a78436783e6173c7f442cd859a00d43ac847d0b290d562ff967f09e21cb219fc52b1ff218dc19f4345a892130429585ad067f041c4c88142867b42f496e885a8657328464e8c932b2e325a190c3ff2bc50c762d48b5880cf019c5f243038aea2b42180cacf2d463142170c86d1899072e17d80ed03964b3a167c2cf078a0ebc5b642cf96aa0ee462142c7993a50dc65a42bf8b520af615e83f307e22af215ecbdf07ea2b3a154cacd07ea0fcc5ee42918e7a14f418a428389ca13c4310424b80220f341e78b92845b168495940eb806200bc07586cd045a123c163423b826a0d8c3b4823500e224e43a28dd4846f0254b4187ab0b4908ce2ea881a82df05bc3a141e18db211d20efd6430749077604a8091019203444be41238326048a0edc073178a16845e641bb8c6619c204dcab31696026c5d641af876a2dba0b7c3211b0a0c840b7418997022e242378b8282df0c8c6084141844609e209fc5231779046e22a97828203014c1be8235144501ce2d585a3177d012e3d087a317f500460088363009609840398787074200dc544804b06c61da4130952b2bb2055c30e407380961f7c008405985522bfc1f48d128097012c039810100b2518400883450521040620980110202012c039878302dd0406025879900e503362d992a280e7012c039801106c64a94a038135046d01ce00883df02020334039410180961e140ed40cd8096004495185b303bd01ce02587850b6a092c1418e728097012c0088345019a01cc02c81010579033602c804b006e00441a292a5280e04ec09a8233035d01ce02c8a7d009701cc02580cd082600441b1878b00b21b6c01b8afd0496403495c831c82030afca0340cd809601cc008834500b2040401b876902e23c9c3d8889b03f616dc2fd810f22962c3c0f884212c164c5a025c3df028204e402c80cd00221e2c0398037068a226c1b181010ed2012ca1e8aa1152a27bc4ff8a8b14da29ec3ba83fb03b90336008834500b20d8c01b83df0272050419e81af00661872042c21d04f101ce008836300b200dc36b80730f160f7c042824b04ba104c11d878b028a044405ac415074502161b18985027205040664073806e00441a2810107be02d43d881251136073c0428917122201cc08d88a323fe06ec9b786e30ca606241bd40b580b21b5c0088345006e04e40a0833d019a06bc1198302810b361459c8e2503c211a2039c0b505c21a3469e8d811c0a38dc4a596b080b301cc08080370ed20164042801106c64a94a03878b06ce04ec09a8233053e102c3328797067d021602c8073020200dc3b4881f0b9e51848478011068a4a94a03805d024a0874042405980e6040401b8059065600441a28363254a501c0928135043a08cc19e8a53027e54841aa81cf00ba1ec479385b72e3a1f2c3f885fb021e15c449188cb23ce38147018e011bee382488b864d0a0504fe22f83010b6a0b3c3c2813f1ce50cae02c8073020200dc3b485cf211e00441a28363254a501c0928135043a08dc02e80859a6a021211bc7850f2e04fe14f95be80b301cc42f813f102a25e42e9823706fe5ccc02c429b8eee1dd470d424b80220d8c57e83a480e7092c00880730f16104cae483668497092c1ef8125002201cc69a8037068a226c13383d3082608ec1b3814505360a7c19543d38202004401b96190109012e332804a84970044039878b06c604043b483df0356261409c81410c7218ec332948524b617f4a6f8a3283bf092ca0341db86c604e4adf95c9082502163d887cb0fe2248c46581df07b23ab441981da80e701cc0088413010a092e3c2816f86c62bf4ae483a4810b0f7c209821d00e600441a28d35006e226c08080850daa040400883450f6208cc01b889b06c62ffc57e816f07a612ac12596931b6a53e46e043d38daa0e941cf874f24e2092e25180ea810b1ec400387cb0fe20f4c49188cb1d5a445c0ef407380220d1401b810107be0494ba880730daa548495a810f0bf607ec2dd8567010a092c8a5404baeaa1d6c12c804a82ef17ac0bb441997ea396a039c3df028200dc0088139067a19941b18769082608cc025875b0f0a001c357892100221e14357821d02720d8c08080370b9601cc20c82491bb637446ef8a4d1bad106615a936926b9104ea038010881b096412e800487bf4a9400841db83b637aa1ecc8f70fe2229446586450e7e18b42a08e04873b388470285991c910e363aa8639289d02d670e80b50b3a380a1c1cfeb2062000a1bdcd6f283e3592170cb350d1a2cc2042c1fb02160212154c3ef07c62bca042cc1115fe35740f8808483cf126c3684101952604040f386a900221e2413089f885070a7ca0341e783ce0b8408082830f1e0aa42b182bf86ce0a7c14d8295052208ec11992a506560512154c1e705c208ec1198283006e0aa40d78139254906be19e81ae83cf0b841bd82832dfe0afc1b381010daa053401b889b254a049495a957503cd) (ReplayFast.packedGroup 6 0x1b84279452784c21e24b7b962d02b513ce0a383f70bfe239c32c88b0898b102c251c5d10dbe098431e84ad0b7643c4142878905ae098411c879111ea4dc40b8d6bf2a5503a636f833b002205343c786af28963e6c1fb840f0a1254943708a2b028e0c642dc88e70cb23a940b88355116100e622d878f070a018c14f82ab007219243c484ad01d20c64244849d8806125e36c8e8507f206ea244c063043a053424440e980220cec20d82710592102c3c795750b7621742fd918f23863e9c17b80e921760ca201cc06305560a7c22d814d0f1e1abc36e944b1d863e6c1fb840f0072125c201849c892f1e3c18c801124ce4e64a9286e111ce0f1c23740399d861b7419d801104e20b2420587090f1e55d42dd835524ce21743f0918f23863e9c80c82f700724e22247d24108611226251970088b70044a5f41a78036069a1dac095003600b404880972e925132195c3b51aad0c9e2e8832708b6125c16f84c486070044195833d12060f1c209846f0606405404f83de865700441e3942680fb00443c78f27067a242c460890123fe24243e68903114209c41e3846f082601f407684f319150c0e64e8c9b013e32820d1c489029a1e3c79387931216230448091ff120622842db848f0a4e068c195830301f2507c6554303829a0c0c2b687a909e627a2293c3710a4d068e65e8ccf1952326c56c85e303464452293c8a1118e445c32194110e7e0fcc1b9853f163913ceacb809e894700440a6857f0a4e128c573837309e6111a293c56d137e167c2ba42d7805e0da412c95be814f1b5c92486cb27f6029c16b45038dae3b3201ec0af0dae53a42ea803d1c6113fe142890e89e71db441090bd255a506448183710e7e441a26ac9172aaa09e204fd0bd12121f3446b8903118e1db43169117013e5594a4786e30cba196c26a930b09e506ce25f81b3215d00f60f786df015e0ceca748a630586036c24a8dd5007a2464988928689bb061c23944938db64a02212c3992451072e36b85fd267e39b20c3c03329d903b64459541034a39ec3398187129a26ac26e81ca80171e8c2b24001834a25343398e7b030e177c2f480ed05f60ca4967883d0002002c4418a550926209a03ecca5192e01f4643437b884a321a1b3c36706f64af2263c4c725b90fa655783e916ed0f8e13d8a4c80971d7c3e594110cf2089c025420184020fbc1f18af489d71e7c3d08bc88977445c2f888c4895b1aa406341ab86c61e2c3b481aa886f0f341e78b80857f181485e4169879a05a2031c063280e0afa1dac79f15ee341c6a484391a95018e03194be869718cc48e42bf80c60ed4031878f00223102031c3cf086e018c15f8449280e2a941f48b5080c70f3c03182bf086e501c1a595e3029a16ac1ff444d990e0f145d5444b8c5a232446a94db222d0d2e1e38b5e86271b54189834a886f0afc4d843f5844e1e8c13c430186020fcc1f88ac486032b7c1fa8bec857f0f1c15f85ab00c6004463c42bf94120f1c27184eb00c60c041f283f3161610dc57283f307e20f9485e890b118224048ff89090f9a240c445876d04e2106c15f8e7b0bce25343398187126e072417d92da886f018c275830107e62c2c85e890b118212ec5844301a17a240c008875d08960c0485e890b118224048ff89090f9a240c445876d09d60044138806308361d7427f82c9057e0bf42b6844d013225340d2867309f6179c3748827095a03b42ef8329086e124c441883c8603018c18084eb09ff00444a444eb941213aa277c6d509dd13ae1e384ea89e3089cb8044ef8d5217b2275c3ff09c7004464144bba552410a253c33b0db2544a237ccc3194211bc64844a38022128c65087391921128e0a6876d03590c0626c80f509a50afe008857e835b1d743c98903060255042254063878e2814a0381ad0946129c031840b057d129e1e395e30f3e018c0a682bf094a1d741e784e5167a2a94431917e857f2d641e785a916ca1ce45ab41ad894628143c7804d03590aa60fa87d0835b0f1c502940712922814a0382a9029a06b465787710b46221a0d6ca05280e0534154879f0eba23dc1ff880b0b4605fc0bc8c8515a206b45f042a9940a0534a0384a505521f941e38c9919960af62d483fe85532814a0384a50946129c3f182bd057e1ce415444a7940a501c252814d078e0f4c1ff865900f23282251ca050976501c2518949094e138caf144e5879e168c5ad44e3878e05343c7897507fd0aa61e382a8894f053425284a68947281425d814d280e128c4a483c70f1e25d4266c3ff190512eea258ec31f3607d4254c40f093b127406d44a796b2578c3b68063094e0afc44089d2894f2d642d4832089472814a0384a3094e12944a487cf029a0f1c1e983ff0cb232846488ae9199d013619d804d12b20aba026c04d05f9129e1a486a9207912962d68a2e8947512c26c882d0806237424ec1550a1639fa222c4451da1071639d81c4891f051c1ff92ad0cb23a9a243c27504a112064a483fe80cf2ff4033447b80222c8a22cc03113d909f613e8458864f18e419342858a5a0a12234c7d90d71119e3c4865e854f04dc15344638b3a1f5a230c80f02bd009601285dc88b31334a65444f8eee1162172d4f105ca583a226c90312121184225441388263232225cacd2d46313a224c3f307ca2a9a00cc4510031111e1f983e515e9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4203ec06f297e00e4063814d00c601f418f833b034e02f4af1862d0dc6517447688ef118e2414320833d08a2165c1dc82ff063901f6a5f8039018e053403e81a7017a095c18e95e30346157c04f4257807252fc063807d034e1e3c03780630dbe0bac21e80bd029a1744af182570abe104c04f4257abc61b8c1dc809f2402178c5ce407d80de018c36f82f10072283a037d4bf0072031c0378257067601f212bc21d029a069c0c380ed017a131c2cb83b9063a1e2c29585d30c6e095caf1407d80de52fc03e86df05da108c01e407d8db201bc0a682c9297e00e4063841b1d9a01f2037c039297e031c181833b007252fc063830300de116c0a381a308de10c223cc5330c9d11be0638bef24ce1c1c41686df05da07e407d82b526220e5c1c886350a66048a0d1c039297e031c0d142ed812a0244176445b945601be01c94bf018e0c0c36c806e860708740a681a711fe02f4263859707721e2c18e826f8ece400c295805f0cc102f61e780bc80df52fc1378039018e106c164814d00de01f2137c095019225c203ec07d0abe0c0a037c039297e01bc13784308827165c19f426f847208c427b82b5085a02fe3c587910ece1eb41cb839104de261433b819315761952037c039297e10c40638bef24ce1c1c05f814d0f1e1454aba85bb033e01ba0f3c63309ce079a1e2c49908f256821bfc3c5089109be3c584592b4e14c401a425791ea0cb2057c26109ae258447a80af0c690806055837e8033087411882390032191a01cc0390ed2095c10086dd2c1e09bc01c92a5031e080412b86dd25690f0644b92ac86fb0d8c0148a891d29045e3c483630ed22a8c57e81172a560e8c334866f0cc65d7a1bdc6d90e8a1772177c0ed05dd09f606d83312df500e601c878f130e095c1bd820104fa3b0c7cd81f5081e036c28586ff1cfd06b6af1876d078e06b2199c7450995095e12b833306c60df411a92a500b61da410086dd08ea09ba08ec78b06c60df411a92a517fe2bf408e92c10749095e01c82010666104c1e0836306fa08d4952805b0dba09bc3c4818f026a290412b95bf0e8a19a4365444d826a1492220c78f1e4e092c85e890123fe240c463876d086e220488b8df31bfe35841658d2888270d8c1be8235254a0344a2596bf082a0e7c1d1866d04d10f06199836306fa4a9402d823514465bfc3b484b104dd01ce1e780728667080401c814d0f1e09f44c38ec31f36103c0ec83f72bc61db41e0841316b20c7444090bd11ce242c37088c11cfe13d4284833288270fdc0a6878f0a561ad42098e7f0206115c0fc44138dc2199c99f94e111cd0f06af1878f130e3e6c1fb83b9076b217448f4333866611321bdc78f0d6909f6a2583c084df1e3c01c86b4840300e43c786b883130f3c0c440f5863a42f448188a1118e2d643b688810f3e03d4956837113a1069e1e789d8831f0d8c3b4878915fa2a8ca9581170cc61d6a07acb59089a063c321873f0a7e0dcc4e840ed8056006c12140a595f220948a9820080730044052803912ce116c059c40309523e6a01cc0a5007200440a6878f0d5e1924130845b0676100c989882d07ee103c05986df0b9a18f411c82ab256a051c1da80db0a0e17dc23f8621253211042cb86e111ce19643d68e9d1cca3a6c751827d1d3d02ce416840f06764c4c20180110f1e1294026845f028e02cc076809701a6250428c8277140d03b611c826101b617dc23f929907f21102057c1572a55029601c845b067602bc05280ed09b2134c08c80f481db1b747cd840f28961424a9286e107ee1aa43c58011029a1e3c11882390ac629c42de88e708b218d494d85250a621964ad38ea50cca405a052c45b015e3e6c2078ec30dba0cec076806309a6029429e93fc81db02bc354803908b61e3c0d385bd08b23e6c2078ec328961b743c5814d0c6a14c4076845301b611e42c59515267e5492076c21d0f1e29c47cd83f71d861b740089267273203b20d3c0af034e115c03141a788b602bc01c852b0ece3e6c761944b0dba1e2c0a6821d0472069c0ab83930ced069e295876707ee0044ad385971d9a1ffc076d5250dc2239cb808447190502be22d833b083600e40088271059205343c786af04c209bc03486df034e18f411c80af02ae18d4298847d2a2a4cfc22040af84621abc130878b2a565b243a680ae80d31e3c2de8a710a2a0f1c209846f0eda42f41bd89031212240448595830f9a47fc460851d2382462c07687130bce18442f482fb00d226a497a435582861382137c45b0f1e1abc1aa8e8504dd11a61e389c486ab0984279426f8072116c295878f0d5e0cec11c826f02ae251c3b39017085909be11887670d5e09843c5952b2d9202be1b586af047218d4166847d267e11a203bc15704dd00e601c8355007201dc05786df00221e3c2dd845b067653a453182310472025427f803c80ef00e403b835593be116a03bc011029a116c19d8077093a1b74761835503b214d229ec74909f914d6354801108be1e3c2dd9575029a0cf448588c110ba47843068310893b55d41e3841318e21ce463940778072115c01c845b0f1e16ecaba8011029a1abc13085bf2d7e11c403b8451093a240c4638647043a13ce36c863c893b0f1c8bf40e9802243f201cc011029a1e3c22d803901d21e2413084c50a4e12740ddc6df0f1e16e418c81bb0e06) (q (ReplayFast.packedGroup 6 0x2ae033801100f300e44bb814d08d25a541ff4067815600dc03c80f500ce02ac2cb843b0ebe0f1c0bf81790b522b3c64a820518a101e603380ab0072053403c80e3079e042203cc0f50072052c1e3814d00f1052e07a80ab00ce00e43c793130876114c19a80db06ce141c50585f70b7103d6055806700721d9c2e580f50b2e10ec0a5823f00c60a140a7852b09820d2c19f414f878e13920a5c067015603d42cb843b0ebe02941e3817f02f2168c5688ca3040a314a07ac067015600e40a683cf01ea038c084ca5d0641038e0a693131f3a0fdc20795e301c657e448f40f5878e019c0558039029a0424052894907fe32bc07a8c5e8213114c12d836680cf02ac01b806680f3120432c8ca1060201e203ec1732085019e03383c70b5631e2033c03900ce0f1c5ed406780fa0f1c0a690bd1216230448091ff120602ac20d8039070a0ffc145806718aa26744cf974b20865c3c2ef81e90392247c183840680fb00e452c807c820b0984a95407d829a01f426640f58ee24f22071c10501b6142c1a940af892a0862056c75f09a902ae01c814d297e004412580ad079a0f3c50e80ab057a2e0a055d4bf01560d8c3b480af0f16038629584c1289202f609c8676815f00e41e694bf00220f3c0568a1d04961db43cf814d07ae2e12056d4bf049600440a696ff254a04941e683cf17062e1c2d482be815752fc125879f002200e40a680ab02d20f340568903217a0f3c2d58b88815b1d7c1e7874b168102aea5f824b00220534b7f92a5024a0f34b1a90bd120622841e78b83286e2e1a052c78b098251240a1836b02ae0e941308344813f231c179954d049901f61f884f080df0fe48e940518d5227e201cc051006e014401c80d1280e00441b1802915124d747428a008073014401b806f00a2501c11a821d254a016c1b1876900720534125847b00fa1dfc31586431196242485e83cd2c3d01f63c7836480df0144a0392a500b601bc36f807280df0144037803704961db43cf96ff002205a4a038235254a016c01b87912dfe08740a681ab078200dc3af85970296114492c83ef065501be02880370db20144a0392a500b600443b4806f012a00a4048809705da169403e809f0ba2527204fd3d9098501f603780510022092c3b6879f029a01f41e6818880fb0534b7f9695078101be0289407046a4a9402d806f2dfe04d45208eb100a2092c0a6878f06c61da4a0392a500b61994a618f27217a24048ff876d043a004421b844111020dec370877c80e708d41938a2280df0144008824b0eda1e7ca038235254a016c09283630ed20534037807306b20472039c78f1e4e0294956406f80a200440b4824b280e08d410e92a500b60d8c3b4814d14461e442588639092201cc1599701217a18b41f7890b1ad635d4460822c80d33a144a894050029014601c94bf018e014403481a700de4c4c21d943b1f3a165c1fb95e30662523c05e86d90f12139a037c069029a01bc04f86df00f9027e03494bf013e0d040378147007201440a6807d0b9a205c61f8ea8813f01a40378b59007252fc028814d086210b473481f5081e036c03e85cd03aa141c0a38495102e139c9f88ea9048e11441fe810880fb2d642d481ac80df102c02840698db252fc19d8431007201a473b84f7207901a6a5f833b0072284c02894bf06764c4c0a68039256a051c41683f70862031c10e806900de3aa440b861b21120f1c1e9406f81f24c741234069828e053432c8ea9102e186c3b9908880a352fc0a68051067601a403786df01ea578a037d4bf00a20cec17794bf00a200e4037878909ce0cc2034c43f297e014419d807d00d20c740a6814f2bc501f636f82e300c501a6a5f805106760bbc01c94bf018e014419d834100de578c034807d00c617443c4863309ce17d412b407d8a561d9c3c4818711fe0b6c23b824302a2079a034c039297e031c028833b034e0c7c0378789029a0ee485e89090f9a18cca2e86e10bba47ec33f4051829a01f40288e692bc601a407a811914c653540c3820b253600d4161805f01c101a636c807d0ece0144a5f8e6900de01a4295809f05d60bc48cb80ab08ee0b0c1fc82e6813f14ac3b3878929aa11dc26e824300be5ce2034c0510072027a028d4bf00fa01bc01c80c708360b240a6827104c202b402886df00d10146056903d1cee014416482ed015e09841388649083605343c783851e4e16dc76e91c523220bdc12a9331107e0ca451880e3229a4ff480d40ada07a39dc05680c926d502b62e9903d1cee0144130814d0f1e580c05784f70b761fb4b90804280fb52fc0a6807d083a02b4af1831d029f0ffc1bf82e0815b00e4037903d1cee0144057803900de52fc063826100fa1e240a6878f0a4e3c9c0dd848880fb1b6401c94bf00de01f473495e3029e068c03182f1015a18cc12bc52b0ece58fc1aa891c834714ac3b38789029a061c47f826f0b2e11dc12184e702a2126c21696770bb9053e01c94bf00de01f404fc14d07721e3c42e85fb0b7647ca03ec48f1ced01be01c94bf018e0534037831f0676069c05e876f00fa0c743c989090f9a517437195e280fb52fc037833b017a18b401c80c7034e0c7c03e814d0f1e174caf186e328ba23b447788c7120a190419e8451029d01be36c806f007252fc063809f0f1e0bac21e8830813f01bc01c82b70db2) (ReplayFast.packedGroup 6 0x5cc2b84041818617ec44c8f270b6e043c76d8199083609c40f7807906921b54847952f02aa4ff48e181b5081e47d480c82fb011e0b0c02082c914a901e606181d90bf6226479385b7021e3b6c0e7875f04660af403c40c3913216dc7938011028e5e042fd808f821e421a00cc0192ec6023a05fd05702ea3d62047c0bf00321e14074879905ae4a8ca51868b2a42535c04783f7081e04dc69a843103b2499c0fc87e101f604f417e821d0186031439b875f262e04ca062cd3504f1030e69a80c501864c74099413d881e1c1c69a85150b2e1a2c0089271000a1eac09e96bf020e0f5424d929f0c56060c24f875f254209e46148227190d04f60ae813d0ab505763aa852d253d04f669a875f08a251e44b186d2826f10a415685fb07165afc0c1810d821a05ec0b98f12821b411c0ba8f48811f528c0478799031102fe00c878501d21e6416b92a30b2e528ca9080110ebe174c43984530422145405183f724e202fc21881d91a6a0a4408681370a3e1d5408d8547054a060c09e86e10da6122c14781e501cd04f63af87cb2542248c3dc8dca826f1e6405185d30f0a535c3b39739027a04dc0ae83910ced0436b9993ff021a53aa05fc5d30ece080415197211c320e92051d4a3011e062200cc25b003101e63e592a112463944726936f1c91018e6608c37044e1d02028c0070d5e16ec2b391f2800b1c1c10c849b006618e4002401980321d9c0748011007201e43c5852b041a0afc207805105660d2436a80631d86205c0ec89070ffe499c3f080fb01461cb4ba482fd017e1b8436286c72eaa405c92a95a70b2e15340b08de31bd237b46f0877503f9018e07483490daa0fdc01c81cf0022018a161c6d501b60554904821880c71d7c3e58ddf00c6248ca8f8bf6856701440e781590ebe245c46480070d5e129c10e91171bad05660e782b280a31d9c03c852b0f160984028863302b2096480b851504be10c40fc80fb055e495407342bf81d200641534079839e0af4087807907ee1d7c3e58923057e394459d8e290b42557215fd60b252501e615e81cf00220afc1a486d51f3610ac0fc810300f21cc215fc24d057b014414542b38022001c03142a7885a10bc93389b68033140c074803900321d9c2e9908f054e1d9c2e9908f0072073c0088007102e018a055c36901550a9e3b3878904c218cc2579755257a1d641b483930a2a0a2c15382cd0bfa13a499f84ed2a010a9e2e9813d0fd65ce2145c5fb021e145412f85670b7647aa100c33b068e10a480e87ac8033174c14581cf0ebe1d9c84789171192004400386af00c60cec21581ef040248f415b821d0032049403342918ba6065c0ad96bf0a5e5654b9c428b8f120984b7b962d02b610b412cc633068e26dc1fc95da831358ccac3410580220624a2484c1020a050a10dcea50f59085e00386af2111029e36b931325020cd44db8507092a029c505415d88a648f43cc878505ae1e440088211048a21cc95182af042e59e44db973902ba04dc332803509320a9a10bc27f2e660be2106c36904b2083410b821a850b32dc71b8d33186618b4449426f8bf6043c8f9424d8d5e001c2dd85670a2a097c8f641a388a60d9a0c4c5ad08760d120bbc8ed1246062208dc7850eca1d543ac870481d303a4a90811b28c200440bb8799049a219469a828b04de18b434681a31a9a31842d381a70a4621a20d1c6e30eea0efca138c7903d607f44344177849e03a208dc0e90f0a54843b28011050a068c3cb824f0d1609bc432828b023631d4371875f02ee31da08dc79f02360efc14880551ab10a46371875f02ee21a2145cc83077e355a142c0e90f0a00440d192910b6609320d1c0e9049e5484008875f034609ba126c88d1a8d068e12683bf1aa635346ab81a31a91093663a8c7f18f20934641425784ae31c2137cc7d077e354212bc3bf1a89046e3af811a82ef1ddc0bb424d8ebe068a088c285121e117409e855c820b0dac08881048497231446391ff11da0622121ccd10d1a3332118c37107ca0fcc223931d15dd07d62898c5d07e62bca0f4c1e917d60f9c62e41e987e20f9460241319c0a381c64f8c2f1a5618b434683f4802f1d7c3d2884d190234846128b13044e04c400b41e7985a34d4ab040518f12098402841d59a6a308c0e4c22704f106ee2f188df0f6d06263718188835b1ddc2f1879f2b3e54220d3c27906ea110a0d1c79f2285062620f9052830f552c64f417f8ebe1fc448b88cb1146061c3f7817e830f33448138e0682ff38148138ccc82d319cc38a86e31b31053e3af8d352f063084ab08c7c829734d4071862d05761d7c3e58279124604268298c8307b2089c61540f58c8e2334452829124b1038e6c984551b4502ae11882c4814b1d7c92c978306ea333203cc68b00c5019e3af87f11196445c0568ccc80c7375c3af87f11196256c88b40398f1e00e4033802b012a006c014809101920344052824101c602aca038987287e052403c943b00c62504a1e800320920d4c74340ab8072019c052801b00560904a0380aa81c70f3c4ab40ab8156019c00d80a500521e3c3af89872876050ca2480e2815700e4033801b00560294120940700f301e403340a5814a00e4033801112ee053423483ff078e16a44d740a58156019c008878f091a50ec3af80a501c714dc23483c7126a26844da84391365))) (q (ReplayFast.packedGroup 6 0x106c008827129ae528c951821100ea1a2c2cb8abb002e00ec0cc887308a63b340db827d05fa132410e803f119a231c44888c111da31e463f8c710002320a01fd11707be191a01dc01105c1005e41683f700ea0844a6b86d906760b2420d801104e20f941b983f3002e21cc76681b7040e0bf4155829f00760aec0718d1715d6346201dc0031e12419482c803b05ee295200bc2310afd0056002801110e100160748005002e02cc00b80e9000a0d2400a840f08060b0a00ac4ef0daa054c1a482a908560554161872d04ba143430f8617073e0054b1c80eb02b5005e0748005002e07cc2298075014e0d9a00bc03f000a004401c80170082102cbc04041807203a401f8017105a01d40ec83f700221d7c0208add18ba081465b4041839e010410e8d210ebe210a020c6d906761d7c17e82eb01320ae402093b915e501063af90c0802f00fc01c80e9000a106c00882710ebe0e1400b81252f0251243b381cf02b2245c3c482610c66232416b87050eb21ff4228970312ba1a2c03389d706ea011c3178631138226f41e88add10a2049c3df4017807e00e403781cf007200443af89171092005c020406f807e00e4074800500221d7c0828079039e245c424806f19a62b7462e8cad087232da037c2610ece041431987890e0a0d6c3af8379044e01bc6194079807e00e40ac406f839e2b0c61e8c05087230c2033c78904c218ccbaa87590ece12bc08282d70022191c22887fd020e11cc38682af068e59e424283f90d1100fe00280e9007e018e0f9807510e6068a01fc00501d24a8c3b2803f00ea186c40b403f800a03a495185b329461a2ca6b841b002200e43af803f0cb203e4123879f2d721b8c3ba891711a650b44648062807f4a8c2d9859729461a2ca30806700aa0714409803f0511019e95185b3062a0044a51868b29ae0154061882f182d01563b2805480c7445c04282a08083327c69589b9185d006648687ac800b0064074803900820014a9083490daa16f403184531f0e54bc0aa840f0e5a142406d84b70e4a524427e4063aa4200440a3978100c629c42de807880c7548453880112f02051c2de8ea50f16018c7cd8ec30152499c2fe85310c72405c2c74063aa420044bc09521039e1b5427783490022018c34588b7200a14440aa406380ce018c0c3400581d2001400c8039011e229c0748005003201040478039039e00443af803d11ee2304037808b00fa37f47008e0902e605e4821407d80fa04bc121407daeda18b40e7875f11ee2304052853b0a72069c6608cd300fa32da037c5d50dae18cc1bb85bd018a0f2c95e928307f201bc46e84950bb90316130878b2dee0e840cb88f504b24bbc10a82ae811703a400c8005011e00e4008803d039e04c4031808b04861d7c48b884911ee22940bf863f290d023e3b294d729464a8c439868b1a6a023c36c807527fa0bf410e80c3a4b209e431680e2811f34d42cb868b00221d7c04783f70162012c48b89231192053c15d80e320a6445c1ba8c82816334d402589230162275c13c82bb0212038a058c73f0c5a110c64d80e303cd023e3458011085a0c7c02588ed029e0c4415d816901c502161ba8854800b00640088147008203a401c80052f02021453885bd04be1454841408b8b621a341014085839e0044bc0878b028e1b5c042808b04c218cc53885bd1d4a4114b1f808f002e0cec055863d085608e40e5835907260b32045c0112f02051c03240638ebe245c424806311ee2294a1c8284810b1b5c0e780112f02051c2af827124ce021432482610c6629c42de94751d4a420c82e963f01160b2431e88f309ee18d48318f11086611f416f803b045641da045c6331d4a58fc0ca90390116098482e926728ea420c3248bef03b21b5c00882710ebe0ddc48b884900c64a842ec81d1099e030cb7b80b124820e2415a40c3870a10a40fc906901ba4262058c78b242a58e43ea81a9082d02169338bef0dae0044bc081470e0e4c4404280a983f202a411c863511ea14cc0ab8122810b073c3af81310432021447b89170916045412188b51092018c975887b186502160e7875f122e212447b88b5050a04c403182190a46122c5328dde80cb29c42de8216800b00640088147008203a4a6b94a325461a2c0028d3500ea019422f8431016e10bc1fb814b03260e0c58580c30a2a40fc837860720e6059c2bb902280cb1b5c217840f07ee34d4951859729461a2ca6b80110ebe10c418f8347136e125410c86e10736019432c93ed048d019636b82190dc234d43af8065097e02c400f811f0c56012c47b88ed114a1c540ea82c680cb0ddc69a845108ca007c08f80218c56275a002c0e929461a2ca6b80190022051c20d827117de499c38394750042175c22f8211000a064415383f7085217f469a81f9032603ec0a580c320de4194819907520e63c240e8806509a1008607494d717de499c38394a30d161d9402080190dae4c4424180c508521eb42fe81f90fc24a6407d80210c6a0bf2010cd350dae2fbc93387070022051c10c84b301aa18ac31d8021010a018206ac6d701aa103499982ae8267421483c8f1320e610d401d822a818b0a9c07440c381f21f9c123408f9c02078c59040798d0a1022020c01901d222642db8f2700721d7c2fd810f0082452c0e7850f11ee22b403c8df71c12059c3bb856a80f3) (q (ReplayFast.packedGroup 6 0x66951876527fa2aec2f0806100310096218842d03de103c161400580261b54a518765004a1e6400283390e3a086446c84951055006647a9530800b0014218400fa2c20a4c7a94005a75200049ee823f000a005c00986d50eca4a8c933800f05ea040c00c400f800200943cc80130ca234d493392a329464f745f781d90abe4a3c36a81530b2e1a2c3b2872d0dc200cc21683f70f5a17f400787e10bae011c22884050d8e009a023c147047e02fc2a995a901e500ce4a4875f0e164d4c42c4005a546528c00093dd004a1e640a3855f00264a3c36a8153047e1a2c3c287650492503c002802d003e00bc01980090ade54ec2328c0d12561b8438d83f7004e019c02382470cb2445c3ba910f0541019e0a3803b00630a1c1468f04804f051c11f8651004e011c25d8246804f051c11f870b007621642ef8132804b004c94786d52946054c000823f25461e143b283850b6a009401383390e3a1c9c86d87a7023606a4366908f1eaa0ebc2a6854f0bf602dc20080310a02037c97280750092181c0d04049908e3d62018c5fb047e00c40cd80bf15622adc2ef8aae806317ec38592e50f76285c1c181e3086a0e3c0c1914e804f004c36a8431004b4a8c2da8949251e000411f85970f0a1d943af81d917de4f74933802508521eb43f08f550ffe2aec2a2854d1a6a1cb4ba0802d0047005c370803100461b0c013898f16922d14ab48b4e804709dc0ba8022805b4adc00240258f0a00941348188804b00bc1b48e94802721c400940178092019a009c001047e4a8ca5187850eca00b44398515001618cc03e87990026005c86d8025085e010403c808500de01d2042c45f04a2059203cc45f047e1c2c4008251057614041129582804b17840f7839f27ee4dda00bc633086210b40f7840f07f2576c06d401380fa002c319802d10e6528c00086690cde00940098399274a0d3c0f78391085d004ea51800b0cde19a4012848b0f0a17243d584ab00fa1e643b292a30c66005c01688730a2a000411f85970d1610c421693dd00825d7c28f8079002611ac07380f504a20aec1e18ac880f307643d5823f0e16004c235807901ce55ac2ef84a0802753ac4c7801280fb1d94951800b0c6600b43c285b51d9a01f408d975503125d04207808503de10c407b8e192e99021631983f901b61a84344407d805a4a8c00585b51d9a1d94319801710e6528c00086690cde009403e839909be4e940f792bd2e9901f624594a30cde19a413287850eca009c95185b50a2a000411f8597086210b40ec81ef27ba5d7c077851f0a8e060c05f80798e16039c0f6956a80eb44741408f3a80df059c0bd8f1880cf2dac4028f4c80930a1c13a828d1eb900c60188baa807f1d7c385849f0062088c1128bdc80632ebc2b48ba8805b1d94951800b0c661e14018806700de002c3b292a30c6600c403380012752528c1cc87852cf200b401f8667009210ba016c02d085d019e3c2863300020e642ff8765004e4ea4a5190db01c900c6005863325461e143b2803100ce01be1b4826303bd019e01887652546002c319800129461e142169271005a00fc38186670093010423885fd2025011e001904920a2415482786f10141011622f92e50706121c50b40418ae6405a01fc6330d124754369402da9461e143b2802c80772ae40ba883680634a8c00587650c66000411f85970f0a009c2fd843103b24f740c180311a6a1d7c950870a80633d640b590a8805b18cc334866f23a61b4cbaf8b1b2cc9005e017801d006258fc41185b48017528c00086b2800b09a4b2f836c800300e40088001003600a400289c3091a27bc005943b12aa050c095803b0122006c04a802b01262c1c4cb82450336412481786f107b610a4826400b8072000400289ef14f60044246803b002212344e1860f0192006c0158b07132e09140058a9b0692254431583a7247a05d4731400b87ca1e8c496860f010e1d7c16e9561001602b413c8049117a05e409481730c5e18c44a6886e800b0004a908785000a4a442d98016800b0004002801112ee00b401dc33b1d1100b68818608800b0004064801b000a48f4008802d00521e1494885b308ca052406880d328c251644c9861f131a0cba00bc01b005a119406480d101a65184a2c8016800b000404b952101a6034404a80051d0a1b6438386ce800b0014a908001003600ac0088ae3048a00ec13086ab056100ee00080050022440c00280110002548406980c90a36006c014814301a2025c04880950e0e311436787ab0dae12d41c6894104ee095a002d5210002034c06880c9005a006c951800528c216cca2c8465002f032400d923d01a200a404a883910ce0cba002c00101220254002833b01390016000801b0022548406980c90a364a8c2cb923d29ae034404b8029012a1c1c36787ab0dae12d400295fb2ace056c1974005812a025c06980d10e0e1b3c36b84b50f56183c0648029003600ac0a181f9008a10bc4a083f7016100060088039000a0004a9090fd2a4200447c3952f03d207d40f7840f03e6036c1a4816d095a54840aa84fd08ae39fc24986390cca013c53884652b121a1422c81f68003004400294f3007200140008011002e07a419d931303e9005e00892a300c6252403a80158c360842000c011000200e46408001000a0f9401c8d208003005436c82c9000a) (ReplayFast.packedGroup 6 0x32406894591cd6165c025800101da006c03d80970122024c28d807f0ba606fc0e081d904fe151c0d9806112ee10440c1803f006501fe06980c901a25164014801b028607e44c9404b800a00044b240058f0a00143cb92910b6651843b2800100961a9c037807f010a021c053807c810f51840008785252216cc3cb86a700de165c0598087078631da043c3c317b631f46418c7513b61dd42f588c5119a22a445289dd0ad502160008785000a518494885b30f2e012c353806f00fe0f0c639406f86c601bc9528067046a501a03fc0050002012c03f80870f0a4a443b28085014f1b745ae8ec2810b165c309896b17362d545b9835d0b8501fe3c292910b6600045cb404b8f0a00143cb80010d66021402580c3000a5184042804b00fe1e149488597014e5cb400083bd0f42182406240a7800a0214025807f0eca029c05240b38a4614841e18ca2814b34d43c292910b2e518406283c305c101fe0028785252216cca3087650ebe029405380be80971e1494880010b66518402583630165012e3c287970d164a442d985970002035405d80990bde0ef411187a1014a56ac04c832304461d7c27c804b04f20b5447682570c560ae403f8714814b0f0c05240d58f0a4a442d9859728c234d44a4875f017e03163af88f7114a2a7c0eb40bf9a6a031405f83c3194103161e18c94817f0f0c5678c510872324a042c0050f0a1e5c00086b3010a02fc061d2a52e5a1e1494885b3022e1e5a05fc78525220d8c2d99461016701d451f4085800a00040598085010e1d94053c2e5262502160008087000a1e1494885b30b2e51840008d350ebe02140538bc9156e2da45be869f1012061444f81d9265a21e421740a7827e1d7c053844907d22d6c552843916a102ce00080b3010e02ee7ce931329e2103c8b540b380021e1494885b30b2e518452e875f09d6021409f80a7aee2110a042c4eb17662ab45d88b7508722eea007d0c50842442a005d40706c607ec57e8337074900160008005010a003c9529407046a08f41b187850eca226410980a7000a003c042889900161d94a038235047a0d8c1ac40b18f0a28e2056c3c91aa5029ea5186a70143047409a867680f301e40b981671286445203cc5210c1a448445f81631155017e34d87750dc6112c4778715050e0f8a007c079000a02143c280a125221e5c353868b0b2e00047cd8ec327ba029c02f845f06860f0c6398c7d18e218b422a86c902ea3dd4143827b001e1c5c7af405f881e142473f86fb02aa1f848de82c109a61b1c02f8404814f2e7476181d91f360fdc3cb86a72522165c5d38ba10eea44142ef8b9a814b0f2463140a1810a000405080a7000202841e18c8318fe4a8c2cb94a30d16029463982e1015a11544398c70815b405445e887318e215f463b40a58f3e1d7c47b8c73114a029422a8c7110e61eba052d4150e7e275a050cb9d16aa2e9c050879f0ebe23dc4528b972b1a2e6a042c085000a1d941b18053020214b43c280bd2549023e3ba877717850216002800100c2021404783c3079231ba047cdfb1725021600280610002021403e8785221200043cc875f011e2d541f58b7e811f1e7c47b8911011e23048ff8b5303762d6a030c0012546165c03080a50786320a052c0012546165c03080a5014f0f0c63c40a580024a8c2cb8061014a0f0c17085d3042102963cc875f013a0f0c63a4061974e2e743cc8b550db20182050c3e516e501860308ecd089102762f187770f3e5424899931680c31e7c3af891100c247fc0ec842f07ee1edc5cc408b8496445a037c36300ea01bc1c0818d2b7e4b0474a407586c6501c952813b026a4f44adf400580ea001404e80a1014e022c00080a50f0a4a442da8363147e0d8c3c28765280e4a94444813b00e24f4410781de814b001403a808b013a02843c292910b2e1d7cb7f8799079234d46ab8d491136557c57b40a1a9461a9c345800116fe2b0469a80f11741027604580050142027405383c900020d446a983630f0a1d94000869b1a6a351c6ab8c090b4e062c1ee8d5115ee18cca0392a50eb64d1409d93d10e0a0e942b98304813b00140008b9d16fe07ac69a8ba3174e2d0c1f696b910d60274b5240a18002001403a808b01420294053c3c91a99029600080a12dfe07ec1a883c92dfe0d8c3af8d351136354c57b8d5718121a6c19181e303160b6416a913104f235446a282b908ce18ac8e940a18ebe5bfc50e8b7f13ce34d45d18ba716862aac3a5832510d6109c04ec3fb16e502661e483c317b1022e002807981160f2403c808a811f0efc5bf408b8002021e4ea8b7e810b02141e483c318cd02165af83bf171101f61e480798786318203ac21d280e001400089bb079225aa037c26700cf019cb2f92b12b7d019eb5f83a280c3060ca234005806e0012024cecd0b69011e38586f704460a1c146822517c6177c7bf404182ea058c78c403b8f0a1d9405d839e801315dc00480490a02181c03a4009801209a2019d16505263d62013c45f04a245841298ffc8043051c01d80030de20b4c82f4013a0960a4c77f4005800208fc95194a30d161d94009928f0daa00144398ecd211e117c01283390e3a1c9c86d87a711b208642748499003210bc0108501004e01d4024817b0c0e0c447a94027844608945ed40218b6a34d422f80010c26094440080210081)))) (q (q (ReplayFast.packedGroup 6 0x1da41b1875b02420c6c952400f805200eca03821d254a04ec09a800b0b9e000400780370f160d8c00287690072423c33b80910d2a1ac42988213007e0c2c1048351267a3daa01dc00f0f16002c0148363000200ec51f876901c100ee1b186d9023a501c02980730355003e000802900765bfc037874f0ea2501c10e92a5027604d400585cf00fa00143b48039211e024434a86b1007e003c11a80470db2010c7b592fd265226b2021d67b0971003e2e78769211e1ac409d93d106a2003a01dc00500021414043807d001600a41b1800100761b64a03823500ce1d3c4e78043256a2bf41cf964d06261052021c029280e08d400086d9139e08741b1800500720244358803f00862bf41cf83f70792361c98e8d80808708d436c89cf047a04e40408f6b05b659ec61a403b810e01f4005802906c600143b480010072501c51f821d0b96423c048803b007f2e445eb808b17a500ee3b485cb211e0d44358805b27a2003e23d8f6a801700a401d9407046a08f4007800b0dba0d8c3b48475005200eca038235047a4a9400782130f160d8c3b48001014200a401d9407046a08f4952800f04261e2c1b187690179003e01f8789005200eca038235254a049403e8363000a1da4000803902e20a7402585b71e4e003c021829900b204d411d89390d0a3e4a02cc1fb15fa020a021c005005200ec9529407046a00fc02585b700fa002c021833300e1010e1b181fb15fa063c021404badfe01ea01fc07d009600a49528125000a000401c808f007e5bfc007403f811e2f140ed8b91179a00fc3af805d0359012e014803b280e08d411e821d254a0494005807d000a000401c804b0b6e3c9c007805900f201fc0e7806103020f24364862d1b0101e63b485d5089a06e4137405980524a940929407043a00e400281cf00b201e2025c001005201f400280392dfe012a02ecb9107de2ad2025c1cf00b20174025407f8792357202ec75f010900ee02e868b001601f40148363000a000403f888900761e2c04992a500e2083c10483a10a0a1a0420a409380fa017403f8001000a00a41b18505147e00ec1af8028811f1a4404b403b807200040028029011e5bfc95280751e4e04943c4800f007e1a445348e4900763812047c001031a00e4002802906c6042c047869101261e24ae395be81271d7c01f8a691b0239242d081ac80bb002c002802900fa000401c80932dfe501c9528125027652cc8b181cf043a0174030409380fa024c03f802906c6000404a8a3e812f0f246c04095843a001401c810b00520d8c0e782790c562612030c2790e7e18b40304093800a00a4000803901265bfca0392a500ea08740928789039e017403c400f979a2e445eb8bb9001e2f12049c005000200e43af810b011e073c042408f8216279c3af8bcd17ae076c2b48bc4810b0f246bb8d871ade07c42d095088097279c5e68b9117ae023c0ed8bc50dca2dea005c07d00520d8c0028769000200e4025800b2dfe501c952805b010a0d8c3b492a5026a501c02d878b061614c433b4085843a4f44120820f0f7a1e2c1d283a106a205bc04292b92c2d02466c283c917a902163c586b12c8647142d88203065a377a005c00500021ef4025878b005201f40008085254a0244005940700b60d8c09c899a8123501c11a92a500b6084c3c583630ed202f408e4085809601f40148363000a000401c808500fe06342ac408586a205bc35880908097001400087bd009501ee1b1876909621f22025c07d00520d8c0028001007201ecb7f92a50b6e3c9c042830b009605c4137866906f502160b7835100ea47143c486b080f701ec0148085254a01f41b18001012605c2005c1170015024e3c492a506c61da404984b10202002a049d407046a4a9408b866906f61f2203dc08500fa07ec03d409183f603f4898407b800200143588029280e08f404884612c9a01ec06b4091800200a4a03823506c64a9403380050d620244b5f839e81230a74186408580fe02143c48001031a00a41b195bf27a2016c043d2a500510216000807f043a01f41a88039000a05bc085875f0d623b54488827923fe18b46c08e491cbe38841658d2080ff501c014407d806e00a203cc75f04f2245c39f862d114638141ce853e80c3080c2218e0480975bfc79385b70d6209ba023c6d91552273a020c6950d62459a01fcbd70d22397a01dc5210eee178c03c4033844e0fc416e4029800a00e401483c3190100a6002800100722e92002c00501a200a43c2800100660d8c01b803b28c2056c05a403b807600a400d802b280e09049528145294600dc06480970122025404981ff2d0608dcba6803f2e9100ee3cc80370f0a0df2019c04b00fa00cc3c29291000a50ec02585b3014a00ea019c0050036012c00080ed019201ec0688097012a00aca518033251e09a400b8723007f1c743674033800a528c00086b31d0a0014019801b007e032406994a300021acc95180290292012c076807b0eca104400b86630cde17f402383950026590c020403fa54600cc2da403b878626ba019c7990002001401983bd0096032406980d10f0a51642fc803f0f2e1a9c20a803a807f03b406880c9012e024404a81dd0bde0d5c04c943f22020c8c7ff85c122c900ce00080050192034c06887850eca528c3cc945900661a9c1d7895080671e6400280d32546) (q (ReplayFast.packedGroup 6 0xc00095b48007001c02480030676001495185af0862117c007845304fa4a8c0558211036e06c455d82fd001208e401a86650789003e00092a30b5e20b41fb84db29ae111401c4007800600140248873067610c495185af29ae051c0fc83e1262202a2002c00b0096001400080070b0e000cb968007000200142c3891b004a033402e87852522165c49e802a800f00140018403001e001c3c48261092d001e416833b08064c4c00a804d086213dc35780072c060e5c00b8548801f00040018005002a003c201882d081e0cec06d93130b9a1b7c2838019098a051c49e83190b72086a00cc5cd06761abc00b8283033e28ac18c4017881616e200ac33b08620054951400f838e395a002c001001e159c0238005002e149c1fb8019029a0ed200cce451c3a097c22740178f9e0932002c001001e000c2c3833b0b7600142ea8a630232082c088803c801f000c000800f002e00640e6801b09f6000400c80250b42073401185e30062093c603401780020cec95194d7014610c42cb83f703b237146d78dd30bc6005a007c003000a175436f91a8800b00140008019004a1f742d08001004a008c3bb80190bc60734a7191050c1a22ec8ff9597180e093c20c4005801e000c00087cf000a535c14540058676000412692a3105a10c42cb83f703b2111426d8005002e00a47234017853644146e2400f801e000c19d82c911323c9c0a385b7083609c40008385127a0194834864904c2417417b8255266220fc1948a3101ba3e5a007c0010f9e000c00794d70945003e2fd800f2546043c028400f8ba25bf42dd40038006002e00087ce80130dac23c40038016000c000800928c200fa004c00f001600b4000803f00060004066928f1406136c05d804300122f042318ab2801f002c016800b0076000402a803f0daa000c0079313069a0d9a007c003019a00040a380592946005c38e90db0f4e02dc0c9800e802f000c0668001127a051c02c80410f0a1d9411f842b081e0b0c0e98017032a056c1d7899301024bf400f86f1139e49c40229048802f08fc017801d1c2249c404080b9002e00840134059969a4a8a02ac0011ba201540014043976e0f0c64c404196960f0c5f3403b80021acca5186b3047e332461c8bd10f7a394c72d8e5704420c8c3718041084a45b2005c03b00060004005946119925184021400b800200ec02d800b00863322005c00100161e14a908797049e009402e868b1ba600040e689fb0f3e1f2c02c8c6902ee3312015c52108860004015405dab86357a02dc0010076000c06685848077000c01d8053a8c20122025d521009100ee001800100761f9403181e88077000463d804b0002014c70e803b1c0601663cf952680a7000c00092a30b2e136c031893d1b42204c6d7404b800600040668dd0807f00fc5e8400380021f3c001804980023742023c03b1995010e00094f6807f0f0c664403b878e396a018c60b21fe4dba016c0010b1900ae3d08d711965009665383bf1ad1008eadd8cca8037356c644401999760efc6b940138ec631ea001c0012b6a000400194d710fd00261e18c7a8007000c0159521047d000e001802b2a424a8ca5180010036280c26d8009085e10c41fb8723009216bc00587cb124600ea004c02b000600249718024801300ac0018009085a2364ae7845f29461c7439183392a424f743b2908f0f4e086424c801880131d9425e40038056548495194a30eca0004018801b081e008c0a385b5127a00b400184310e4e436c05b8993072e10040228009173d000e00093a927ba499c3f080130136000a016c02b0002008c49e81472a4200c4207801b29461b6c016843111c61c74057402daa4200049d493dd00262acc5bc8bb70cf62f1a011c02b2a42000495194a30eca05f40118431016e064c86d871d0e46423c3d3854f001f003c5cf4023800200aca90817d254616bc018840f0f0a1d949d493dd24ce1f8493382f503b2136c3f28597211e1b542a28abb0a9a1cb4ba0802d002e008c3b18b60805700ac0584031811a10ba015d2a30002280c26d802b0b5e010c01f92a30b5e165c000842f2752076400584db140621cc0188dc480874a8c01585af0002136c501842d007f0fdc01cc00b122247fc01c803b9ba636ec3518dcc8073391c72190531c8100c647b88c12542244c0f285df1cb225346f2402ba94600ac15182ad03124b8c01888990ba6528c151818925c60ab42fd80e5032e5afc0de403180024a8c2cb85fb000a0304b5f810c80574a8c2cb842d086207641fb800109b6280c0c18dc500534a843998763220a332a009c0310025006e65d83c31795003e1b083c315ad002e3b08763193100165358729166604ac5998d3b1c8e38d470f81e3061d00060008029001600ac00d940704823a14000800b0056001401c8a950052006ca038241154225cc02f8a9b289639d45448068801700a41b187690002003c01d800b280e4a9409d803f046a078201fd2a5027604d4a03878906c61da4444824127a254ac1d080370f1211cc2c092b92641002e01d800f001600a4021803f280e08f4952836315fa00dc5ff862700ee2a8a021c03b001e002c0148363000228fc01fc363128900ee0078789001600a41b18769000218cc382826504c600ec952807500e20dec38188f0807700a41b1800f0f121da4319870504c6) (ReplayFast.packedGroup 5 0x44000801e803b00042e340038002007400181f32876238c00340038006142c003400380561e5c3c080291f3a0004b57815f01b2000c011826d14ce3dac012c00111722dfa011cf9d06125abc23d8022800700ac06c80291f3a1d942e780030c4a3ccc00880012d5e057c1848023800e573c22f8022800700ac0148f9d0f3a0004b57815f0612173c30a802d0022000c012402d819e036406991e9119e0d5a015c00100d9001600290fc805300043e94003a692000a012cf9d00020672011c00110fa095c11796111a9e166c8614015a51e54647fa86ad062e1d44027923d26060542002c011000900360068acb025a31ca006ca9f02562c12003c007001a004e1e3800110ad00360038027006e00045028c80800f009c01b8001000e0034a6b95b6801b009c003800d00361acc01b868b18f6004c01b8c8318fa1b8c0008c43004623ac38a831f118a1fbc22888bb113e009400a802918f24c4c5658a45011231ca014c03718fa1b8c389822d2b0621cc5654025990631f437180011886008c4758715063e2314419821d0e2634d4a308c792b0600941688bdb0dbe1eca003c0270002006c003801528c2416c3cc8597001e535c1d68d3519e233bc67b8ced19ce04bc0198aeb17e6339419d86df1006032a007c0010786262a003c00d004e006c3458037000234d41e183ad139227345b694d719e233bc67b800720a60fdc416800f0195001e371862d0ef61d8c4918925124e231c46a87cd1066292432e871506de087c114846d000e23e4294881c801b000400d879d21221e5c2cb87510f0600540068029124624a445088c1075a00ac18494dd19cd00ae00083ad19ee1d9497f8ced0bc608b40d28ae119ca3a0c2e98bf3162a027c6774029801a009c00d87970f0600548488037000234d41e183ad19ee33c45b690532b2e0fdc676882d1f3a0c24570894908c6339a006c027006e006c63d80370002310c1db8b551906424463e86e30d1a008c46288eb10661c5410e831f056e5bac9a4800d05d22f6a013c001003b00742e340238dc61de48ff88d10046414a012c779122e50b446a8023870e0a82010c00110f90076000801d0022007e1358b6c803b0ecc000801104d62dfa00dc01b006e007200dc01d0022006a00ecc7f00020eb4679401b815a2e8a00ac019002a31d200cc001075a33a200bc6ad018d00560008011173200dc6a483b119d1004e3af8012801f310c1138bf280170004621400999ea2e941d58c80800f0bdc1398ff6800b00040d74003838606fc089971e8003000c0008a208007000c0088001006e56b2001c003000221fa001c00b0096002c00280530016))) (q (ReplayFast.packedGroup 4 0x7c00780232a42230a00ac009181234d4008800f0d4a0092009c005002a4a3c00d4005804e0012006c00f00170edc00580370031002e1e1800a800700dc00683bb000a001c00980030039004e015800e801b004c00680290d5a001a009c00b078e004a015c271076e00a2012c62d0d22050200fc3f1003d008e346801a803f18b40e440038d5a000a00cc00104d500563848006801f00540078b54802b00dc0124009802a002463d4015800233bc0088037173e0ec46a74009800256e2002c005002a00dc00440158022004a001c7970e9e4244001800106920c5c45b84fd01fe005428b400d80060004676801f006e00343cb87830002008c00c8c46805300044c18b6c804700343ce802300521d7c2cb800100562fcc035809c8057031c00340298f3a165c3cb8783000233ec01b8c490ec602741f28cd6801b0034013c0011409008e0008cf68027004c640400980020b3c004400380022814001400d800233d2001c003000233d40018027075a0eec1db800d006e2d9a006c00307760eb40088c808007000c000802315c2008c18480272122000c01b81470002001c0068983018e2db45f98349062e0a549a4859119c9008e0018309004e00dc0a3909100020eb41db8007001a2d545658349018e0c5c14a8bdb26921644638401f803a) (q (ReplayFast.packedGroup 1 0x16003800500121d7c3ba800d0016003c0088017052e5484370822f29e65bd2006c00d002a004401040158006001469a8c090012005427c8c61004a) (ReplayFast.packedGroup 0 0x4009800519e2000c02b4005800a000c6ab8001001633dc00783a909c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40467 : (runProg 6 (evenMask 217) (s40467,get4 s40467 0) p40467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h93 h94 h100 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,Z6957,(R u1 Z3 1)⟩,⟨Z811,(R Z4468 u127 127),Z811,Z811⟩,⟨Z1565,(R Z5230 u93 93),Z1565,Z1565⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5772,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3661,Z7162,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z978 28),(R Z4674 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1813 u100 100),(R (R Z5361 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2661,Z6010,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z368 71),Z3858,Z7308,(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z4990 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),Z5491,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2858,Z6735,Z2858,Z2858⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z4205 u36 36) u100 100),Z7615,(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1339 u94 94),Z5116,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,Z5645,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z6837,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3503,Z7040,(R u65 Z23 65)⟩,⟨Z875,(R (R (R Z4492 u36 36) u100 100) u114 114),Z875,Z875⟩,⟨(R u28 Z1612 28),(R (R Z5253 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2501 u128 128),Z5809,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z270,Z3708,Z7202,Z270⟩,⟨Z1002,(R Z4732 u127 127),Z1002,Z1002⟩,⟨Z1928,(R Z5381 u127 127),Z1928,Z1928⟩,⟨(R Z2689 u36 36),Z6146,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,Z7405,(R u65 Z431 65)⟩,⟨Z1193,Z5019,Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2916,Z6755,Z2916,Z2916⟩⟩,⟨⟨Z663,(R Z4260 u93 93),Z7673,Z663⟩,⟨(R Z1389 u92 92),(R (R Z5133 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u12 Z2249 12),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6873,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3548,Z7075,(R u1 Z40 1)⟩,⟨(R Z913 u114 114),Z4543,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1694 65),Z5314,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u54 54),(R Z5838 u114 114),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z310 7),Z3762,Z7242,(R u7 Z310 7)⟩,⟨(R Z1049 u53 53),Z4934,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1973,Z5401,Z1973,Z1973⟩,⟨(R u117 Z2755 117),Z6414,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z486,Z4084,Z7468,Z486⟩,⟨Z1222,Z5060,Z1222,Z1222⟩,⟨(R Z2161 u46 46),(R Z5584 u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4307,Z7723,(R Z703 u94 94)⟩,⟨(R u28 Z1407 28),(R Z5159 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2310,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2310,Z2310⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3609,Z7112,Z87⟩,⟨Z952,(R Z4618 u127 127),Z952,Z952⟩,⟨(R Z1760 u100 100),(R (R Z5340 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2642,(R Z5872 u127 127),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),Z3821,Z7276,(R u7 Z336 7)⟩,⟨Z1114,(R (R Z4954 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z5440,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z6714,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4142 u36 36) u100 100),Z7514,(R u12 Z548 12)⟩,⟨(R u57 Z1251 57),(R Z5082 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2194,Z5612,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6811,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z4376 u36 36) u93 93) u100 100),Z7812,(R u12 Z770 12)⟩,⟨Z1470,Z5199,Z1470,Z1470⟩,⟨Z2405,(R Z5730 u109 109),Z2405,Z2405⟩,⟨Z3375,Z6915,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3454,Z6986,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4474 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1577,(R (R Z5235 u36 36) u100 100),Z1577,Z1577⟩,⟨Z2472,(R Z5788 u127 127),Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3671,Z7168,(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R Z4686 u114 114),Z982,Z982⟩,⟨Z1817,(R Z5367 u114 114),Z1817,Z1817⟩,⟨Z2665,Z6026,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z3862,Z7329,(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,(R Z5511 u93 93),Z2059,Z2059⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨Z620,Z4216,Z7621,Z620⟩,⟨(R u28 Z1347 28),Z5120,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2235,(R (R Z5653 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u121 Z3059 121),Z6851,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,Z7048,(R u65 Z28 65)⟩,⟨Z884,(R (R Z4502 u36 36) u100 100),Z884,Z884⟩,⟨Z1640,Z5261,Z1640,Z1640⟩,⟨(R Z2506 u128 128),(R Z5816 u127 127),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z289,Z3716,Z7212,Z289⟩,⟨Z1009,Z4908,Z1009,Z1009⟩,⟨(R (R Z1948 u46 46) u54 54),Z5385,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2699,Z6162,Z2699,Z2699⟩⟩,⟨⟨(R u12 Z443 12),Z3885,Z7435,(R u12 Z443 12)⟩,⟨Z1203,(R Z5031 u109 109),Z1203,Z1203⟩,⟨(R u57 Z2099 57),(R Z5546 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2925 u128 128),Z6759,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4271,Z7677,(R Z676 u46 46)⟩,⟨(R u28 Z1395 28),Z5139,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u12 Z2258 12),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3205 126),Z6879,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7083,(R u1 Z44 1)⟩,⟨Z917,(R Z4559 u109 109),Z917,Z917⟩,⟨(R u65 Z1701 65),(R Z5321 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z5845,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3778,Z7261,(R u71 Z318 71)⟩,⟨Z1076,(R Z4938 u93 93),Z1076,Z1076⟩,⟨Z1977,(R Z5406 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2764 117),Z6470,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4100 u114 114),Z7478,(R Z490 u76 76)⟩,⟨Z1226,Z5066,Z1226,Z1226⟩,⟨Z2167,(R (R Z5589 u36 36) u100 100),Z2167,Z2167⟩,⟨(R u121 Z2951 121),Z6790,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4321 u36 36) u100 100),Z7772,(R u7 Z713 7)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5171 u109 109) u127 127),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2320 u46 46),(R (R Z5691 u36 36) u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,Z7124,(R u7 (R u1 Z100 1) 7)⟩,⟨Z966,(R (R Z4628 u109 109) u114 114),Z966,Z966⟩,⟨Z1765,(R Z5346 u114 114),Z1765,Z1765⟩,⟨Z2646,Z5966,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),Z3825,Z7285,(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z4970 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5445 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2834,Z6718,Z2834,Z2834⟩⟩,⟨⟨(R u12 Z553 12),Z4172,Z7533,(R u12 Z553 12)⟩,⟨(R u121 Z1276 121),(R Z5087 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5619 u114 114),Z2210,Z2210⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6815,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4404 u93 93),Z7831,(R u12 Z776 12)⟩,⟨(R u62 Z1510 62),Z5205,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2411,Z5745,Z2411,Z2411⟩,⟨Z3385,Z6923,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,Z7016,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4479 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5245,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5794 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3677,Z7185,(R u71 (R u65 Z221 65) 71)⟩,⟨Z986,Z4698,Z986,Z986⟩,⟨(R Z1895 u53 53),(R Z5372 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2670,Z6041,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z415 65),Z3873,Z7367,(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R (R Z4999 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,(R Z5518 u93 93),Z2072,Z2072⟩,⟨Z2897,Z6744,Z2897,Z2897⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4231 u114 114),Z7628,(R (R Z647 u79 79) u109 109)⟩,⟨Z1378,Z5125,Z1378,Z1378⟩,⟨Z2239,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2239,Z2239⟩,⟨(R u28 Z3091 28),Z6858,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z7055,(R u65 Z32 65)⟩,⟨Z891,(R (R Z4507 u36 36) u100 100),Z891,Z891⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5283,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2516 57),(R Z5821 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z294,Z3735,Z7221,Z294⟩,⟨(R Z1018 u92 92),Z4914,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1952,(R Z5390 u109 109),Z1952,Z1952⟩,⟨(R Z2714 u114 114),Z6207,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z459,Z4056,Z7442,Z459⟩,⟨Z1210,(R Z5045 u114 114),Z1210,Z1210⟩,⟨(R u121 Z2123 121),(R (R (R Z5560 u93 93) u109 109) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2930 u128 128),Z6763,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z682,Z4278,Z7701,Z682⟩,⟨(R u28 Z1399 28),Z5148,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2274,(R (R Z5675 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3231,Z6887,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,Z7088,(R u65 Z64 65)⟩,⟨Z940,Z4572,Z940,Z940⟩,⟨Z1712,(R Z5330 u93 93),Z1712,Z1712⟩,⟨Z2621,(R Z5852 u127 127),Z2621,Z2621⟩⟩,⟨⟨(R u71 Z325 71),Z3784,Z7265,(R u71 Z325 71)⟩,⟨Z1087,Z4943,Z1087,Z1087⟩,⟨(R u7 Z1987 7),Z5415,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6511,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 Z499 12),Z4112,Z7490,(R u12 Z499 12)⟩,⟨Z1230,(R Z5074 u93 93),Z1230,Z1230⟩,⟨Z2177,(R (R Z5593 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z6795,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4330,Z7782,(R u7 Z720 7)⟩,⟨(R u28 Z1416 28),(R Z5181 u114 114),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u126 Z2391 126),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,Z7148,(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,(R (R Z4646 u109 109) u127 127),Z970,Z970⟩,⟨(R Z1788 u36 36),(R (R Z5352 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,Z5982,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z3829,Z7290,(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R Z4976 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5449 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2848 u53 53),Z6723,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u12 Z557 12),Z4182,Z7582,(R u12 Z557 12)⟩,⟨(R u28 Z1299 28),(R Z5102 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2217,(R (R Z5626 u109 109) u114 114),Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z6823,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z799,(R (R Z4420 u93 93) u127 127),Z7847,Z799⟩,⟨(R u62 Z1518 62),Z5209,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2425,Z5754,Z2425,Z2425⟩,⟨Z3410,Z6932,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7031,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4487 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5249 u36 36) u100 100),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2491,Z5800,Z2491,Z2491⟩⟩,⟨⟨Z247,Z3691,Z7197,Z247⟩,⟨(R u28 Z990 28),Z4722,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u117 Z1909 117),(R Z5376 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2677,Z6103,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z424 65),Z3877,Z7385,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),(R (R (R Z5522 u36 36) u93 93) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2905,Z6750,Z2905,Z2905⟩⟩,⟨⟨Z652,(R Z4251 u127 127),Z7657,Z652⟩,⟨Z1385,(R (R Z5129 u36 36) u100 100),Z1385,Z1385⟩,⟨Z2243,(R (R (R Z5662 u36 36) u100 100) u127 127),Z2243,Z2243⟩,⟨(R (R Z3120 u92 92) u128 128),Z6869,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,Z7064,(R u1 Z36 1)⟩,⟨Z902,Z4520,Z902,Z902⟩,⟨(R u1 Z1668 1),(R Z5301 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5831 u109 109) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z298,Z3756,Z7227,Z298⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨Z1966,(R (R Z5396 u109 109) u127 127),Z1966,Z1966⟩,⟨(R (R Z2718 u100 100) u114 114),Z6334,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z476,(R (R Z4074 u36 36) u100 100),Z7458,Z476⟩,⟨Z1217,Z5054,Z1217,Z1217⟩,⟨Z2145,(R (R Z5575 u93 93) u114 114),Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z6774,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z696,Z4296,Z7718,Z696⟩,⟨(R u28 Z1403 28),Z5155,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R (R Z5680 u36 36) u100 100) u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3235 u64 64),Z6892,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7099,(R u65 Z68 65)⟩,⟨Z945,(R Z4590 u109 109),Z945,Z945⟩,⟨(R Z1735 u36 36),(R (R Z5334 u93 93) u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2633,(R (R Z5861 u114 114) u127 127),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z332 71),Z3795,Z7270,(R u71 Z332 71)⟩,⟨(R Z1102 u54 54),Z4947,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5431 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6682,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4126,Z7499,(R (R Z540 u76 76) u79 79)⟩,⟨Z1234,Z5078,Z1234,Z1234⟩,⟨Z2186,Z5599,Z2186,Z2186⟩,⟨(R u121 Z2963 121),Z6803,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z758,Z4362,Z7788,Z758⟩,⟨Z1459,Z5195,Z1459,Z1459⟩,⟨Z2401,(R (R (R Z5701 u36 36) u100 100) u127 127),Z2401,Z2401⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3645,Z7155,Z179⟩,⟨Z974,Z4664,Z974,Z974⟩,⟨Z1802,(R (R Z5356 u36 36) u100 100),Z1802,Z1802⟩,⟨Z2657,Z6002,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),Z3835,Z7298,(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z4981,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,(R Z5458 u114 114),Z2038,Z2038⟩,⟨(R u117 Z2852 117),Z6731,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4200 u93 93),Z7599,(R u28 (R u12 Z562 12) 28)⟩,⟨Z1313,(R (R Z5109 u93 93) u114 114),Z1313,Z1313⟩,⟨Z2223,(R Z5638 u114 114),Z2223,Z2223⟩,⟨(R u57 Z3031 57),Z6833,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4448 u114 114),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1554,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1554,Z1554⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5760 u127 127),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3428,Z6940,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,Z6965,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4470 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,(R Z5232 u93 93),Z1566,Z1566⟩,⟨Z2454,(R Z5777 u114 114),Z2454,Z2454⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3663,Z7163,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z979 28),(R Z4676 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1814 u100 100),(R (R (R Z5362 u36 36) u100 100) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2662,Z6014,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z369 71),Z3859,Z7309,(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R (R Z4991 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R (R Z5498 u114 114) u127 127),Z2054,Z2054⟩,⟨(R u117 Z2863 117),Z6736,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z599,(R (R Z4207 u36 36) u100 100),Z7618,Z599⟩,⟨(R (R Z1340 u92 92) u94 94),Z5117,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2232,(R Z5646 u127 127),Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z6838,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,Z7045,(R u65 Z25 65)⟩,⟨Z877,(R (R Z4494 u36 36) u100 100),Z877,Z877⟩,⟨Z1614,(R (R Z5255 u36 36) u100 100),Z1614,Z1614⟩,⟨(R Z2503 u128 128),(R Z5810 u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z285,Z3710,Z7203,Z285⟩,⟨Z1003,Z4904,Z1003,Z1003⟩,⟨Z1931,(R Z5382 u109 109),Z1931,Z1931⟩,⟨(R Z2690 u36 36),Z6150,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z436,Z3882,Z7408,Z436⟩,⟨Z1195,(R Z5020 u127 127),Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2917,Z6756,Z2917,Z2917⟩⟩,⟨⟨Z664,Z4264,Z7674,Z664⟩,⟨(R Z1390 u92 92),(R (R Z5135 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u12 Z2252 12),(R (R Z5667 u36 36) u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6874,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,Z7076,(R u1 Z41 1)⟩,⟨(R Z914 u114 114),Z4547,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1695 65),(R (R Z5315 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2582 u54 54),(R Z5840 u114 114),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3763,Z7257,(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),Z4935,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1974,(R Z5402 u127 127),Z1974,Z1974⟩,⟨(R u117 Z2757 117),Z6426,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z487 u76 76),Z4088,Z7474,(R Z487 u76 76)⟩,⟨Z1223,(R (R Z5061 u36 36) u100 100),Z1223,Z1223⟩,⟨(R Z2162 u46 46),(R (R Z5586 u93 93) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2947 57),Z6787,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4308,Z7727,(R Z704 u94 94)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5160,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R Z2316 u46 46),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3322,Z6897,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3610,Z7114,Z88⟩,⟨Z958,(R Z4620 u127 127),Z958,Z958⟩,⟨(R (R Z1761 u100 100) u114 114),Z5342,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2643,Z5954,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z3822,Z7277,(R u7 Z337 7)⟩,⟨Z1115,(R (R (R Z4967 u36 36) u93 93) u100 100),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5441,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z6715,Z2830,Z2830⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z4143 u36 36) u100 100),Z7516,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1265 121),Z5083,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z5614,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6812,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4392 u93 93) u109 109),Z7813,(R u12 Z771 12)⟩,⟨(R u62 Z1504 62),(R Z5200 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2407,Z5736,Z2407,Z2407⟩,⟨Z3378,Z6918,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z6990,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z4475 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1578,(R Z5241 u114 114),Z1578,Z1578⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5790 u109 109) u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3672,Z7173,(R u7 (R u1 Z205 1) 7)⟩,⟨Z983,(R Z4688 u114 114),Z983,Z983⟩,⟨Z1871,Z5368,Z1871,Z1871⟩,⟨Z2666,Z6029,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3863,Z7337,(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R (R Z4995 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R Z5512 u93 93),Z2064,Z2064⟩,⟨Z2884,Z6741,Z2884,Z2884⟩⟩,⟨⟨Z621,Z4220,Z7623,Z621⟩,⟨(R u28 Z1349 28),(R Z5121 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,(R (R Z5654 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u121 Z3060 121),Z6852,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7049,(R u65 Z29 65)⟩,⟨Z885,(R (R Z4503 u36 36) u100 100),Z885,Z885⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5267 u127 127),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2507,(R (R Z5817 u109 109) u114 114),Z2507,Z2507⟩⟩,⟨⟨Z290,Z3719,Z7215,Z290⟩,⟨Z1012,(R (R Z4909 u36 36) u100 100),Z1012,Z1012⟩,⟨(R (R Z1949 u46 46) u54 54),Z5387,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2701,Z6174,Z2701,Z2701⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z3927 u36 36) u100 100),Z7438,(R u12 Z452 12)⟩,⟨Z1204,(R Z5036 u114 114),Z1204,Z1204⟩,⟨(R u121 Z2112 121),(R Z5549 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z6760,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4273,Z7682,(R Z677 u46 46)⟩,⟨(R u28 Z1396 28),Z5141,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u12 Z2261 12),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3207 126),Z6884,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,Z7084,(R u1 Z45 1)⟩,⟨Z932,(R Z4560 u109 109),Z932,Z932⟩,⟨(R u65 Z1703 65),Z5325,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,(R Z5846 u127 127),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z319 71),Z3780,Z7262,(R u71 Z319 71)⟩,⟨Z1077,(R (R Z4940 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R Z5407 u114 114) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6471,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z492 u76 76),Z4102,Z7483,(R Z492 u76 76)⟩,⟨Z1227,(R Z5067 u114 114),Z1227,Z1227⟩,⟨Z2169,(R (R (R Z5590 u36 36) u100 100) u109 109),Z2169,Z2169⟩,⟨(R u121 Z2952 121),Z6791,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4322 u36 36) u100 100),Z7773,(R u7 Z714 7)⟩,⟨(R u28 Z1412 28),(R Z5172 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 Z2386 126),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3331,Z6901,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3615,Z7139,(R u7 (R u1 Z101 1) 7)⟩,⟨Z967,(R Z4640 u109 109),Z967,Z967⟩,⟨Z1776,Z5349,Z1776,Z1776⟩,⟨Z2647,Z5970,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),Z3826,Z7287,(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R Z4972 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2842,Z6719,Z2842,Z2842⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4177,Z7552,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1277 121),Z5089,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5620,Z2212,Z2212⟩,⟨Z3018,Z6816,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z777 12),(R Z4412 u93 93),Z7843,(R u12 Z777 12)⟩,⟨(R u62 Z1513 62),Z5206,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2413,Z5750,Z2413,Z2413⟩,⟨Z3386,Z6924,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,Z7022,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4482 u36 36) u100 100) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5246 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2485,(R Z5796 u114 114),Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3679,Z7193,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),Z4702,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1897 u53 53),Z5373,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2671,Z6043,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z418 65),Z3874,Z7377,(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R (R Z5000 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,(R Z5519 u93 93),Z2076,Z2076⟩,⟨(R (R Z2899 u54 54) u64 64),Z6745,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4232 u114 114),Z7637,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1379,(R Z5126 u127 127),Z1379,Z1379⟩,⟨Z2240,(R (R Z5658 u36 36) u100 100),Z2240,Z2240⟩,⟨(R Z3092 u64 64),Z6859,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,Z7060,(R u65 Z33 65)⟩,⟨Z892,(R (R Z4508 u36 36) u100 100),Z892,Z892⟩,⟨Z1659,(R Z5290 u109 109),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5826 u109 109) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z295,Z3737,Z7223,Z295⟩,⟨(R Z1020 u92 92),(R Z4915 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1955,(R (R Z5391 u109 109) u114 114),Z1955,Z1955⟩,⟨(R (R Z2715 u100 100) u114 114),Z6218,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z465,Z4058,Z7455,Z465⟩,⟨Z1212,(R (R Z5046 u114 114) u127 127),Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R (R Z5564 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2933 57),Z6764,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z689,Z4280,Z7702,Z689⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5149 u109 109),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2280,(R (R Z5677 u36 36) u100 100),Z2280,Z2280⟩,⟨(R Z3232 u64 64),Z6888,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,Z7089,(R u65 Z65 65)⟩,⟨Z941,Z4580,Z941,Z941⟩,⟨Z1720,(R Z5331 u93 93),Z1720,Z1720⟩,⟨Z2623,(R Z5855 u114 114),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z326 71),Z3786,Z7266,(R u71 Z326 71)⟩,⟨Z1088,(R Z4944 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5417 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6518,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),Z4114,Z7495,(R u12 Z503 12)⟩,⟨Z1231,Z5075,Z1231,Z1231⟩,⟨Z2180,(R (R Z5595 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u121 Z2957 121),Z6798,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4334,Z7783,(R u7 Z722 7)⟩,⟨Z1449,Z5185,Z1449,Z1449⟩,⟨(R u126 Z2393 126),(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,Z7149,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R Z4647 u109 109) u127 127),Z971,Z971⟩,⟨(R Z1789 u36 36),(R (R Z5353 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z5986,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z3830,Z7291,(R u71 Z361 71)⟩,⟨Z1129,(R Z4977 u93 93),Z1129,Z1129⟩,⟨Z2024,(R (R Z5451 u36 36) u100 100),Z2024,Z2024⟩,⟨(R Z2849 u53 53),Z6725,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4184,Z7584,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1300 28),(R (R (R Z5103 u36 36) u93 93) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2219,(R Z5632 u114 114),Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z6824,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z800,(R (R Z4422 u36 36) u100 100),Z7849,Z800⟩,⟨(R u62 Z1519 62),(R (R Z5210 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2426,Z5756,Z2426,Z2426⟩,⟨Z3415,Z6933,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7032,(R u65 Z20 65)⟩,⟨Z859,(R (R Z4488 u36 36) u100 100),Z859,Z859⟩,⟨Z1606,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1606,Z1606⟩,⟨Z2493,(R Z5802 u114 114),Z2493,Z2493⟩⟩,⟨⟨Z267,Z3694,Z7198,Z267⟩,⟨Z997,Z4724,Z997,Z997⟩,⟨(R Z1919 u109 109),Z5377,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2679,Z6118,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z427 65),Z3878,Z7393,(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5015 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u100 100),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2910,Z6751,Z2910,Z2910⟩⟩,⟨⟨Z653,Z4254,Z7659,Z653⟩,⟨Z1386,(R (R (R Z5130 u36 36) u100 100) u109 109),Z1386,Z1386⟩,⟨Z2245,(R (R Z5663 u36 36) u100 100),Z2245,Z2245⟩,⟨(R Z3121 u92 92),Z6870,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z7068,(R u1 Z37 1)⟩,⟨Z904,(R Z4524 u109 109),Z904,Z904⟩,⟨(R u1 Z1672 1),Z5310,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5835 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3758,Z7232,(R u7 Z304 7)⟩,⟨Z1044,(R (R Z4925 u36 36) u100 100),Z1044,Z1044⟩,⟨Z1969,(R Z5397 u114 114),Z1969,Z1969⟩,⟨(R u117 Z2746 117),Z6342,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z483,(R (R Z4076 u36 36) u100 100),Z7459,Z483⟩,⟨Z1219,(R Z5056 u127 127),Z1219,Z1219⟩,⟨Z2151,(R (R (R Z5576 u93 93) u114 114) u127 127),Z2151,Z2151⟩,⟨(R u57 Z2942 57),Z6779,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4304,Z7719,(R Z699 u94 94)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5156 u127 127),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7101,(R u65 Z69 65)⟩,⟨Z947,(R Z4592 u109 109),Z947,Z947⟩,⟨Z1743,(R Z5337 u93 93),Z1743,Z1743⟩,⟨Z2634,(R (R Z5862 u114 114) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3799,Z7271,(R (R u71 Z333 71) u79 79)⟩,⟨Z1103,Z4949,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5432,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z6690,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4128,Z7504,(R (R Z541 u76 76) u79 79)⟩,⟨Z1235,Z5079,Z1235,Z1235⟩,⟨Z2187,(R Z5602 u114 114),Z2187,Z2187⟩,⟨(R (R u121 Z2964 121) u125 125),Z6806,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z765 12),(R Z4368 u127 127),Z7791,(R u12 Z765 12)⟩,⟨Z1461,(R (R Z5196 u36 36) u100 100),Z1461,Z1461⟩,⟨Z2402,(R (R Z5705 u36 36) u100 100),Z2402,Z2402⟩,⟨Z3359,Z6912,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3647,Z7158,(R Z188 u76 76)⟩,⟨(R u28 Z975 28),Z4668,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1803,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1803,Z1803⟩,⟨Z2658,Z6005,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),Z3837,Z7299,(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z4982,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z5475 u114 114),Z2044,Z2044⟩,⟨(R u117 Z2854 117),Z6732,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4201,Z7601,(R u28 (R u12 Z563 12) 28)⟩,⟨Z1322,(R Z5113 u93 93),Z1322,Z1322⟩,⟨Z2224,(R Z5640 u114 114),Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z6834,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4452,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1557,(R (R Z5227 u93 93) u109 109),Z1557,Z1557⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5761 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3430,Z6944,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,Z6976,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4471 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1569,(R Z5233 u93 93),Z1569,Z1569⟩,⟨Z2459,Z5781,Z2459,Z2459⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3665,Z7164,(R (R Z193 u76 76) u100 100)⟩,⟨Z980,(R Z4682 u114 114),Z980,Z980⟩,⟨(R Z1815 u100 100),Z5364,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2663,Z6018,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z370 71),Z3860,Z7314,(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R (R Z4992 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u36 36),(R Z5502 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2864 117),Z6737,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z609,(R (R Z4208 u36 36) u100 100),Z7619,Z609⟩,⟨Z1341,Z5118,Z1341,Z1341⟩,⟨Z2233,Z5650,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z6848,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,Z7046,(R u65 Z26 65)⟩,⟨Z879,(R (R Z4495 u36 36) u100 100),Z879,Z879⟩,⟨(R u28 Z1623 28),(R (R Z5256 u36 36) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2504 u128 128),Z5814,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z287,Z3713,Z7204,Z287⟩,⟨Z1006,Z4905,Z1006,Z1006⟩,⟨Z1937,Z5383,Z1937,Z1937⟩,⟨(R Z2691 u36 36),Z6154,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z440,Z3883,Z7417,Z440⟩,⟨Z1197,Z5022,Z1197,Z1197⟩,⟨(R u57 Z2093 57),(R (R Z5541 u93 93) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2920,Z6757,Z2920,Z2920⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4266 u36 36) u100 100),Z7675,(R Z674 u46 46)⟩,⟨(R Z1391 u92 92),(R (R Z5136 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2254,(R (R Z5669 u36 36) u100 100),Z2254,Z2254⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6875,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,Z7078,(R u1 Z42 1)⟩,⟨(R Z915 u114 114),Z4548,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1698 65),Z5317,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u54 54),(R Z5841 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),Z3775,Z7259,(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R Z4936 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,(R Z5403 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2758 117),Z6434,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4098 u114 114),Z7475,(R Z488 u76 76)⟩,⟨Z1224,Z5064,Z1224,Z1224⟩,⟨Z2163,(R (R Z5587 u36 36) u100 100),Z2163,Z2163⟩,⟨(R u57 Z2948 57),Z6788,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4312 u127 127),Z7728,(R u7 Z707 7)⟩,⟨(R u28 Z1409 28),Z5163,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2318 u46 46),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,Z7120,(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R Z4624 u109 109),Z961,Z961⟩,⟨(R (R Z1762 u100 100) u114 114),Z5343,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2644,Z5958,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z3823,Z7278,(R u7 Z338 7)⟩,⟨Z1118,(R Z4968 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R (R Z5443 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2831,Z6716,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4144 u36 36) u100 100),Z7519,(R u12 Z551 12)⟩,⟨(R u121 Z1270 121),Z5085,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z5615,Z2200,Z2200⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6813,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z773,(R Z4396 u93 93),Z7824,Z773⟩,⟨(R u62 Z1507 62),Z5201,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2408,(R (R Z5742 u114 114) u127 127),Z2408,Z2408⟩,⟨Z3382,Z6919,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7003,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4476 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1579,Z5242,Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5791 u109 109),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3674,Z7179,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z4691 u114 114) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1893,Z5370,Z1893,Z1893⟩,⟨Z2667,Z6030,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z405 1),Z3866,Z7347,(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,(R (R Z5515 u93 93) u114 114),Z2070,Z2070⟩,⟨Z2885,Z6742,Z2885,Z2885⟩⟩,⟨⟨Z623,(R Z4223 u109 109),Z7624,Z623⟩,⟨Z1358,Z5122,Z1358,Z1358⟩,⟨Z2237,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2237,Z2237⟩,⟨(R Z3069 u127 127),Z6853,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,Z7052,(R u65 Z30 65)⟩,⟨Z887,(R (R Z4504 u36 36) u100 100),Z887,Z887⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5272,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z5818 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3722,Z7219,Z292⟩,⟨Z1015,Z4911,Z1015,Z1015⟩,⟨(R (R Z1950 u46 46) u54 54),Z5388,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2710,Z6182,Z2710,Z2710⟩⟩,⟨⟨(R u12 Z453 12),Z3966,Z7440,(R u12 Z453 12)⟩,⟨Z1205,Z5040,Z1205,Z1205⟩,⟨(R u121 Z2117 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2928 u128 128),Z6761,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),Z4274,Z7683,(R Z678 u46 46)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5142 u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2269,(R (R Z5673 u36 36) u100 100),Z2269,Z2269⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6885,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,Z7086,(R u65 Z62 65)⟩,⟨Z935,(R Z4567 u114 114),Z935,Z935⟩,⟨(R u65 Z1704 65),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z5850,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3782,Z7263,(R u71 Z321 71)⟩,⟨Z1079,Z4941,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5410,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6509,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z493,Z4104,Z7484,Z493⟩,⟨Z1228,Z5071,Z1228,Z1228⟩,⟨Z2173,(R (R Z5591 u36 36) u100 100),Z2173,Z2173⟩,⟨(R u121 Z2953 121),Z6793,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4323 u36 36) u100 100),Z7776,(R u7 Z716 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5176,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u126 Z2388 126),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,Z6903,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,Z7146,(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,(R Z4644 u109 109),Z968,Z968⟩,⟨Z1779,Z5350,Z1779,Z1779⟩,⟨Z2648,Z5974,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),Z3827,Z7288,(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z4973 u93 93) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z5447 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2846 u53 53),Z6720,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u12 Z555 12),Z4179,Z7566,(R u12 Z555 12)⟩,⟨Z1288,(R (R Z5090 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2213,Z5622,Z2213,Z2213⟩,⟨(R u57 Z3019 57),Z6818,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z782,(R Z4414 u93 93),Z7844,Z782⟩,⟨(R u62 Z1515 62),(R Z5207 u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2415,(R Z5752 u127 127),Z2415,Z2415⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,Z7023,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4484 u36 36) u100 100) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5247 u36 36) u100 100),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2487,Z5797,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3689,Z7194,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z988 28),Z4704,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u117 Z1900 117),(R Z5374 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2673,Z6086,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z421 65),Z3875,Z7383,(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),(R (R Z5520 u93 93) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6748,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4244,Z7641,(R (R Z650 u93 93) u109 109)⟩,⟨Z1381,(R (R Z5127 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2241,(R (R Z5660 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3105,Z6863,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z7061,(R u65 Z34 65)⟩,⟨Z895,(R (R (R Z4510 u36 36) u100 100) u127 127),Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z5292 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3739,Z7224,Z296⟩,⟨(R Z1021 u92 92),Z4919,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1962,(R Z5394 u109 109),Z1962,Z1962⟩,⟨(R (R Z2716 u100 100) u114 114),Z6270,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z472,Z4060,Z7456,Z472⟩,⟨Z1213,Z5049,Z1213,Z1213⟩,⟨(R Z2131 u109 109),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2938 57),Z6771,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z691,(R Z4284 u109 109),Z7706,Z691⟩,⟨(R u28 Z1401 28),Z5150,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5678 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3233 u64 64),Z6889,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,Z7090,(R u65 Z66 65)⟩,⟨Z942,Z4583,Z942,Z942⟩,⟨Z1729,(R (R Z5332 u93 93) u109 109),Z1729,Z1729⟩,⟨Z2629,(R (R Z5856 u114 114) u127 127),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z328 71),Z3787,Z7267,(R u71 Z328 71)⟩,⟨(R Z1098 u54 54),Z4945,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1992 7),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6527,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z519,Z4116,Z7496,Z519⟩,⟨Z1232,(R (R Z5076 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2183,(R (R Z5596 u36 36) u100 100),Z2183,Z2183⟩,⟨(R u121 Z2961 121),Z6800,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4350,Z7784,(R u7 Z723 7)⟩,⟨Z1450,Z5190,Z1450,Z1450⟩,⟨(R u126 Z2394 126),(R (R Z5699 u36 36) u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3352,Z6908,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3642,Z7151,(R u12 Z158 12)⟩,⟨(R u28 Z972 28),(R (R Z4648 u109 109) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1790 u36 36),(R (R Z5354 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,Z5994,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),Z3831,Z7293,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5452 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2850,Z6726,Z2850,Z2850⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4187 u127 127),Z7585,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1302 28),(R Z5105 u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z5633,Z2220,Z2220⟩,⟨(R u57 Z3029 57),Z6831,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z804,(R (R Z4423 u36 36) u100 100),Z7850,Z804⟩,⟨(R u62 Z1520 62),(R Z5221 u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2427,Z5758,Z2427,Z2427⟩,⟨Z3425,Z6938,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7037,(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z4490 u36 36) u100 100) u114 114),Z864,Z864⟩,⟨Z1609,(R (R Z5251 u36 36) u100 100),Z1609,Z1609⟩,⟨Z2495,(R Z5805 u114 114),Z2495,Z2495⟩⟩,⟨⟨Z268,Z3696,Z7199,Z268⟩,⟨Z999,(R Z4728 u127 127),Z999,Z999⟩,⟨Z1924,Z5379,Z1924,Z1924⟩,⟨Z2681,Z6126,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z428 65),Z3879,Z7398,(R u65 Z428 65)⟩,⟨Z1177,Z5016,Z1177,Z1177⟩,⟨(R Z2082 u100 100),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2911,Z6752,Z2911,Z2911⟩⟩,⟨⟨Z654,(R Z4257 u93 93),Z7661,Z654⟩,⟨Z1387,(R (R Z5131 u36 36) u100 100),Z1387,Z1387⟩,⟨(R u12 Z2246 12),(R (R (R Z5664 u36 36) u100 100) u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6871,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,Z7069,(R u1 Z38 1)⟩,⟨Z907,(R Z4531 u114 114),Z907,Z907⟩,⟨(R u65 Z1689 65),(R Z5312 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2563,(R (R Z5836 u109 109) u127 127),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z305 7),Z3759,Z7235,(R u7 Z305 7)⟩,⟨(R Z1046 u53 53),Z4927,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1971,Z5398,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z6386,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z484,Z4082,Z7460,Z484⟩,⟨Z1220,Z5057,Z1220,Z1220⟩,⟨(R Z2157 u46 46),(R Z5579 u93 93),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2943 57),Z6780,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4305,Z7720,(R Z701 u94 94)⟩,⟨(R u28 Z1405 28),(R Z5157 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z5682 u36 36) u100 100) u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7103,(R u65 Z70 65)⟩,⟨Z948,Z4596,Z948,Z948⟩,⟨Z1756,(R Z5338 u93 93),Z1756,Z1756⟩,⟨Z2635,(R Z5867 u127 127),Z2635,Z2635⟩⟩,⟨⟨Z334,Z3800,Z7274,Z334⟩,⟨Z1106,Z4950,Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z5436,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6694,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4130,Z7506,(R Z543 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5080 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z5606,Z2188,Z2188⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6807,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z768,(R Z4372 u93 93),Z7792,Z768⟩,⟨Z1464,Z5197,Z1464,Z1464⟩,⟨Z2403,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2403,Z2403⟩,⟨Z3372,Z6913,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3649,Z7159,(R (R Z189 u76 76) u100 100)⟩,⟨Z976,(R Z4670 u127 127),Z976,Z976⟩,⟨Z1805,(R (R Z5358 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2659,Z6006,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),Z3841,Z7300,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z4985 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,Z5478,Z2050,Z2050⟩,⟨(R u117 Z2855 117),Z6733,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u12 Z564 12),Z4203,Z7602,(R u12 Z564 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5114 u93 93) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2225,(R Z5641 u114 114),Z2225,Z2225⟩,⟨(R u57 Z3033 57),Z6835,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z808 u79 79),Z4457,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1560,(R Z5228 u93 93),Z1560,Z1560⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5766 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3441,Z6951,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,Z6980,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z4472 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1574,(R (R Z5234 u93 93) u127 127),Z1574,Z1574⟩,⟨Z2463,Z5786,Z2463,Z2463⟩⟩,⟨⟨Z194,Z3670,Z7167,Z194⟩,⟨(R u28 Z981 28),(R Z4684 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1816 u100 100),Z5366,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2664,Z6022,Z2664,Z2664⟩⟩,⟨⟨Z387,Z3861,Z7326,Z387⟩,⟨(R u7 Z1149 7),(R (R Z4993 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R (R (R Z5509 u36 36) u93 93) u100 100),Z2058,Z2058⟩,⟨(R Z2876 u127 127),Z6739,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z615,Z4215,Z7620,Z615⟩,⟨(R u28 Z1346 28),(R Z5119 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2234,(R Z5652 u127 127),Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z6850,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,Z7047,(R u65 Z27 65)⟩,⟨Z882,(R (R Z4496 u36 36) u100 100),Z882,Z882⟩,⟨(R Z1630 u64 64),(R (R (R Z5257 u36 36) u100 100) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2505 u128 128),(R Z5815 u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z288,Z3715,Z7207,Z288⟩,⟨Z1008,(R Z4907 u93 93),Z1008,Z1008⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5384 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2697,Z6155,Z2697,Z2697⟩⟩,⟨⟨(R u12 Z441 12),Z3884,Z7428,(R u12 Z441 12)⟩,⟨Z1200,(R Z5029 u109 109),Z1200,Z1200⟩,⟨(R u57 Z2095 57),(R Z5542 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z6758,Z2923,Z2923⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4267 u36 36) u100 100),Z7676,(R Z675 u46 46)⟩,⟨(R Z1392 u92 92),(R (R (R Z5137 u36 36) u100 100) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u12 Z2255 12),(R (R Z5670 u36 36) u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3204 126),Z6878,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7079,(R u1 Z43 1)⟩,⟨(R Z916 u114 114),Z4556,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1700 65),Z5318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u54 54),(R (R Z5842 u114 114) u127 127),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),Z3776,Z7260,(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),Z4937,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1976,(R Z5405 u114 114),Z1976,Z1976⟩,⟨(R u117 Z2761 117),Z6469,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4099 u114 114),Z7476,(R Z489 u76 76)⟩,⟨Z1225,(R Z5065 u109 109),Z1225,Z1225⟩,⟨Z2166,(R (R Z5588 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u121 Z2949 121),Z6789,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4320,Z7729,(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5166 u109 109) u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2319 u46 46),(R (R Z5690 u36 36) u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3326,Z6899,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3612,Z7122,(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,(R (R Z4627 u109 109) u114 114),Z964,Z964⟩,⟨(R (R Z1764 u100 100) u114 114),Z5345,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2645,Z5962,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),Z3824,Z7284,(R u7 Z339 7)⟩,⟨Z1121,(R Z4969 u93 93),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R (R Z5444 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2833,Z6717,Z2833,Z2833⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4168 u114 114),Z7520,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1271 121),Z5086,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z5616 u127 127),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6814,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z774,(R (R Z4400 u93 93) u114 114),Z7827,Z774⟩,⟨(R u62 Z1509 62),(R Z5202 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2409,Z5744,Z2409,Z2409⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,Z7006,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4478 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5244,Z1584,Z1584⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5793 u109 109),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3675,Z7182,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z4692 u114 114) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1894 u53 53),Z5371,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2668,Z6031,Z2668,Z2668⟩⟩,⟨⟨Z410,Z3868,Z7364,Z410⟩,⟨(R u71 Z1165 71),(R (R Z4997 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z5516 u93 93),Z2071,Z2071⟩,⟨Z2888,Z6743,Z2888,Z2888⟩⟩,⟨⟨Z625,(R Z4224 u109 109),Z7627,Z625⟩,⟨Z1367,Z5124,Z1367,Z1367⟩,⟨Z2238,(R (R Z5656 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z7054,(R u65 Z31 65)⟩,⟨Z888,(R (R Z4506 u36 36) u100 100),Z888,Z888⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5275,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),(R Z5820 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z293,Z3733,Z7220,Z293⟩,⟨(R Z1017 u92 92),(R Z4913 u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1951,(R Z5389 u127 127),Z1951,Z1951⟩,⟨(R (R Z2713 u100 100) u114 114),Z6198,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u12 Z456 12),Z4055,Z7441,(R u12 Z456 12)⟩,⟨Z1207,(R Z5041 u127 127),Z1207,Z1207⟩,⟨(R u121 Z2119 121),(R Z5556 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2929 u128 128),Z6762,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z679,Z4276,Z7699,Z679⟩,⟨(R u28 Z1398 28),(R Z5147 u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2271,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2271,Z2271⟩,⟨Z3228,Z6886,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7087,(R u65 Z63 65)⟩,⟨Z938,(R Z4568 u114 114),Z938,Z938⟩,⟨Z1706,(R Z5329 u93 93),Z1706,Z1706⟩,⟨Z2620,(R Z5851 u127 127),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3783,Z7264,(R u71 Z322 71)⟩,⟨Z1082,Z4942,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5411 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6510,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u12 Z496 12),Z4110,Z7487,(R u12 Z496 12)⟩,⟨Z1229,(R Z5072 u127 127),Z1229,Z1229⟩,⟨Z2175,(R (R (R Z5592 u36 36) u100 100) u114 114),Z2175,Z2175⟩,⟨(R u121 Z2955 121),Z6794,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4324 u36 36) u100 100),Z7778,(R u7 Z719 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5177 u127 127),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u126 Z2390 126),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3337,Z6904,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,Z7147,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R Z4645 u109 109) u127 127),Z969,Z969⟩,⟨(R Z1787 u36 36),(R Z5351 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2649,Z5978,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),Z3828,Z7289,(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R Z4974 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2847 u53 53),Z6722,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4180,Z7572,(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1290 28),Z5100,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2216,Z5623,Z2216,Z2216⟩,⟨(R u57 Z3020 57),Z6821,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z798,(R Z4416 u93 93),Z7845,Z798⟩,⟨(R u62 Z1516 62),(R Z5208 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2423,(R Z5753 u109 109),Z2423,Z2423⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7024,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4486 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5248 u36 36) u100 100),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2489,Z5799,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3690,Z7196,(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,(R Z4708 u127 127),Z989,Z989⟩,⟨(R u117 Z1903 117),Z5375,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,Z6094,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z422 65),Z3876,Z7384,(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5012,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),(R (R (R Z5521 u36 36) u93 93) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6749,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4248,Z7654,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1384,(R (R Z5128 u36 36) u100 100),Z1384,Z1384⟩,⟨Z2242,(R (R Z5661 u36 36) u100 100),Z2242,Z2242⟩,⟨(R (R Z3119 u92 92) u128 128),Z6866,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3533,Z7062,Z35⟩,⟨Z901,(R (R (R Z4512 u36 36) u100 100) u127 127),Z901,Z901⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z5830 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3754,Z7226,Z297⟩,⟨(R Z1022 u92 92),(R Z4920 u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1965,(R Z5395 u109 109),Z1965,Z1965⟩,⟨(R Z2717 u100 100),Z6294,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z473,(R Z4065 u93 93),Z7457,Z473⟩,⟨Z1215,(R Z5050 u127 127),Z1215,Z1215⟩,⟨Z2136,(R Z5570 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z6773,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z693,(R Z4292 u114 114),Z7712,Z693⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5151 u114 114),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R Z2291 u76 76),(R (R (R Z5679 u36 36) u100 100) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3234 u64 64),Z6890,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7092,(R u65 Z67 65)⟩,⟨Z943,Z4584,Z943,Z943⟩,⟨(R Z1734 u36 36),(R Z5333 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,(R Z5860 u114 114),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3789,Z7269,(R u71 Z329 71)⟩,⟨(R Z1101 u54 54),(R Z4946 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6622,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z535,Z4124,Z7498,Z535⟩,⟨Z1233,Z5077,Z1233,Z1233⟩,⟨Z2185,(R (R (R Z5597 u36 36) u100 100) u127 127),Z2185,Z2185⟩,⟨(R u121 Z2962 121),Z6801,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4358,Z7787,(R u7 Z725 7)⟩,⟨Z1455,(R Z5192 u127 127),Z1455,Z1455⟩,⟨(R Z2396 u109 109),(R (R Z5700 u36 36) u100 100),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3353,Z6909,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3644,Z7154,(R Z164 u36 36)⟩,⟨Z973,(R Z4652 u114 114),Z973,Z973⟩,⟨Z1791,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1791,Z1791⟩,⟨Z2656,Z5998,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z3833,Z7294,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z4979 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2033,(R (R (R Z5453 u36 36) u100 100) u127 127),Z2033,Z2033⟩,⟨(R Z2851 u53 53),Z6727,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z561 12),Z4192,Z7586,(R u12 Z561 12)⟩,⟨Z1305,(R (R Z5107 u93 93) u109 109),Z1305,Z1305⟩,⟨Z2222,Z5636,Z2222,Z2222⟩,⟨(R u57 Z3030 57),Z6832,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4424 u36 36) u100 100),Z7851,(R (R Z805 u76 76) u79 79)⟩,⟨Z1553,(R Z5222 u93 93),Z1553,Z1553⟩,⟨Z2432,Z5759,Z2432,Z2432⟩,⟨Z3427,Z6939,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7038,(R u65 Z22 65)⟩,⟨Z873,(R (R (R Z4491 u36 36) u100 100) u114 114),Z873,Z873⟩,⟨(R u28 Z1611 28),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2498,(R (R Z5806 u114 114) u127 127),Z2498,Z2498⟩⟩,⟨⟨Z269,Z3707,Z7200,Z269⟩,⟨Z1000,(R Z4730 u127 127),Z1000,Z1000⟩,⟨Z1925,Z5380,Z1925,Z1925⟩,⟨Z2684,Z6142,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z430 65),Z3880,Z7403,(R u65 Z430 65)⟩,⟨Z1182,Z5018,Z1182,Z1182⟩,⟨Z2083,(R (R (R Z5529 u36 36) u93 93) u100 100),Z2083,Z2083⟩,⟨Z2914,Z6753,Z2914,Z2914⟩⟩,⟨⟨Z657,(R Z4259 u93 93),Z7667,Z657⟩,⟨(R Z1388 u92 92),(R (R (R Z5132 u36 36) u100 100) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2248,(R (R Z5665 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6872,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z7074,(R u1 Z39 1)⟩,⟨(R Z912 u114 114),Z4541,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1692 65),(R Z5313 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R (R Z5837 u109 109) u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z3760,Z7239,(R u7 Z306 7)⟩,⟨(R Z1047 u53 53),(R Z4931 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1972,Z5400,Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z6394,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z485,Z4083,Z7466,Z485⟩,⟨Z1221,(R Z5059 u93 93),Z1221,Z1221⟩,⟨(R Z2159 u46 46),(R (R Z5580 u93 93) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2945 57),Z6784,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4306,Z7721,(R Z702 u94 94)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5158,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2308,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2308,Z2308⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,Z7107,(R u65 Z71 65)⟩,⟨Z950,Z4614,Z950,Z950⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5339 u93 93) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2640,(R Z5868 u127 127),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),Z3818,Z7275,(R u7 Z335 7)⟩,⟨Z1108,(R Z4951 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5437 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4140,Z7510,(R (R Z544 u76 76) u79 79)⟩,⟨(R u57 Z1248 57),Z5081,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5611 u114 114),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6810,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z769 12),(R (R (R Z4374 u36 36) u93 93) u100 100),Z7808,(R u12 Z769 12)⟩,⟨Z1469,Z5198,Z1469,Z1469⟩,⟨Z2404,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2404,Z2404⟩,⟨Z3373,Z6914,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3651,Z7160,(R Z190 u100 100)⟩,⟨Z977,(R Z4672 u127 127),Z977,Z977⟩,⟨Z1808,(R (R Z5360 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2660,Z6007,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z367 71),Z3854,Z7301,(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),(R Z5485 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2857,Z6734,Z2857,Z2857⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4204,Z7612,(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5115 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2226,(R (R Z5642 u114 114) u127 127),Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z6836,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4464,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1563,(R (R Z5229 u93 93) u114 114),Z1563,Z1563⟩,⟨(R (R Z2452 u79 79) u127 127),Z5769,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40467 ok40467)
