import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16816 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 963875881829974080) (lf 155659) (lf 155659)) (node (lf 134152566751380) (lf 7674737324360576057356) (lf 134152566751380) (lf 134152566751380)) (lf 9224362949183415074970) (lf 1035927978913873974)) (node (node (lf 1695889) (lf 1008923972329013334) (lf 1695889) (lf 1695889)) (node (lf 12953567392) (lf 7969885240535582031904) (lf 12953567392) (lf 12953567392)) (lf 1966313) (lf 864774698050256920)) (node (node (lf 118757994471572) (lf 1130491477332590612) (lf 118757994471572) (lf 118757994471572)) (lf 121510062301381) (lf 2056379) (lf 864785693569187884)) (node (node (lf 11476967587) (lf 1130517868967493702) (lf 11476967587) (lf 11476967587)) (lf 9003002018649834406084) (lf 3375457) (lf 98964100431924))) (node (node (node (lf 1597603) (lf 1008922871206674504) (lf 1597603) (lf 1597603)) (node (lf 532535) (lf 7969930269934786052116) (lf 532535) (lf 532535)) (lf 69825364451415) (lf 131948912115719)) (node (node (lf 14026940557) (lf 123152416669792) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 8191327254005001420868) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 8265105198911463276568)) (node (node (lf 18143888236557) (lf 138003608223766) (lf 18143888236557) (lf 18143888236557)) (lf 6375989319) (lf 3162383) (lf 94565114347564)) (node (node (lf 127005875298467) (lf 91269398331412) (lf 127005875298467) (lf 127005875298467)) (lf 999917878962176198) (lf 3187075) (lf 100063611781174))) (node (node (node (lf 1122439) (lf 126450951569480) (lf 1122439) (lf 1122439)) (node (lf 1414164371814629418) (lf 891820483057057814) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025179297) (lf 119855828156506)) (node (node (lf 99516071190675) (lf 131949851967594) (lf 99516071190675) (lf 99516071190675)) (lf 98531217821735768159698950) (lf 132507124957392) (lf 810733701947621404)) (node (node (lf 990879889489035404) (lf 1130517866417356832) (lf 990879889489035404) (lf 990879889489035404)) (lf 101553310987325458780586000) (lf 3244321) (lf 864790091615698996)) (node (node (lf 1417261) (lf 15570616456) (lf 1417261) (lf 1417261)) (lf 53332287332425) (lf 83571944439832) (lf 864793389747929146))) (node (node (node (lf 1155085) (lf 963886876543598676) (lf 1155085) (lf 1155085)) (node (lf 69823216705567) (lf 7305631313796454940698) (lf 69823216705567) (lf 69823216705567)) (lf 128108608643239) (lf 702645111867277336)) (node (node (lf 7822230220957885309060) (lf 138003608567902) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 113813212455107) (lf 1859763) (lf 1080949679992946716)) (node (node (lf 87045020344130017658339344) (lf 1130512369530224682) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14698586323) (lf 3457353) (lf 963869283418030132)) (node (node (lf 11216124835161132335120) (lf 127557845450840) (lf 11216124835161132335120) (lf 11216124835161132335120)) (lf 1008925627905638552) (lf 918833289090400308) (lf 918839882200711232)))) (node (node (node (node (lf 1138821) (lf 981890280339488832) (lf 1138821) (lf 1138821)) (node (lf 4228309015) (lf 8191291194421656813580) (lf 4228309015) (lf 4228309015)) (lf 14832853149) (lf 100064618856502)) (node (node (lf 1695879) (lf 1080981565830152278) (lf 1695879) (lf 1695879)) (node (lf 4765294659) (lf 8781587015776552484896) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 864774699795087384)) (node (node (lf 1269787) (lf 1103486372243030036) (lf 1269787) (lf 1269787)) (lf 936861435992506508) (lf 69826438225983) (lf 918828888695078956)) (node (node (lf 12013854883) (lf 1103500669920936016) (lf 12013854883) (lf 12013854883)) (lf 9003002018649834291348) (lf 3514795) (lf 8043618185729653817398))) (node (node (node (lf 9463472261) (lf 981902372551442504) (lf 9463472261) (lf 9463472261)) (node (lf 8120623129) (lf 936833390257324054) (lf 8120623129) (lf 8120623129)) (lf 123160269373654) (lf 1008922873824018516)) (node (node (lf 1204243) (lf 123153356243040) (lf 1204243) (lf 1204243)) (node (lf 117111747289221) (lf 7969930297422576746566) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324327) (lf 981868288362102808)) (node (node (lf 1279039888305635340) (lf 137999850618906) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14027448519) (lf 3293455) (lf 1080958476085968940)) (node (node (lf 1035927981061849222) (lf 87970057289750) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1108007568553951430) (lf 3383707) (lf 8265096208204882935862))) (node (node (node (lf 684626317392527492) (lf 8053932104) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105015911276715) (lf 999906875724562454) (lf 105015911276715) (lf 105015911276715)) (lf 123709890896033) (lf 123154363039840)) (node (node (lf 99516339658901) (lf 137998642511892) (lf 99516339658901) (lf 99516339658901)) (lf 127008023109831) (lf 2023669) (lf 864776895194464284)) (node (node (lf 6375612447) (lf 16845684900) (lf 6375612447) (lf 6375612447)) (lf 132506252353743) (lf 3424565) (lf 98963160629300)) (node (node (lf 95119165653132) (lf 936856483760046148) (lf 95119165653132) (lf 95119165653132)) (lf 48933972287513) (lf 954848891969896476) (lf 954865382698156090))) (node (node (node (lf 112711552868493) (lf 1008922872817385556) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015911309487) (lf 7674737332057157451802) (lf 105015911309487) (lf 105015911309487)) (lf 128108608413863) (lf 7084360455804573614104)) (node (node (lf 1253401) (lf 1130484879725854732) (lf 1253401) (lf 1253401)) (lf 981897982156300426) (lf 2007221) (lf 810742497637990444)) (node (node (lf 123705863938201) (lf 138004279935018) (lf 123705863938201) (lf 123705863938201)) (lf 14430134467) (lf 3342673) (lf 981883681927544884)) (node (node (lf 12282405043) (lf 891789696731103244) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 98965107015732) (lf 8855355995265201438784)))) (node (node (node (node (lf 1204359) (lf 105560230625344) (lf 1204359) (lf 1204359)) (node (lf 135252682399922) (lf 1071938082556788756) (lf 135252682399922) (lf 135252682399922)) (lf 14832804045) (lf 963875882433953856)) (node (node (lf 2214731789) (lf 1008926170412744794) (lf 2214731789) (lf 2214731789)) (node (lf 14161584323) (lf 130857454321774) (lf 14161584323) (lf 14161584323)) (lf 876621) (lf 83570937364504)) (node (node (lf 120409073868947) (lf 137999044263958) (lf 120409073868947) (lf 120409073868947)) (lf 1695823) (lf 3252619) (lf 8265105209906579554348)) (node (node (lf 99517413499043) (lf 1103503968992739416) (lf 99517413499043) (lf 99517413499043)) (lf 52232641372183) (lf 3506547) (lf 864791190724673590))) (node (node (node (lf 10000375941) (lf 117656200593480) (lf 10000375941) (lf 10000375941)) (node (lf 434201) (lf 972865486348091414) (lf 434201) (lf 434201)) (lf 1843297) (lf 116557293273172)) (node (node (lf 12013707411) (lf 8456585316) (lf 12013707411) (lf 12013707411)) (node (lf 116561454579844) (lf 8781650087062056714310) (lf 116561454579844) (lf 116561454579844)) (lf 131957436235950) (lf 1008889886529028120)) (node (node (lf 88521223397517) (lf 1130522264061280282) (lf 88521223397517) (lf 88521223397517)) (lf 14966972619) (lf 3277079) (lf 7527091336166825705524)) (node (node (lf 58827831877675) (lf 127554087354400) (lf 58827831877675) (lf 58827831877675)) (lf 66526426882133) (lf 702645113813434392) (lf 981884782781349942))) (node (node (node (lf 106507) (lf 112157300392012) (lf 106507) (lf 106507)) (node (lf 1126004372998078618) (lf 999907975236206614) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1013431976714698912) (lf 9060679780)) (node (node (lf 117110136316053) (lf 16845668488) (lf 117110136316053) (lf 117110136316053)) (lf 44535120453701) (lf 2056439) (lf 918820092602056732)) (node (node (lf 4228112407) (lf 138004682539118) (lf 4228112407) (lf 4228112407)) (lf 1080987069898670284) (lf 3522875) (lf 918833287144243252)) (node (node (lf 909359) (lf 936857583271673926) (lf 909359) (lf 909359)) (lf 66526963769369) (lf 85770967646236) (lf 1008908578226700346))) (node (node (node (lf 7526974222789667537028) (lf 116556286427220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015844192430) (lf 7305766425083811184672) (lf 105015844192430) (lf 105015844192430)) (lf 9076870068535266394310) (lf 810731502521712664)) (node (node (lf 48930482233367) (lf 137999716286476) (lf 48930482233367) (lf 48930482233367)) (lf 44535388921869) (lf 8121147479) (lf 819749696892747820)) (node (node (lf 106113677861009) (lf 1130514569895690302) (lf 106113677861009) (lf 106113677861009)) (lf 48933972254741) (lf 3490133) (lf 1008905280631341108)) (node (node (lf 12550856883) (lf 1071933684510277644) (lf 12550856883) (lf 12550856883)) (lf 1558297154224209946) (lf 98965107179572) (lf 954868680830386240)))) (node (node (node (node (lf 1335435) (lf 1080969471202246720) (lf 1335435) (lf 1335435)) (node (lf 4362526773) (lf 8191075026037589147668) (lf 4362526773) (lf 4362526773)) (lf 1826911) (lf 105562176946240)) (node (node (lf 5436088337) (lf 119854821310554) (lf 5436088337) (lf 5436088337)) (node (lf 15235342531) (lf 8781623061066245931070) (lf 15235342531) (lf 15235342531)) (lf 925741) (lf 8265096191712208519192)) (node (node (lf 8043618171440365453450) (lf 138001460477974) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7449747535) (lf 3195149) (lf 981879283881033772)) (node (node (lf 94569074278532) (lf 909804099670196236) (lf 94569074278532) (lf 94569074278532)) (lf 122610110881991) (lf 3424633) (lf 963870381587365942))) (node (node (node (lf 13221666949) (lf 123153356161096) (lf 13221666949) (lf 13221666949)) (node (lf 991297) (lf 891817184522125334) (lf 991297) (lf 991297)) (lf 53332287299617) (lf 117656804851798)) (node (node (lf 29139004497941) (lf 126451891126374) (lf 29139004497941) (lf 29139004497941)) (node (lf 98530627489893313900199942) (lf 8781650092559614853200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211025) (lf 83570937643032)) (node (node (lf 121506840682637) (lf 1130507970812559392) (lf 121506840682637) (lf 121506840682637)) (lf 16040845519) (lf 3440925) (lf 837768493448773684)) (node (node (lf 783720904639398026) (lf 111061815590986) (lf 783720904639398026) (lf 783720904639398026)) (lf 53332287348761) (lf 83571943997464) (lf 1080963973644107830))) (node (node (node (lf 1155211) (lf 112158239965260) (lf 1155211) (lf 1155211)) (node (lf 35738356244535) (lf 972891874627551254) (lf 35738356244535) (lf 35738356244535)) (lf 15504007363) (lf 9329115242)) (node (node (lf 6641530511650192507012) (lf 138001997955142) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12101460473106039095364) (lf 2056419) (lf 1008892085552283676)) (node (node (lf 35736342732825) (lf 138002669289552) (lf 35736342732825) (lf 35736342732825)) (lf 5839167571) (lf 3227975) (lf 954862084163272756)) (node (node (lf 16040452267) (lf 936859782294929482) (lf 16040452267) (lf 16040452267)) (lf 123709622509721) (lf 94567328989228) (lf 102263037919290))) (node (node (node (lf 81605370723245044590002182) (lf 116556689244244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362592289) (lf 7969876233336327274528) (lf 4362592289) (lf 4362592289)) (lf 16108036326) (lf 819738702179123224)) (node (node (lf 119307280490633) (lf 1130522263121756172) (lf 119307280490633) (lf 119307280490633)) (lf 121510062301387) (lf 16577781943) (lf 8043618180232095678508)) (node (node (lf 1008894837687255184) (lf 1130534361105285182) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 117112149942421) (lf 3440987) (lf 1080962874132430900)) (node (node (lf 3557187605) (lf 7969714092754625363980) (lf 3557187605) (lf 3557187605)) (lf 122610245001371) (lf 954863185621057590) (lf 8265105220901695832128))))) (node (node (node (node (node (lf 548875) (lf 8265123235300205346880) (lf 548875) (lf 548875)) (node (lf 1098977826827436180) (lf 7969885229540465754124) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101305051) (lf 100064618692662)) (node (node (lf 1433739) (lf 117654858530902) (lf 1433739) (lf 1433739)) (node (lf 12953567392) (lf 8781541979780278698016) (lf 12953567392) (lf 12953567392)) (lf 7449960547) (lf 864774698452910104)) (node (node (lf 118757524668552) (lf 137999716352020) (lf 118757524668552) (lf 118757524668552)) (lf 121510062301325) (lf 2056413) (lf 864785694911365164)) (node (node (lf 12013838499) (lf 138004280164422) (lf 12013838499) (lf 12013838499)) (lf 9003002018649834406036) (lf 3408225) (lf 98964503085108))) (node (node (node (lf 7158066364012550996100) (lf 116555346772040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8120705079) (lf 8191291198819703324692) (lf 8120705079) (lf 8120705079)) (lf 123710025195735) (lf 9060679752)) (node (node (lf 10805715081) (lf 1080987063388242016) (lf 10805715081) (lf 10805715081)) (node (lf 46734412161093) (lf 8781623064364780814404) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929895) (lf 963853891194765336)) (node (node (lf 15944730714125) (lf 138004682096662) (lf 15944730714125) (lf 15944730714125)) (lf 7449731143) (lf 3211535) (lf 1080958476085919788)) (node (node (lf 127005875364007) (lf 882786899952435220) (lf 127005875364007) (lf 127005875364007)) (lf 1108007568621101266) (lf 3219847) (lf 918834386253217846))) (node (node (node (lf 1368199) (lf 1080990361923141704) (lf 1368199) (lf 1368199)) (node (lf 1414164371814629402) (lf 909834881834975254) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123710025113761) (lf 123154362826848)) (node (node (lf 117108257235091) (lf 8456700010) (lf 117108257235091) (lf 117108257235091)) (lf 118211393151171) (lf 16175136976) (lf 7527109337371195686940)) (node (node (lf 2214846491) (lf 1103500666699710496) (lf 2214846491) (lf 2214846491)) (lf 101553901283135817486237712) (lf 3277089) (lf 864790092555223092)) (node (node (lf 3020251149) (lf 130853024890990) (lf 3020251149) (lf 3020251149)) (lf 66526963769429) (lf 774704907143184412) (lf 864793390150582330))) (node (node (node (lf 80999653353768227677749252) (lf 981901274113589332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106115691405495) (lf 7674566195271317061658) (lf 106115691405495) (lf 106115691405495)) (lf 135805726957799) (lf 7527046284777389129752)) (node (node (lf 84022336846697872777953286) (lf 16443572360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 120410416455883) (lf 1728691) (lf 85769960898588)) (node (node (lf 87046200935750735069642768) (lf 1130514568553513002) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14295916739) (lf 3178833) (lf 963869284760207412)) (node (node (lf 1466419) (lf 130857454076014) (lf 1466419) (lf 1466419)) (lf 119311374647448) (lf 954862086109429812) (lf 105561169920064)))) (node (node (node (node (lf 1204357) (lf 1008911876358930496) (lf 1204357) (lf 1204357)) (node (lf 105015642841255) (lf 8781587004781436207116) (lf 105015642841255) (lf 105015642841255)) (lf 15101305045) (lf 963872583899070522)) (node (node (lf 1695919) (lf 117655798104150) (lf 1695919) (lf 1695919)) (node (lf 5033746499) (lf 8781623044573571514400) (lf 5033746499) (lf 5033746499)) (lf 13355938164155175485482) (lf 954846689523990552)) (node (node (lf 50031738724379) (lf 1130507970007253012) (lf 50031738724379) (lf 50031738724379)) (lf 990906280989769868) (lf 1720444884563640414) (lf 918828889097732140)) (node (node (lf 15235080355) (lf 1130522267685158992) (lf 15235080355) (lf 15235080355)) (lf 1761367) (lf 3457387) (lf 837769593363054646))) (node (node (node (lf 10000343173) (lf 1008923970718318664) (lf 10000343173) (lf 10000343173)) (node (lf 532533) (lf 882793492458504214) (lf 532533) (lf 532533)) (lf 123160269373646) (lf 116557293060180)) (node (node (lf 1543675923) (lf 123153759010912) (lf 1543675923) (lf 1543675923)) (node (lf 116561924366530) (lf 8191291226307494019142) (lf 116561924366530) (lf 116561924366530)) (lf 132507192058063) (lf 981868288764755992)) (node (node (lf 1279038238836817932) (lf 1130496975293464602) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14966989007) (lf 3162391) (lf 94566053920812)) (node (node (lf 1035927981531652230) (lf 118756383326230) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1777753) (lf 3408255) (lf 954863183272247350))) (node (node (node (lf 79174032212100) (lf 8456585288) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015911211163) (lf 1071964470836232214) (lf 105015911211163) (lf 105015911211163)) (lf 123709622460577) (lf 9060565092)) (node (node (lf 117108525703317) (lf 16845438998) (lf 117108525703317) (lf 117108525703317)) (lf 963883583311200390) (lf 2056437) (lf 8043645193033766928412)) (node (node (lf 2080595991) (lf 138000119136298) (lf 2080595991) (lf 2080595991)) (lf 132506252353741) (lf 3359035) (lf 98964100153396)) (node (node (lf 11611177100) (lf 972885280779075652) (lf 11611177100) (lf 11611177100)) (lf 66526426865689) (lf 963856091224653852) (lf 8265123232001670463546))) (node (node (node (lf 112711552835717) (lf 1008922873220038740) (lf 112711552835717) (lf 112711552835717)) (node (lf 105565935583414) (lf 8781541976481743814682) (lf 105565935583414) (lf 105565935583414)) (lf 127008828350631) (lf 7822230218754297856024)) (node (node (lf 18143619768341) (lf 137998104707084) (lf 18143619768341) (lf 18143619768341)) (lf 981897982089117834) (lf 2023543) (lf 810742498040643628)) (node (node (lf 106113677893777) (lf 1130534359763107882) (lf 106113677893777) (lf 106113677893777)) (lf 14430134419) (lf 3375445) (lf 981883683269722164)) (node (node (lf 12550840499) (lf 909804095509020684) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 1035926879402246196) (lf 918839885153534016)))) (node (node (node (node (lf 1335431) (lf 1080969471202197568) (lf 1335431) (lf 1335431)) (node (lf 135252212596902) (lf 7231844334202947633172) (lf 135252212596902) (lf 135252212596902)) (lf 14832803997) (lf 105562176782400)) (node (node (lf 139277) (lf 1008926171352268890) (lf 139277) (lf 139277)) (node (lf 15235326147) (lf 8781541985277836836906) (lf 15235326147) (lf 15235326147)) (lf 876589) (lf 918817893578801176)) (node (node (lf 837755303000948874) (lf 16845668374) (lf 837755303000948874) (lf 837755303000948874)) (lf 5436465227) (lf 3318163) (lf 963864886311043116)) (node (node (lf 99517413499013) (lf 138004280361054) (lf 99517413499013) (lf 99517413499013)) (lf 103367511432038939215151174) (lf 3252619) (lf 864791191127326774))) (node (node (node (lf 11074117765) (lf 1008926169741606984) (lf 11074117765) (lf 11074117765)) (node (lf 991285) (lf 1071944679626637334) (lf 991285) (lf 991285)) (lf 53332690018385) (lf 981902375571374166)) (node (node (lf 14161191059) (lf 131949449314404) (lf 14161191059) (lf 14161191059)) (node (lf 116561924366468) (lf 8781623067663315697738) (lf 116561924366468) (lf 116561924366468)) (lf 131957436039342) (lf 1008889887468552216)) (node (node (lf 86322065875085) (lf 1130525562596212762) (lf 86322065875085) (lf 86322065875085)) (lf 16040714443) (lf 3326231) (lf 819754094939258932)) (node (node (lf 102816082665643) (lf 11141415048) (lf 102816082665643) (lf 102816082665643)) (lf 48934106603545) (lf 810731504870522904) (lf 1008906380142968886))) (node (node (node (lf 221195) (lf 1080976068271964236) (lf 221195) (lf 221195)) (node (lf 1126004372998013082) (lf 1071965570347876374) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1013431976446263456) (lf 126452897874022)) (node (node (lf 99516339626117) (lf 16845684872) (lf 99516339626117) (lf 99516339626117)) (lf 48933166964805) (lf 2023651) (lf 954848890023739420)) (node (node (lf 6375596055) (lf 138000119152682) (lf 6375596055) (lf 6375596055)) (lf 1008921229322190992) (lf 3350935) (lf 918833288083767348)) (node (node (lf 7449468971) (lf 972886380290703430) (lf 7449468971) (lf 7449468971)) (lf 66526426767385) (lf 837764098019508268) (lf 102261695742010))) (node (node (node (lf 7527046280383705464964) (lf 1080980466318524500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581121) (lf 7674701306558673305632) (lf 1581121) (lf 1581121)) (lf 9076870068535266394278) (lf 810731502924365848)) (node (node (lf 2214797333) (lf 1130496974353940492) (lf 2214797333) (lf 2214797333)) (lf 42336231399437) (lf 8121147447) (lf 819749697295401004)) (node (node (lf 123708011454617) (lf 1130517868430622782) (lf 123708011454617) (lf 123708011454617)) (lf 1531272257522516036) (lf 3359063) (lf 1008905281033994292)) (node (node (lf 12282388643) (lf 8781343810401557757964) (lf 12282388643) (lf 12282388643)) (lf 1558295504352788506) (lf 98965107228724) (lf 954868681233039424)))) (node (node (node (node (lf 1597579) (lf 105561170198592) (lf 1597579) (lf 1597579)) (node (lf 450613) (lf 8191237155624174780436) (lf 450613) (lf 450613)) (lf 53332690034775) (lf 105562176995392)) (node (node (lf 663569) (lf 1080983764853407834) (lf 663569) (lf 663569)) (node (lf 14161633475) (lf 8781541999571487998020) (lf 14161633475) (lf 14161633475)) (lf 827469) (lf 954846691000483864)) (node (node (lf 981886983751221386) (lf 138001997414422) (lf 981886983751221386) (lf 981886983751221386)) (lf 5302214727) (lf 3244301) (lf 981879284820557868)) (node (node (lf 98967120789636) (lf 936825697434468364) (lf 98967120789636) (lf 98967120789636)) (lf 135804653084887) (lf 3449251) (lf 1008906378532159542))) (node (node (node (lf 13221798021) (lf 123153758814280) (lf 13221798021) (lf 13221798021)) (node (lf 8120705049) (lf 936853181466918934) (lf 8120705049) (lf 8120705049)) (lf 1585320401457315920) (lf 117656804900950)) (node (node (lf 46731190542357) (lf 1080990362460094566) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217785703672605851654) (lf 1044957173836922968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192074449) (lf 83571340296216)) (node (node (lf 990879889489084564) (lf 1103489671583268896) (lf 990879889489084564) (lf 990879889489084564)) (lf 1712209) (lf 3490077) (lf 837768493851426868)) (node (node (lf 837765199746654346) (lf 114360350474320) (lf 837765199746654346) (lf 837765199746654346)) (lf 66526426882121) (lf 954846692946640920) (lf 100063612059702))) (node (node (node (lf 1269899) (lf 112158642618444) (lf 1269899) (lf 1269899)) (node (lf 69823350956091) (lf 999913472794427414) (lf 69823350956091) (lf 69823350956091)) (lf 15504007331) (lf 131950456012912)) (node (node (lf 7822122132367603810436) (lf 138002266390602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1663051) (lf 2056403) (lf 85769021325340)) (node (node (lf 53328528777241) (lf 138003608813662) (lf 53328528777241) (lf 53328528777241)) (lf 6107603027) (lf 3260743) (lf 954862085102796852)) (node (node (lf 12819226791) (lf 972891877848842320) (lf 12819226791) (lf 12819226791)) (lf 123709622493337) (lf 819754097288069172) (lf 1080966172667363386))) (node (node (node (lf 1187979) (lf 981902373625217110) (lf 1187979) (lf 1187979)) (node (lf 532513) (lf 8191237162221244547104) (lf 532513) (lf 532513)) (lf 16108036326) (lf 7527136356769936703512)) (node (node (lf 119307817394313) (lf 1130525561656688652) (lf 119307817394313) (lf 119307817394313)) (lf 114912724082829) (lf 16577650871) (lf 837764095804915756)) (node (node (lf 1008911880453062808) (lf 1103496271069052996) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 121510599237781) (lf 3473755) (lf 98964100382772)) (node (node (lf 169328347856916) (lf 8191075021639542636556) (lf 169328347856916) (lf 169328347856916)) (lf 120410684874907) (lf 963870384875814966) (lf 963875880085143616))))) (node (node (node (node (node (lf 548883) (lf 981890278594658368) (lf 548883) (lf 548883)) (node (lf 134152566636692) (lf 8781541968785162420236) (lf 134152566636692) (lf 134152566636692)) (lf 14832853205) (lf 100064887128118)) (node (node (lf 1695883) (lf 1080981565830103126) (lf 1695883) (lf 1695883)) (node (lf 1581216) (lf 7969930276531855818784) (lf 1581216) (lf 1581216)) (lf 7449960523) (lf 8855301930079440338968)) (node (node (lf 118757994471560) (lf 134701315686420) (lf 118757994471560) (lf 118757994471560)) (lf 121509793800333) (lf 2007261) (lf 94564711465004)) (node (node (lf 15235063971) (lf 1130534361642156102) (lf 15235063971) (lf 15235063971)) (lf 9002984002601856041108) (lf 3440993) (lf 7084387493895012302902))) (node (node (node (lf 1409392645) (lf 116556286296136) (lf 1409392645) (lf 1409392645)) (node (lf 450585) (lf 8781587009179482718228) (lf 450585) (lf 450585)) (lf 123710025162959) (lf 112159246712908)) (node (node (lf 14026940553) (lf 123153356193888) (lf 14026940553) (lf 14026940553)) (node (lf 55531042054213) (lf 7674755370644922777670) (lf 55531042054213) (lf 55531042054213)) (lf 69826572574827) (lf 963853891597418520)) (node (node (lf 18143888187405) (lf 1130491477735243802) (lf 18143888187405) (lf 18143888187405)) (lf 7449862223) (lf 3244303) (lf 94566053871660)) (node (node (lf 819750800901554310) (lf 891794099207192596) (lf 819750800901554310) (lf 819750800901554310)) (lf 1108004270019068102) (lf 3416479) (lf 918834386655871030))) (node (node (node (lf 1630343) (lf 126452293746760) (lf 1630343) (lf 1630343)) (node (lf 1414164371814563866) (lf 936856480001851414) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709890961617) (lf 123154362876000)) (node (node (lf 99516339626131) (lf 131949852033136) (lf 99516339626131) (lf 99516339626131)) (lf 127007486173379) (lf 679987) (lf 8043618171436002656284)) (node (node (lf 2214846487) (lf 1130525562998865952) (lf 2214846487) (lf 2214846487)) (lf 101553901350691461298454544) (lf 3326241) (lf 954862082686779444)) (node (node (lf 11611226276) (lf 891820487486259268) (lf 11611226276) (lf 11611226276)) (lf 53332287332377) (lf 810733703893778460) (lf 864793391090106426))) (node (node (node (lf 81000833945388945089052676) (lf 1008922871475208276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115691405487) (lf 7969876230037792391194) (lf 106115691405487) (lf 106115691405487)) (lf 131407277777095) (lf 774702705502683160)) (node (node (lf 84023517438318590189256710) (lf 16846225544) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 120410282221763) (lf 9224480056518695862450) (lf 85770363551772)) (node (node (lf 87046201075363972919787536) (lf 1130517867088445482) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14295916691) (lf 3211601) (lf 8265123228703135580212)) (node (node (lf 3959857203) (lf 720652908340887564) (lf 3959857203) (lf 3959857203)) (lf 123159866687640) (lf 963869285364187188) (lf 918839883811356736)))) (node (node (node (node (lf 1335429) (lf 1008911876761583680) (lf 1335429) (lf 1335429)) (node (lf 104465887019174) (lf 8781623033578455236620) (lf 104465887019174) (lf 104465887019174)) (lf 15101305037) (lf 102263642062906)) (node (node (lf 927837190414745734) (lf 117656200757334) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 13356277955) (lf 127557845680216) (lf 13356277955) (lf 13356277955)) (lf 925803) (lf 963853888912949272)) (node (node (lf 120407060603027) (lf 1103503964429336596) (lf 120407060603027) (lf 120407060603027)) (lf 990904631520952460) (lf 1720444884563640382) (lf 954857685714108460)) (node (node (lf 12013887651) (lf 138004280246352) (lf 12013887651) (lf 12013887651)) (lf 52232775721031) (lf 3285391) (lf 7527136373262611120182))) (node (node (node (lf 11074084997) (lf 117654858416200) (lf 11074084997) (lf 11074084997)) (node (lf 4362510361) (lf 891800691847462934) (lf 4362510361) (lf 4362510361)) (lf 123160269340878) (lf 116557293109332)) (node (node (lf 1812127763) (lf 131948912394340) (lf 1812127763) (lf 1812127763)) (node (lf 954875284410613892) (lf 8781587036667273412678) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192058031) (lf 981868290106933272)) (node (node (lf 1279039888305586188) (lf 1130507970409906202) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 16040730831) (lf 3211543) (lf 94566456573996)) (node (node (lf 8486322024707295297670) (lf 122054918258710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287348821) (lf 3441023) (lf 954863184614424630))) (node (node (node (lf 83572078723204) (lf 131949851967560) (lf 83572078723204) (lf 83572078723204)) (node (lf 102816351084699) (lf 936857579513495574) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976714764496) (lf 9329000548)) (node (node (lf 99516071190661) (lf 137999045165082) (lf 99516071190661) (lf 99516071190661)) (lf 1035941177349128326) (lf 2007251) (lf 864776897073512476)) (node (node (lf 4228112411) (lf 138001461313598) (lf 4228112411) (lf 4228112411)) (lf 123709085556881) (lf 3391803) (lf 8265060178308352278580)) (node (node (lf 385067) (lf 999906878543347780) (lf 385067) (lf 385067)) (lf 66526963769417) (lf 85770967482396) (lf 981886981804605498))) (node (node (node (lf 112711552966797) (lf 116555346903124) (lf 112711552966797) (lf 112711552966797)) (node (lf 105565935583406) (lf 7969930273233320935450) (lf 105565935583406) (lf 105565935583406)) (lf 131407143297191) (lf 7896017195049270280216)) (node (node (lf 1677910037) (lf 1130488178260787212) (lf 1677910037) (lf 1677910037)) (lf 1679437) (lf 8523817079) (lf 6863008545114027376684)) (node (node (lf 123705863938193) (lf 1103489673596534846) (lf 123705863938193) (lf 123705863938193)) (lf 14698569923) (lf 3391829) (lf 1008905279289163828)) (node (node (lf 12148170915) (lf 936825693675896844) (lf 12148170915) (lf 12148170915)) (lf 1558297154224275530) (lf 98965107064884) (lf 7896161332227578953792)))) (node (node (node (node (lf 1597575) (lf 105561170149440) (lf 1597575) (lf 1597575)) (node (lf 135252682399910) (lf 7674566191972782178324) (lf 135252682399910) (lf 135252682399910)) (lf 14832738461) (lf 105560230330375)) (node (node (lf 5435957261) (lf 119853881786458) (lf 5435957261) (lf 5435957261)) (node (lf 13624729795) (lf 7969876249829001691198) (lf 13624729795) (lf 13624729795)) (lf 925797) (lf 918817894920978456)) (node (node (lf 981870491076804746) (lf 16845684758) (lf 981870491076804746) (lf 981870491076804746)) (lf 5436465223) (lf 3514795) (lf 963864886713696300)) (node (node (lf 810742502000967812) (lf 1130534363252768862) (lf 810742502000967812) (lf 810742502000967812)) (lf 122610110882003) (lf 3375481) (lf 864791192066850870))) (node (node (node (lf 13221601413) (lf 119855223881800) (lf 13221601413) (lf 13221601413)) (node (lf 8120606745) (lf 122056931524630) (lf 8120606745) (lf 8120606745)) (lf 53332690018337) (lf 1008923973335646294)) (node (node (lf 14161240211) (lf 131949851967588) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 8191327260602071187536) (lf 1630279) (lf 1630279)) (lf 131407076245678) (lf 1008889887871205400)) (node (node (lf 88521223348365) (lf 137999850668064) (lf 88521223348365) (lf 88521223348365)) (lf 14966972615) (lf 3375389) (lf 819754095341912116)) (node (node (lf 102815948431523) (lf 15570600072) (lf 102815948431523) (lf 102815948431523)) (lf 53332287348809) (lf 819738704125280280) (lf 100062672486454))) (node (node (node (lf 352267) (lf 112158239916108) (lf 352267) (lf 352267)) (node (lf 1126002723126591642) (lf 936859778536783894) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1013430876934635680) (lf 131950455947370)) (node (node (lf 117110136348821) (lf 138000118906922) (lf 117110136348821) (lf 117110136348821)) (lf 48933703852103) (lf 2023635) (lf 981870487788011548)) (node (node (lf 6375858207) (lf 138001461329982) (lf 6375858207) (lf 6375858207)) (lf 1080987069898670224) (lf 3547567) (lf 8265096207105371308084)) (node (node (lf 11745452199) (lf 999907978054975558) (lf 11745452199) (lf 11745452199)) (lf 123709622509781) (lf 981879286095626284) (lf 1080966172667314234))) (node (node (node (lf 385055) (lf 116556286476372) (lf 385055) (lf 385055)) (node (lf 532543) (lf 7305793446681575456800) (lf 532543) (lf 532543)) (lf 9076843046387410583718) (lf 810731503863889944)) (node (node (lf 88520954912905) (lf 1130507969470382092) (lf 88520954912905) (lf 88520954912905)) (lf 44535388872717) (lf 8523800663) (lf 819749698637578284)) (node (node (lf 123708011454609) (lf 1130525565012131902) (lf 123708011454609) (lf 123708011454609)) (lf 1531272257522515988) (lf 3359067) (lf 1035926877187637300)) (node (node (lf 12282388627) (lf 7305631306099873546252) (lf 12282388627) (lf 12282388627)) (lf 12765570287405265141786) (lf 864791193073483830) (lf 954868682575216704)))) (node (node (node (node (lf 1335443) (lf 105561572851776) (lf 1335443) (lf 1335443)) (node (lf 3691421721) (lf 7674737328758622568468) (lf 3691421721) (lf 3691421721)) (lf 69825498701915) (lf 116557292929096)) (node (node (lf 9731940489) (lf 119854821359706) (lf 9731940489) (lf 9731940489)) (node (lf 15235375299) (lf 8191291225207982391364) (lf 15235375299) (lf 15235375299)) (lf 827437) (lf 954846691940007960)) (node (node (lf 1286173) (lf 138002265882646) (lf 1286173) (lf 1286173)) (lf 6375989323) (lf 3293453) (lf 1008900881242652716)) (node (node (lf 810742502000967812) (lf 81372987441172) (lf 810742502000967812) (lf 810742502000967812)) (lf 135804250415303) (lf 3473785) (lf 100062269603894))) (node (node (node (lf 188423) (lf 7114358856) (lf 188423) (lf 188423)) (node (lf 991257) (lf 972881979022753814) (lf 991257) (lf 991257)) (lf 1585320401457315872) (lf 119855827943514)) (node (node (lf 46732801155093) (lf 126452293894246) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821732469624815622) (lf 1071984269159415896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175186152) (lf 774704904928591900)) (node (node (lf 990879889489084556) (lf 1130511269347491872) (lf 990879889489084556) (lf 990879889489084556)) (lf 53331750395977) (lf 3178785) (lf 7527136372163099492404)) (node (node (lf 837764100167843978) (lf 118758396985432) (lf 837764100167843978) (lf 837764100167843978)) (lf 48934106505241) (lf 963853892201398296) (lf 100064014712886))) (node (node (node (lf 1400971) (lf 8265105231896812109908) (lf 1400971) (lf 1400971)) (node (lf 69823350956087) (lf 1071971067906097174) (lf 69823350956087) (lf 69823350956087)) (lf 1892455) (lf 9060728952)) (node (node (lf 7822230218758660702340) (lf 138002669043792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 58829979623499) (lf 2056371) (lf 1080949679992897564)) (node (node (lf 53330676293661) (lf 138004682555502) (lf 53330676293661) (lf 53330676293661)) (lf 6107619411) (lf 3293511) (lf 8043744285419708792884)) (node (node (lf 16040452263) (lf 127557308579920) (lf 16040452263) (lf 16040452263)) (lf 123159866687700) (lf 864790093561856052) (lf 102262635315258))) (node (node (node (lf 1187975) (lf 981902374564741206) (lf 1187975) (lf 1187975)) (node (lf 12953567392) (lf 8781532972581023940640) (lf 12953567392) (lf 12953567392)) (lf 1908966) (lf 7896071238244798824472)) (node (node (lf 87971199090824) (lf 137998641578004) (lf 87971199090824) (lf 87971199090824)) (lf 112713566560397) (lf 206716307161176) (lf 7527136367765052981292)) (node (node (lf 1008911880453062800) (lf 1103503967650562116) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 119311307415701) (lf 3490139) (lf 98964503035956)) (node (node (lf 99517816152213) (lf 8781370831999322030092) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956933029675210) (lf 981884783385329718) (lf 963875880487796800))))) (node (node (node (node (node (lf 1106053) (lf 981890278997311552) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 7969930265536739541004) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 100064618807350)) (node (node (lf 1433735) (lf 117655798054998) (lf 1433735) (lf 1433735)) (node (lf 1597507) (lf 8191291205416773091360) (lf 1597507) (lf 1597507)) (lf 7181262891) (lf 864774699392434200)) (node (node (lf 972865490711117960) (lf 1130496974890811412) (lf 972865490711117960) (lf 972865490711117960)) (lf 990906280989769924) (lf 16779215068) (lf 94565114118188)) (node (node (lf 11476983971) (lf 1130517869235929162) (lf 11476983971) (lf 11476983971)) (lf 9003002017000365523092) (lf 3490145) (lf 7527109351664846848054))) (node (node (node (lf 4630618117) (lf 116556688949320) (lf 4630618117) (lf 4630618117)) (node (lf 991287) (lf 8191327227616722354196) (lf 991287) (lf 991287)) (lf 1008928926708973774) (lf 963886877550231636)) (node (node (lf 14027071633) (lf 1080987063388291168) (lf 14027071633) (lf 14027071633)) (node (lf 117111747289283) (lf 8781560015069509140550) (lf 117111747289283) (lf 117111747289283)) (lf 69826572574823) (lf 8265123213309972791320)) (node (node (lf 1279039888305635348) (lf 137999716401178) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 14027448523) (lf 3260687) (lf 94566456524844)) (node (node (lf 1035923583015338118) (lf 972858892500008980) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1108007568621101254) (lf 3359103) (lf 918834387998048310))) (node (node (node (lf 684626317392527492) (lf 131948912394312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1414162721943142426) (lf 972885277557686294) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123709890961569) (lf 123154362990688)) (node (node (lf 117110136283283) (lf 137998105640972) (lf 117110136283283) (lf 117110136283283)) (lf 127008023044291) (lf 1666396739890462770) (lf 837755299711893532)) (node (node (lf 4228128799) (lf 1130534359092019232) (lf 4228128799) (lf 4228128799)) (lf 132505178595533) (lf 3309873) (lf 1008905279020531764)) (node (node (lf 11611226252) (lf 909834885995774020) (lf 11611226252) (lf 11611226252)) (lf 66526426865737) (lf 819740903148535836) (lf 102261695512634))) (node (node (node (lf 81000834017446539126980612) (lf 1008922871877861460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115691372719) (lf 8781532969282489057306) (lf 106115691372719) (lf 106115691372719)) (lf 131407277777063) (lf 6715425574329711493144)) (node (node (lf 84023517546408279848181766) (lf 138004682309742) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 927853687049044106) (lf 2007253) (lf 7527082324569524437036)) (node (node (lf 106113677893785) (lf 1130525563669954602) (lf 106113677893785) (lf 106113677893785)) (lf 14698602707) (lf 3244369) (lf 981883681524891700)) (node (node (lf 3959873587) (lf 882782497342144524) (lf 3959873587) (lf 3959873587)) (lf 123159866671256) (lf 981883683873701940) (lf 918839884214009920)))) (node (node (node (node (lf 1597573) (lf 1008911877701107776) (lf 1597573) (lf 1597573)) (node (lf 1107989974220161190) (lf 891794094777614356) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101304989) (lf 954868683179196480)) (node (node (lf 1187857) (lf 117656200872022) (lf 1187857) (lf 1187857)) (node (lf 13624713411) (lf 999907980068241478) (lf 13624713411) (lf 13624713411)) (lf 876645) (lf 1008889885857742872)) (node (node (lf 120409073885339) (lf 1103512760522489876) (lf 120409073885339) (lf 120409073885339)) (lf 990906280989720716) (lf 1720444884563509310) (lf 954857686116761644)) (node (node (lf 15235113123) (lf 1130534362313244752) (lf 15235113123) (lf 15235113123)) (lf 48934106488855) (lf 3482023) (lf 8043645207327418089526))) (node (node (node (lf 13221568645) (lf 117655797940296) (lf 13221568645) (lf 13221568645)) (node (lf 8120705077) (lf 936836688792256534) (lf 8120705077) (lf 8120705077)) (lf 122610177982670) (lf 116557293224020)) (node (node (lf 10403094675) (lf 8053932132) (lf 10403094675) (lf 10403094675)) (node (lf 112163408068740) (lf 8781623065464292442182) (lf 112163408068740) (lf 112163408068740)) (lf 131957436235982) (lf 1008889886126374936)) (node (node (lf 88521223397525) (lf 1130514567479771162) (lf 88521223397525) (lf 88521223397525)) (lf 13893198023) (lf 3227927) (lf 7084369478396991160372)) (node (node (lf 1400875) (lf 891800696276959264) (lf 1400875) (lf 1400875)) (lf 48934106603593) (lf 3506559) (lf 8265105215404137693238))) (node (node (node (lf 83572548509830) (lf 8456699976) (lf 83572548509830) (lf 83572548509830)) (node (lf 1126004372998078634) (lf 972886377069330454) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1013431976714764448) (lf 131950455947364)) (node (node (lf 117108257235077) (lf 137999447818272) (lf 117108257235077) (lf 117108257235077)) (lf 1035945575395639430) (lf 2007219) (lf 864776897476165660)) (node (node (lf 6375596059) (lf 138002669273168) (lf 6375596059) (lf 6375596059)) (lf 132505178579089) (lf 3506491) (lf 918833286741590068)) (node (node (lf 516143) (lf 127556503273540) (lf 516143) (lf 516143)) (lf 53332287234073) (lf 85770967531548) (lf 1008908577824047162))) (node (node (node (lf 6346382602072256233604) (lf 1080980466318475348) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105565935550638) (lf 7231979448788838760480) (lf 105565935550638) (lf 105565935550638)) (lf 135805189808295) (lf 8264952076524132401176)) (node (node (lf 2214797335) (lf 1130491476795719692) (lf 2214797335) (lf 2214797335)) (lf 44535388921925) (lf 8121147495) (lf 7084369473998944649260)) (node (node (lf 123708011454621) (lf 1130512370872401982) (lf 123708011454621) (lf 123708011454621)) (lf 14698569875) (lf 3424597) (lf 1008905279691817012)) (node (node (lf 12148170899) (lf 972854491231731724) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275482) (lf 98965375500340) (lf 8265096213702441074752)))) (node (node (node (node (lf 1204363) (lf 105561572802624) (lf 1204363) (lf 1204363)) (node (lf 1107989974220161190) (lf 7969714097152671875092) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8265136760400524181660) (lf 105562176831552)) (node (node (lf 270353) (lf 1080983764853358682) (lf 270353) (lf 270353)) (node (lf 14161600707) (lf 7674737351848366751806) (lf 14161600707) (lf 14161600707)) (lf 925773) (lf 7896161310237346398232)) (node (node (lf 981886983818403978) (lf 138000118136854) (lf 981886983818403978) (lf 981886983818403978)) (lf 6376005711) (lf 3178765) (lf 981879283478380588)) (node (node (lf 98967590576290) (lf 882782501905924108) (lf 98967590576290) (lf 98967590576290)) (lf 119311441748167) (lf 3408249) (lf 954863182198407222))) (node (node (node (lf 11074183301) (lf 123152416637000) (lf 11074183301) (lf 11074183301)) (node (lf 532505) (lf 882809985133166614) (lf 532505) (lf 532505)) (lf 53332689952801) (lf 1008923970718318603)) (node (node (lf 1220629) (lf 8456700004) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 8781623070961850581072) (lf 56630687899719) (lf 56630687899719)) (lf 1974385) (lf 83570937593880)) (node (node (lf 121506840682645) (lf 1130496975696117792) (lf 121506840682645) (lf 121506840682645)) (lf 16040714439) (lf 3391773) (lf 819754096684089396)) (node (node (lf 6862972516324592599178) (lf 93469629546538) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526963769431) (lf 864774700399067160) (lf 100063612010550))) (node (node (node (lf 614411) (lf 1080976068272013388) (lf 614411) (lf 614411)) (node (lf 1564735) (lf 1071967769371164694) (lf 1564735) (lf 1564735)) (lf 7181492323) (lf 9060679786)) (node (node (lf 117110136283269) (lf 138001461084222) (lf 117110136283269) (lf 117110136283269)) (lf 48933703852101) (lf 2023603) (lf 1008892085149630492)) (node (node (lf 1318945) (lf 138002266636362) (lf 1318945) (lf 1318945)) (lf 1080987069898653840) (lf 3211591) (lf 954862083760619572)) (node (node (lf 12819226795) (lf 127556637491270) (lf 12819226795) (lf 12819226795)) (lf 119311441764505) (lf 94567328940076) (lf 102262635266106))) (node (node (node (lf 647215) (lf 116556689129556) (lf 647215) (lf 647215)) (node (lf 4362592289) (lf 7674728328156437577760) (lf 4362592289) (lf 4362592289)) (lf 9076870067985174806694) (lf 810731504266543128)) (node (node (lf 119307817394325) (lf 1130514566540247052) (lf 119307817394325) (lf 119307817394325)) (lf 114912724082885) (lf 16577781975) (lf 7084387488397454164012)) (node (node (lf 864779649611399312) (lf 138004280098878) (lf 864779649611399312) (lf 864779649611399312)) (lf 1531272257522401300) (lf 3391835) (lf 98963160858676)) (node (node (lf 12550824099) (lf 7674566187574735667212) (lf 12550824099) (lf 12550824099)) (lf 122610245066907) (lf 100064618414134) (lf 8043744292016778559552)))) (node (node (node (node (lf 1597587) (lf 963886874261880904) (lf 1597587) (lf 1597587)) (node (lf 8120623157) (lf 8781541973183208931348) (lf 8120623157) (lf 8120623157)) (lf 69825498701911) (lf 117656804573256)) (node (node (lf 10805715085) (lf 119855224127578) (lf 10805715085) (lf 10805715085)) (node (lf 8338874188302428700867) (lf 8781587035567761784900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 630829) (lf 8043744270026546003992)) (node (node (lf 18143888236565) (lf 138003205521430) (lf 18143888236565) (lf 18143888236565)) (lf 7449731147) (lf 3326221) (lf 1008900881645305900)) (node (node (lf 98967590576260) (lf 720657313366802452) (lf 98967590576260) (lf 98967590576260)) (lf 9076798002144061571270) (lf 3506553) (lf 100062672257078))) (node (node (node (lf 581639) (lf 8053882952) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 1071961172301299734) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401054597152) (lf 119855828107354)) (node (node (lf 46732801187861) (lf 131949449314410) (lf 46732801187861) (lf 46732801187861)) (lf 98531217821735768226848774) (lf 16175186128) (lf 810733701544968220)) (node (node (lf 990878240020267148) (lf 1130514567882424352) (lf 990878240020267148) (lf 990878240020267148)) (lf 62128917192777) (lf 3211553) (lf 864790091213045812)) (node (node (lf 837765199679471754) (lf 122056931868766) (lf 837765199679471754) (lf 837765199679471754)) (lf 66526426882073) (lf 83571944390680) (lf 8043645209526441345082))) (node (node (node (lf 1663115) (lf 963886875604074580) (lf 1663115) (lf 1663115)) (node (lf 69823216705591) (lf 1071975465952673814) (lf 69823216705591) (lf 69823216705591)) (lf 131407277777123) (lf 702645111464624152)) (node (node (lf 7822230220957683957892) (lf 138003205914712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 58829979639883) (lf 1859795) (lf 85769960849436)) (node (node (lf 53330676293657) (lf 1130507971483648042) (lf 53330676293657) (lf 53330676293657)) (lf 14430150867) (lf 3342663) (lf 8265105214304626065460)) (node (node (lf 16040583343) (lf 999917873659625560) (lf 16040583343) (lf 16040583343)) (lf 1008925627905638552) (lf 98965106786356) (lf 102263037968442))) (node (node (node (lf 1433745) (lf 981902374967394390) (lf 1433745) (lf 1433745)) (node (lf 1581246) (lf 7674737335355692335136) (lf 1581246) (lf 1581246)) (lf 16108036326) (lf 8265006119719660945432)) (node (node (lf 972865490711117960) (lf 1130488178797658132) (lf 972865490711117960) (lf 972865490711117960)) (lf 121509793849485) (lf 2056411) (lf 864785693166534700)) (node (node (lf 11208532131) (lf 1130514570432561222) (lf 11208532131) (lf 11208532131)) (lf 121510330671253) (lf 3539291) (lf 1080962874132480052)) (node (node (lf 134152566751396) (lf 7305793435686459179020) (lf 134152566751396) (lf 134152566751396)) (lf 9224371956933029675162) (lf 100064618643510) (lf 963875881427320896))))))
set_option maxRecDepth 524288 in
private def p16816 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2072597c7bd04b61e4a568c25d0f1526360b7828293070d2c25f494f89ea107c28741bd80b614040de801d1651252e02d84cb09fe1374268850104221cd44a4c201015e046a478c25704fd1c6e38882848e2b016c27f8501015e04cc08c471383ce097c1214711813e2cea2d4c5510aaa15fc1f745a78b52169c58d414f829e015459c894911a600b402584b781462cba0a7c4dd09a214040ef8271029e084a1f4cad11199053e28081df04da2ce40cf82570e2212c425a81a7096e0c441968339003a05fc5948b5b029e1404136828504e60fa45a5803d129623c44a781cd012a14a2388c28509a2136c236846716ae0ea41f489930e221c541c889828e232d5c4c988e509b613441d484a109fe2d6419687110e36108438947119326140c4c1898d0a1a0e441d58433089a1c425acc0a309660234261800915992d5e27f84430672130c2594901865a0232476c339085523a60158b30824702bc594411f82462404474811f11d92406092812111fd048e4808925024623ba5a2cb4511e12d5604988c6968b070c4a54b2d813601e22a5c5a90a95025e04b88ce9267168c28c492782de0a12489c5210b42145a483c503005200ac09f49038a4a01e2468c079057614942eac5930ab10a2e14583910581144628084dd09a22d520cec01d037d0126015804880ab06745a4819f03b6010c4a8850100aa23cc0e8805101262d141368271040e245c48189070a2223445ab4511807a01e446a8525014614442ea852f01c5241e27f8319064a25942218966920702a40568b291255175607480ed008e00ac483405583b6140402a8b2c8ba702b443d405592a206745a4819f03b6010c280826d04e2081c02a88f1118e028c0e945c3805a2b62294c52900f1015602a83e98086232c051891303a700b40254055838609cc02a8043007a249c0a581d3014e028c5ac831911b9074e04981c304e6074c02a850109fe0fa4046800900be17542e985d9021612242e188db02ce011a1f4c0ad029600f418880790a4a144429780e301d203b448183e906522d62481c047005600b44814927808623444668927014600b449948d189ba132c5948b3d025e002c00e816702d60804023819511a12d7602f8b4f864e02325a2c1db169d2cfe46c807890f721ec03c49118b2614ba46cc52f0b26149243dc52715d6038a0cec1db167e2d2c0bf803300b22d1402189510a0209b40468273050a2d440ce81c116b6069c48889330622010c26c84d110f611c4194804b119600f45ac487b808611a402588cb07d300f418884ff09b6134446c88d516b20c9c19583e911b60ea44708489072221ea5acc1d116b2237403c84b90a5314a42a3c1e10a27144c2a3493380962332488c04b1196052c466414f829e24cc0a98910829f052c0a7892096b7014c02a892a96b3026c46e419d82fe00cc26e84cb167608040ce4b579256052c48b4b3b80b204d459d452b8b4214aa5a5cb4b005223425a5c1db00b22d140e280430a0209b459f828500de059c02388d0967f140459f4b458a022d624a8c50112a22d2c02c8b4516ae076c0e28b59830e06fa5abcb4512a2140426e84d1038a075c5aac21304e12d165a288e696a7052c0714b5182622cf25a2cb4b006601045a2804a969f14045964b4d8082011a5a5c951169314040e38b4783962d0e02e81d716852d164a8850100f601fc5a081c703962d0e0c081be9683140403f8b3f84da027c1424b2f8a022cba59ec50109fe016c08b426b8a020a141354b3989ba134402182131671254659e819712a12cf626e84cb03fe080401b819902fe25720cfc50100ba067a198c05f0661067e0eb81ba832f065c006819e967700c40374b398a02021c1384b3780fe09c259ac0431667076c0bf81a4966301040264b2f80fe2cb6142826c8a1b13b42868abf957e13f2595c09d00952ca628084ff164f016c08d4b258a022c8e0ef826c831706240c584e48a2b14542cf4b2189ce141a58fc1e9042513be27784fc963b042c0934b1b89da143a58cc0c9162b13a458a4b1782ae0a1258ac1e904012c46588843c962715bc1ba4b118ada16942c14b0f89ce0d7c1eb841301960e0a586c4e703d603441004b0b86b60dd2584c4070a0d15be2cd856e960f15f42c4854e960b15ac2bac5a90ae92c0e2ba85a90b2915ce2d48572960314e42a4c59b0a9106de0eb81b695ff07540dc458588760d5e2cc859b0b090d461a8808106ad2bf61d78afb86b20dca57cc1830302095257bc25104aa01740c081d703712bd6206817895e7017c197829505d52bc627481fe84ab140412a4aef810205e24ebc2d513ad012602080a301ea0122576c55b15d716342984ae983d607fa198c33105d52b8e02080a715c52b9e206830a95cb134c26f83a295c703ec02443e987d2110c5684ae181ee0f9a56fc40d061d2b7603e817c95b714043ef4ad98082012a56bc5a10ac50e9e060819100450e861d384d507412b56281845495a711242834ad191b60fac4704acf87460e8427b8329008a0a341664acd80822b2e052804a8887110c195842a95930104052804885970ca41654ac789b61334562c4150a0d2b0e26d84cd158310342834abf8b2a203e2d485a68fff02d408a436586c60d9401147af88360d741f647998ffe1e641e687ae8fff0edc1dd879a8fc71ffc40783b50fc5) (q (ReplayFast.packedGroup 6 0xc4418e842f11c1046646a8715118e071c0e184870df503ee05580eb01c5012e0258258809b00ac02d850309fe140408c404b85ba1e1c3c6404781f62494495804701f6012c4a688d70146010c0e94047808e08fc02580fb09ba1344280827f042201340a68273023e24720a6c501124609d41048784809b077402184dd09a2140410882590356119c5ab8ad7009a047e4a48802809b0fac4c94047809603ec49288d50146010c26584dd09a209fc13a804d0052011c48b821101ea24c4100879504661cba026c0fb124a012c13a827f12c6140c27f88f3012601344b5848512ce110c25f8965061612e417887e8809b03ec021892500961ec40a68b5b09ba13440ee846d12c225fc01f80790a4a164c297804d001a08440d2404d924a23540518043008e245c07488fe809703ec4928043009a235c4b8895f037625e424486c3014a012c015802d0052241c0e28b45023e1af2361c04d12e203ec492895f037625e42448939050612fc4b984b904f620620ddc1dd03760cb425984bb12ed06ee492895f130e0ce44ba83eb090e2242026c28301f62494021804d11b624fc37c812180522caa026c28301f6010c0dd86c5009a0294090823f0d86012a1f4c17f033104860528283124a010c4b5893704f20fa449b8503027a0484479448589fe0fac3e2404d81f60a0c0dd89250d8a121411f86c30d8e010c025850309fe0204217842b08aa0f640264485897e25ac49b896504f212e424288188d8f1f2c3c4823f128a09e43df46c581f60a0c0dd892500860774365832d096612ec4b4823f15961b0e28184ff0a0200ac0148907005e047c18686c50d8e0b7436146cb81f60a0c0dd89250086261c04083390d960fa6014804a837724941f481bb03ba0ce44c384b309762392236c33708d903ee49480fb12a91f0e0178ac88f4f076425a40fb92ae03ec4ae827f09ba13443e147878f0e096c3d342738a0208fc13947c3841e09d447347bf89fe14043df87c307d612244ca48e7890a2ce2404c03d12291f1628488088243048424286ce8f1702740148ad88377140447388d5119e122411f8ada81f7255c3e2805d03b214040dd81bf0302072c3c5809f0026023419c80fa8f17255c3e2805d03b214040dd81bf0302072c009878b0672023404e88d28f170a0c28184ff11a60274046832d08a2256449a878b12b5200e13a87848f1f028c5a646f992c6140447b46cb8a0614040e3813d0d9608fc37c83eb128a252c47d46f989fe14043df86f904f2070c47746cb89fe23cc49b8967024209e41f586ca87d313fc28088d5119e0fa411f878e8f8b1374268850112a608fc107827f04ea1e1411387c481f7256c1f580fa8f9b0c4c59647cb8a06114427f893712ce25943c5c27907d610dc4014273891209ca3c4c3eb0f9a1f2a3c3c4ff0a021e2c3c482dd0f0d244e4898066925f082448a492b925e24ac243804e912325d449c850309fe11444b9843711211f2e4ca850308a2263c27f8501047e1f343e58437128d0c6e188831b08da25ba5a5c4b9068524864908922888311041d249218912245a0cec05b033a046a0aac15102aa24823c7c2790f7d03ee07d827f04b309643c747cd89fe140411f85090f992336466816485d3017c17448d980f223640724b3b89fe0bae02f82ea930f07744c384b288db07742364adb84f21f0a4c3c4b508ce130a4bfc98712fe25841898adb1301261e15a831b062a258c56d89869667128c425497992a225e2597c563068523de47b81c71297070c4a54b25869e023256dc32d09b2134402e860503b212cc25a84bb08e92b5e49083eb123923fe49888fe925b10dc49645218a4201e24a5c279047e1bda3d8c1cd039e257a12ec1810395096627f85010f62096412e87cc8f1f13fc280878f1012097c3df446d88da12d24a4c20912e124c6104895e8f6313fc28087b104b61e22139c2730f85157e2a9855e9227244c03c492d80f20d1456b8520924b017430248ff815a038a302c5010c0915362d2854c919b24442a0467983b609b2027c8cd0cf2013c47488fe8cf3013c47f867901ea233233cc11709ba1344494828504222c9402a40fb89ba1344107404f809e19e41158233124a03ec142881a81f703ec4664925816e140c26584db070621d440d80bf0dc6059c09d4679816e13742658201009e140c26d87810cf20e0c49887590e6b0f1c3a446798f021e0c27684ff0ed2045c26e84d1075619e41088257157e2c6a33cc41d08421dbc1ec87608c0b061c0ea81be8b37166c05c80bd0da5166e34d80bf0cc1013e05b859b009e08c411986b8809f17b433980f3119a2494051804e8b37132c26e82008503055c140451589a2136c1d44119801600a40a08118822f045c13988f1167107fe28a857082470d5c21e4117822e252430184cb09ba166c39a81ff0402048c59989288b37252411987ba822f2524302859b0f2613fc280892d12960a04118867902ce045a4a4cb2f099613fc26e8501167624b402d894915b52cee280826b04e2076c49484cb09ba048c5948b51040200740058b4903292cbe26584dd03fe2b6e113821b0f010fbe1f785ab0aef16942bb459b847208843dd45998b3616622b6c5a50ad92b460f2824284e709cc2808b2f15a22b6a59cc50116711bee28086fb0e5a096c3804b398f862cbe597825904be) (ReplayFast.packedGroup 6 0x23ce00a8007056123be022835f074923ae022804113be26b41c789d481e723ac07980ef133923ae02089a901da267a469c4ff011201f446948e786f6141a188c04500862a3a05ec50f062216ba05cc0b9017923760f8821691b7101428348d9882a036a46bc043163d234e58483529197010c02089b2919311a43cc4891810201fc25a43f787ee2c9a429c18b034901ce039806e8263027c098806e8b9305d41a684508b8b124424788528a6304f429880af164d16c637c808c82db0d340b687e8817b16c42dd80bf0b6502e605c85c5017a172205cc0bb0172178a404c5010a0d200e1af87ff89f613923f4c40f08a11f8e27684fc87db10741f647cd80da071a3e5c3db0b411f1608a80f581ea0a123e1c7c313da0bbc4f347c385e20bcc52247bf80be016400d80090f7d0c2e20a830a8f7f0ac418647b188160f542c3464d88be13922ecc05900ba071a2ebc05900ba071c2eb85d9093a19322ebc48f0926175a0c7c355061506360c6818f09c91ebe3d783b7083615dc2c1843c8f3305fc0d34795815a1c523c7c78f086610e453d478f954210dc53c478d849601e23c4c01f0df60d9406d45a78b4e16522b8c3670ae11e1e02283a08f0b00dc06e472f80ba075c0464715807a2362381c03b00451bee22c84f909c91be603481c68def051459f80e68deb098c0f880ea8283105403681408ddf05cc14246ed86b20eb41ba45ad86b216b2365c359075a107c58883748b5b0eb44a783750ade16b2363c0c9022d1b1606881168d87102c28346bd8816046a30ac3670359181605780788b4b095c4a745a38812141a159c36102350aae155800f0565168620283610361164e0f5825487eb10841fa459184b609122c7c4ff0a0d155603685548b1b07ac08b458b89f60ea22c4c1e90af9161e1af81b08afb13ec1084571821e06b21f8c41d07e115a61ad8561962615e22acc3c306ea0dcc05b82a10aab05041878157067610fa0b6c16d0119154e06a81d28aa3032c0d84543817e04aa29ac2470a9614d22a0c1e5048d04a60ae812885030a0421e43f386b60fca1f5c059013e02320d5c4070355018e0b083eb00c500d601a80708a770ba4175828f15bd14de49985568a57009401e8091012603ec28bc52b0a2d024e092806280cf024c179802700cd14c62078140805300a4038452f87ee02a2293c08100fe12ca292c3670806108c0aa4523832e06640f68116812b025401382f500cd148626785068a3313a4283450388222c82265c4130a0d131e14c829709c9121e09b8506890b1034183432986520532236c337029910ee0f48af088030c5c16543ff881e141a039cac500e5038606d80e101622bc21fec28905710fae499853e874f0a4c158424183ca09021c4c32906a50e1e01082ae870b0b2c597438385120aea1c0c1df01190c76016878e8637029c0bc429385260a4427243038606141a188c27508750b9e0538352842b00b45a6420d841a135c10a42df819a0e9a16ec41515e90b3e2808af681f7051407d406780a2019a15ec03f05790aee01f82ba80c7014403142b9807e0ae2160c03f05810afe01f82be81cb00f407240e7807a039a071c03d01c501960288064859b169429b42cb8b421482145c5550aa109d62c4858684e716242be42618b1215c212cc5890a75094e2c7858a84a3163c2b0424f8aa615a211fc591098d0816056803d16a5080e02e8afe836f01740db4201808a0b2a039c05900e5074e2748202834b010c0d241bf80be0b9a0d4c0430351069e02181a6837b01740df41b980ba06e20ddc50104a106c62738382835b13fc1ff41ab89fe10020aac4ff07f9053602282cc80e30164038406f80b201ba090c4e70711047e27383848237139c1c0411989ce0e1a08bc4e90401045627482048227140412940eb8a02093a054c05b0ffd025e02d811480f3016c0894057808a0b3a026c4e915d1012e014809d1699011e26e84d10a02011c084827f0422045c02588db12e224744a4804104ea1e14026892512c606c403c8121038d01364ab804b808e042426e84d10422045c02d84ff0a02015c0268b51167a046c08e812f003a0044025891911ae23d4485803d0146024c0128097124a257c24481c312f2018c0ee846d0636146c04681ad12de164c19c845d0ab20a2c4ba40978096255203cc5010dde1bb412d86f48097011c13f804d16a22cf4097810909ba1344108811704b20b7c16e8079124a1ec404b811909fe140402d811b0016047c104804a812f24940e380570a0223f4475891704ea009404981c301d61c0c37b8261122501e6023810909ba1344108811704fe096416f804d023213fc280805b023602a40058b3d16a2015c28184db101224bc0e7804b06160c342218ae30f8605541d180e902d2053407185310b1a149c03c8093012e23e20a6c91f012f09d43cc87e2809b011c0268096823f140c566830a809b011c026804100b6140c27f8501167a046c0578b2b0281025e13f805b11ae073c04b860511a5046602b8b3d025e04745a884ff11962d5446388c9039e00f40a880250232018c28c85a30a461f3403c88dd063a110c47041198382070c0de88d481d7249401f8615123611b44904097812e232c467815104f2046446480ab01d6232c01e805709fe2cf408e81610a82150c2c9858d0a5e149c07280790716))) (q (ReplayFast.packedGroup 6 0x1f062458778821f043c0368b4704fd199e00980870379164610c86068a97254c2ee448b80da043c245854b04ba06f40eb827f0b1f1524125c22b0495122e203848a8a97017c172810f00da101c27f81af0212043412e81bd0b1e075c0e58037007623ec1a5827f0a0e152c33385908a97152c4ab87830e761d244b187768ccf123c33385410a9e09d44b586db0aa9199e3e0822f0fad152e47d833b0282055c423896d0a82152c3338554908f1f7c3e887dd0cce13b427e8357087d164624789590efa1db448584ed0b21043e203810f09172b1c0d6425f84be21c222bc4570952122a2f4c48f0bd1133612d87d68907120c28540ff81fe1332130c2610b3e1f8a420c841108d1e3619d84be8b1f06f40438022899b101c0d684cd0b1d195e126822f0c97123c4594543891e1234442425f845e1fc2095c21304dd03ce06f8023008203cc4b340ff81fe04aa10bc22f0cad03fe4b880ff1296238c27f840712c20b8c4b9805f12921e3449d8507099e132410b825f091e21942f48543017e18b22f4c48d1169097e2e684c504be150c05f85e88a8724344848509121d097e3ed87b910e6097c05f8908898b22c424a88c081ff0b8c172805f01fe192c0da8111080e250a07fc4ff080e141c0da811112e20b8c172805f0696113407f807d00d225bc01140ff80be150c0218907098a03fc05f890492e325c43bc8973869601e400e81bd03b212fa4b8c40705c60b9402f8111036a200c4a1c54300460d34034894292df0d3c4a1496d915208bc406496b914a08bc40549699142125445346f7807a1bda2a5c54b0b01259e07e85b292cb08cc43848b3891a22ca485c3c1078620fa36dc3c10786123c41f466787820f0c424424d891e093230bc3ab07860eb448545cf844e199a2e6c6db092a1b8221bc15b0d0103fe2e6848f0b9d02e602080ff017210da309c613091e185a125c7f1091e1fca095c24b0256252c0e581810335258e12d82a512d925860c381d50379257e24a881092bb219424a86da9297002c03c494980fe06f400e807891c702bc06f481387820f0c1d6882e886703f41f0424d891a204a125c12b080e0b8c17284ff00be0444126824b036a141c21985430046250c052834f0902238a4a1c30f0076072a432c48d0c8b123c36e44338992001c02180df042e200c2198043120a02fc2e8821f0b8d10ce317821f0bf104ae20382e305ca018417e82fb00d601a4219812a8c87123424788a28257017c27f85070a6a150c321812b10ca123c433412b821214d40d7812b0c8a02fc24786d68c8b02340ea8605120904ae36c812b0fa1190e3b6848f0edd150e0d9808c8a6b190c24786448867018421985430a92017c3c68109035e09fc29a862d097e07640de8013011914d63e486d30fe6079429a81288f1b075c3c68011011918b6246848f10dd18ae43985e9892a21b22a4c757091e1d622a1c05f022206d401184c58c5a123c3154437942e288421b8a268867018408484330bd200740088111015e06f439781d904fe05f41b884c50a86123424784bf0db9150e36d8495097e1b82262c0bf0a8614e42a4856f06ea13140fd45e981be17a2095c0bf03ca14d40954917845e19422f4c4ff0a0e245c2f480788cab08bc408464f917e125445745e980be17a2325c64b091a123c327464b8c96125432a493b83b212ca48bc78d04fd17a60da802302fa245c1b8893b131110ce27f85e9003a04440de81d912850dc61d58949086610e43c78371143125264a58a9d086a29da2f4c9490bd2250a2c8c95712b213f42cb854d12b6123c39c85910ef9256e39d85910f0525663bd848f0f01255e3a0848f0e7d25562ee85f112a7088c2ed4943897e1de239bc7e304461cda49dc943086e26422f4c78d0bd209fc0be45e983b2017c28385e9127525361e083c30e9524ee49d843712f9252602f894900f206cc2f4c5e90119252e1b88a23086a28523bcc94b0eee12343bc494b892a123c3bf45e98bd20a942ef494992f6141a401c5e9091e17b2298c40f0a6101ce28080728f63139c4014093804a024a1fac35d07e916863d885a09227009448948fb882a23ea2b8c4090ae103ee01e80fa8a23021c00a84ff01120bac0218511008d251601d82ae927f043c49cc1ad09c6095249bc16f0fd106a60bf81a8926b0834303485789c6084a15ec2890579171601b80de892f171442b8497092a214242bc5c5115a126c42b45c5891a1712498c40b036121164208b331089210625384a510810fde4ee89d713c102d627d8212813b02d41fb4029813a00a2497c40312570d840d6492988b6008a491c4ed157e142a490c28d040112c6232846c8407061c10144af895e022c258463587660ee41df88688c5318d431483b70c4d18d61e183b10c692476208811892370d6c1b9491987f2025a48bc045099a139c26483a907b91116222850680c7024403145a1808a0e8404485a108552456404807892270494048806492171e1c31c45878826161a156c015000e102c15649078022001c06f83db01b107fe0ff84fc9207138c26b83a8855b1034156455b81e205140b242f393b20bcc4cd40e58ab6175457589030002039226fc4df09a60e9247fc4e9158923f600182c091f701b4187479582961e5247cc4070a3123de0228041134a0b444d140f3808203ca47ac4110a31) (q (ReplayFast.packedGroup 6 0x4242d881c5038e01fc13485c500c20bf417d817d06e2255c1458129091e1afa145c5390b321cdc4ac41f783ee07c44aa806b804601ac0e342838ede1e0c3c087590d821d0427683c30f0204240e38061025214e42cc84fc84b3101c171850100be141c37c84cf038a071c075806b04ca0234129c013033509360ae81590d5d091e27b8476848310442738808842f10dc36641e38456206a0d9c15d0cc1067621e835709f904f630c821f0be903fe4018613042e123c48b406981fe2bcc0f1841500da01a40ce8241164e04fc09e8157048e05a407b83a1036618b416d886710c6217c3d7887483672bcc036841504822c9c09f813d048e03dc1d0816902ce1de40d9806d082a0904593813f016e17a4246848f049a190c2a187d504b616b2123c7850395090600e801f037a022c17541b380da193c0d982410a6205a42b7424185b6094c40c41b380da06cc0b78530836701b416d8259048206cc03683c309660fcc11a81670d75090646084b3114d06ce24a88a0835f08f433b419d81fe01a40f181b30b1e03fc0f1806d00d206bc0d9819d04820a0c03682db0a9e1554123428385b601b40d7819d0a92123c45284c5116d09162478814848301b40d7819d05b60904122890b09660be2120c06d035e0674247877a835f105432b834b08a2022c0b481bd001a007459380dd027d06760ce81b300da0b6c0d7824104a708bc40e84b31019090600a8252835f06cc40d889d035e0b6c46187dd1152096c1f68b07048106760d9806d082a0b6c3a0830f0f02195c1fa808b033906ce03684150916072c1758b47003e0a0c0b38785164e04fa034c1e301fe01a40d9857708ae15a414541b38aee115c0d9862d002a142c03682db07e2123c24688a3096622d22bbc64b08ad0fce1ad806d082a050409e80b702120dd458283f28adf08d4117868288af193c119828a802b005422b455986d2008a17bc1b305ed1556259848f046a08bc20a880b0d020d2c0b484508a9f123c11788168a83123c43844c586b610741f685790aee15bc2c186db0a81091e247863d048d0bde26282f7091600541754549891e22622a0c43d06ea055c05b814087eb0fd409e450b882a017c0b785c9169e1fa2262c05f06660bac00a828f164a23ea22bc08905d50c3e3b4830f0eb10a2e0d9806d0a92200c122828b091e1de43be877b09da115c17b44b386b610541f685790aee15bc2c1855888af0b6c25083330cae1db41f6841d04e616bc285428b900606cc3bb828b05ee1de21fac169047708ec339430f8f021e0c20a876f110a0f0c1f68561054215dc05b85830aa90bde036841500be12fc24582f7061d0a2e03682db066612cc32b887311090916486876883c703fc26281af05b6078c122828b07ea0fc21cfc4f7073d0fd6247848d10de1b7422b87d487e3123c2468896851703fc26281e3048a0a2c2e68245035e0b6c3ed810b0a82153c13983f30c550a2e07f84c503c6091412cc90f1135091612c848f12ca0964247828b048a08cc36f424585b606bc24780bf08ae091416d87d90fae15844c187ce8517199c44c8247845e08d440282470d5109660d782db051615ec3e488770da6042c2a0854f04b209cc1fa83f110be219c206834b08a211340ab83d90b36049a2bdc28b048a06bc16d857b0dc61b9425f834b0db21ee448283ec8af70b6c05f84570fbe1f4c25f848b06960bdc17587d10f8e007c007841d054a037c50d445782160fcc58385408517199c44e8253845e08d440386ab048f09fc142817109161cba122c33303b221920f1c4c501fe25840d782db0a92220c24787390ece1afc3be810b07e615ec2bf82530516115c12282470e261dd412b81e30e6613e410748838e761da43608883021615fc145895b048a23c44ab48838e761da4360810b07e521960de802105d520de1e183c71075206611788068f730f0c1e388368aeb029c1aa44c580d203fc57982db098915a6117824c898b15a420685011586141c26784c90ef21314246864b0c5a219405f848f0aea22d444b864586b61b822bac3ab07620e7c2a144c58c562b0c2ba864f12ba2b0c05f890f098a0d6c24a86450dc309841ba464587560ec41cf88828aeb226c37088bf06b619141ba856b0aea0fcc084822f043e06ec40c82630f7119161d583b1073e22222b4c779128618b4321848d0c8a02fc325848f078622d42b48896928718ac4b4894312921b5437289070dc5252605f84950c9e22542b088b09287230444d86e1117e15861f6835b0786158249dc3c10ad315a41f6490f892a2252486c48f0ecd242e247877c90e70a943a4422d903a08b435d46e18dc202fc4394843894a12a44214069891601a2484c3b7079a207a1f6c35b07d9241e1ad83ed0786241658187e291670dac27248858ed21dbc3c0878306b60f0c1f68b0506e50ac601d82b0836b22144544069836a03fc175800f033601a2442c41d113901a607f82eb002a06cc02f806903951f0604d83848f4f123c4054657869614ea17cc48f0ed90a760d9850100be122c175801505360a741478657061e141417c84bf098609fc12484e508c61e9a187cb25061d195e245805f00d301a4046448b868e043e19984be81ff03fc245810f0cae1f020b6c1d702da1cba32bc657110a08ac4af4885845620623edc7db092a1f4a423c3c306ed) (ReplayFast.packedGroup 6 0xa5441183bb10bd1586430869d077a20922a7c691075e1a8a2a4c743046e19d20f1c1e30f01015e14680568a8b12ac25f45418a8217c22a1c081085d15062c886188a7313dc272853188b224a2279c2a7023112ce01d82af0042066224cc24f0a89122e241848a89270da437d448b8e4a124c4574483893a123c3954433893a10cc38043ef89ea0d7421083ef0a1d03ae075848d0926123c3914437883a107c34f43f585260aba1f6c3ab06e90f161d183a5066a10aa1b9c1dd10a50dc61e78824866708f433d432f8d3608dc3f9432786d21392187c2a315f90bf60b3828485ef0bdc12f42fb87860f1c1e5868e85ef0f141e4883885b721ac1e6882685631ecc1e087a0853b0a743a5877107821d6a14ec29d129a0c3a14ec747078e1d52139c7a9078e1e6a12fc6b30d220f0434e418f80b2017c03d8085031d08b6020810483f308b4409890903f1095610f85b4848308b440981830d3a18d4430422d84aa0904116425590ba21a41dd882084830ec41e3882a847f0104081422d90720ebc44041f990c20ed441241bb83761dac20d87628377107c20e875c837306e433783bf0ebd06e61e883b70cd9060e1e883b7079a1a320b6c16d077e0f4c415416d8d1e0eec350413f80b6016409f4169843a16fa095c03d0ba504a613188dc82270cb41aa40eb81d6126424a8720822313b427987bc81d722b424e8728817304bc04b406b901e1692034c421083a220200ac0150026090429840158026139c20288088027004c00a886d0a92127438740158172004c29c80690a8204440358013002a0ccc1758021003e04a413281d901d6044c267812b012d04a60dc86f502510056088801500be12fc193834f011a099413f406b85ee0a740354129843e123c3d540b9891e02e2087c5850fc502e6009825f00d304a4009c3f5002605b408880730306043c03981bb06e20d6c03981f9046a02e403482fc817301cc0fc82fd081a114422683ab0fc6165c2b68373045e02e40b48682821f05b4088843700e6043c17441f98d821fa449b81c982d208ec3a041bb8ed2227436a89371031060e3c186e50fd224dc0b4822c82db004c088854905b6153c0b68371120e228424e871e82db1c6424e889482630f04152837282571404562406980e624dc2454013822207e4039801300d101ce193856e80d30bec206845104b2005402f82eb0a76003c04f8073026201bc267825502da06ea009c1f907ea0444034801305d20c9c1718491091e060c3f4823502d21a4a034c1f90256004e1a58069002623ec036828f056207220fcc1110a92150c19784b305b6123c2b481f909261c720fcc35b09da0fb420e856104e607e42d78483047d15a624987168aab089c3994433891e10ca2a4c11104b210dc17442f785ee1f3221bc01300d21f321fac549086e04442aa811d07ea02fc2a782fd091615dc24e82db0ad115de450889505b624ec41e456f86960ba22aac4370a9215541fa45698e321c7c49d87068aab0dc432a822f093a1c022a7c8b1093a1cb22a4c111023a004c298452189361dda285c49b10b510de285811d022214e40098437091615242a1448b8916148221bc437023a14e400984b28a9302fc24782db09261c5c38e893b0e09150e24784930e4d10de2858539023a004c24784368a730444298c25905d11486175800f081a195c2e4806e87e310341f8450b823a04ac009832e873f0eac1cf445788ae124c24e886c88af1c34247870e861f0f343a2420389f2084a088c30f02220fec22b820306e322bc24e872a8407142c101849d06e1080e2858407045e127410187008a17142c10f87b48a17101c11782031021115e0888457096513161a584508967123c249872488af04441fd8457091e124c10f86f088af123c088830f07f6101c1018437845e10ce24986fe87f70cbc1fac6eb07e712743bb43f186961132101c6f504c6202410184c911b90cbe247832e86e3087c379435785461d22197c4930dd10c3e08882ff85f60bf617e849d09361c2a17ec721093e214217dc491091e124c38442f9806601c2141c283115d0b8e248848f10a909be050807084b30c9c087411185c604441378259091e126c42c828b043e1e92171c26f04b20b8c14587b5043e22ba171c26f04b2044424888550516087c3d1428b84c609fa137c25902220a2c137429587620f1c416428b891e0a2c24d87e68517123c117828389362162137c259022209bc408822f115d09be13784910fc909be117849110a909a628081f10df50966088812b04971ddc24d875083ef0a5419781be8307123c24886d082571244247874e8223101c034893f002502e636682a50d91004e034801300d714040e3848b05fe141c17584cf003e025c12a401380d2101c171805f04b204ac009824b00be01a417184071272096409583fb00d6001c022808711c6071c17d8535022203ac137858b0c2e02e2088c4070a02148205ccadd008210cc05c406b80be01a4171840712720444172806a82570d2c40484cf099203ac0c18043010e04aa0c1c0f30b61004e203806904b224e414180130253123c3ab406b8b6201ac0e281c703060bec07580f383be12fa009c069080e24e412c828305f2101c034825912720444172805f0252004c0038add01e504a6034805f05ca0b8c2038939022209640fb80eb0506)))) (q (q (ReplayFast.packedGroup 6 0x16fc06c83ab011210b429a8043008203f40ab865d047e10f42c0880f129e095c104893481b3022421685350082036408180dd0c7216fc1dc80ec81bb010408180dd0b7a0f4407640dd8082040c1db80ed04aa23aa06cc0dd01b218ec2f98089085a048c475853501be095411a865c81bf0dc42028089085a0d840d6853500fa010c02080110196041403c817d0252197410f822881bb036431d85f3016e022421681230a6a010c0208011000e153c31880df01ba1bb42b68583020a055c0b3812f026e186c21e8371035a0864271821304510366044842d0a6a036420f88ea81b3004400380d901ba037c2f280410c7208bc1cd861081b3048c06c8371027a179431c8633016e010c020822f043e08d430885fb0b7a083409480cb020a095c30585cb02ae2c6c58e82cd0b5504f606c8371011210b447540d9811210b409e88eb06c2179431c80d90b9615442b040d986c2179420281ad0022001c08e816901b104f61b08089085a10140d685350022001c20f85e5027a047406c863902d308bc10e8610827b0d8420f85cb0aa2095411a823e824704f40b48535075a0edc1e182230bba184430784fb09ee048a111c535027a0eb41db8223045e1792111c16904462b7429a813d075a0f441e183ab0022001c11680d90b4216ea111c535027a0eb41e883c302d2135421582230c1e2c3c2db442b8a6a0f441db83ab0c5215442de42238a6a04f41d683d1078613ec11185f9161e16d21d6c5f102d2186429a813d075601041d68add0a9618e41dc81050b7d0eb609e84d50b220eac29a83ad077215442df413d808610ac02280890bb60e2c2168a8f02d204f42ed85410c4613e415b86528bb704f42c8442b827a10ac2c8c1690c3217c431c854b89f61642215c13d0a6a0e2c11f413d82d210ac2ee85db0a6a04f4308841f0c3504f627d813c885708bc2ed853502d2152c27d842b0bc9176e0b480430bce08bc11185db041a178c2f945e78086177410f85f5041a186c2f1c2570b31158611a85bc8aa3104c2a8421d8bc215820b4c169046608722f0c0410022171c13180790bbf059c06580fc85030a0427e45c780860832140c59f04ea0a022b0c21f0bf505a629a81690bca17cc20f8089085a010c02089be89df095c104820d0bb5087610e85f08857107c2f943718a6a158420f841d0c6509562e0841f0b7908760b4821c847f197420f8638843b14d4044842d043908a62fd841f0c11087602280410cba18e4311841f0436181c27c8653056e2752104c043041228d20b4c4c90a22022427d8169045217c4303821d0b7e0f5c3c388db085508a60b484f709f608a4091c5350082087c11a86010b6a0f5c082878702ae106409185f6845314d402085eb04520f5c3c38419020a055c2ef8123879a048c27742298bb608a42d941698a6a0104008800706e205a42f885e3078608fc2d980dd01d908fe0208011000e19da0b4c37102d208fc27d80410b8e041412a45c789f6010400880070cea095211fc23502d30dc427d86070b8e08fc0b445c78082004400380df01ba0e6e0b3810486e313ec1b885f10c0e18bc10e85bf073603dc142439b843a16fc021804101fa059c2e880bf13410dc61cd84f709f613242e385db0a6a17ac2f983ab0082004400382290b66177c277859f04ea19ec06f80fd02ae10f41b8841d0bc2179c20389150c2919ee11482fd0b65171e29a83ab09ee13ec10f82350c0216d42fb84ef0b2e167c2b6827505fa17e40208011000e037c2e380fd017e055c423843f054223da33bc1050ceb040c0b380de8cdb010c27084d3042519a607e80d107b9199e09b85188c8f13e446b43ad871618a431783ad0c8d0c3658a819a812701b418640918122024a211c40308450ace20282b28cc313fc4c2895115e6011a32bc0210f11195601e887a81cb00f4072464980a61e52321c4e907fd19063d2849b0f6918f605389008b4f0f6c498415d82ba10f22ccc5a70fc515e611e82330cd505360a683a285ef07d42cc42b184da083a139c273056105ae2bc816b050901a603482f7112514ee03e808906a50c9e27d8326896b14ec11c84b48c6b08ac3a9462d84661cf2315c17f0169185e0f486fa8847108c30a414f829e231a284c4f71165070e0e18a9486570cac21641c395421424551414f833e053c0e188d481db269c07689aa835f08cc0d745e983be09c22e9c1d70379173659d80468b9304642d2c4e3022d09ce13983cd0b49171605a857d0b63076c0d344b5846608f4334433583be12d20a6c335029916be0f487fe88db237c47f4329865211b426045a58f2e1e6c1e187a08af3130c2bc84bc8b3713e40fa84e483070a342c2416d830605b22ccc4fb1165163e06280228b0b07b40f7802283eb07cc0fa43b38086021c1d9457f912212fa2bdc367079115e6196835283eb07d4011457786560d4a0eec1dd034d15be2b7868b07a220822b7c3cb07861a3a1b8c33d087d0bde20f887c84bf0bdc12f837110d115863248641083618ea2a7c631075a18ea16dc54f106e0b6a158c2b10f59153e4278879078222aa21bc4370d4e108435045498d5a106c352453b8a9208ac1188686816302c405984e4861b105418643c9881205521d9c26d04190996132808c866315842a783c9076620ba170cae70a760b841984569878e0f4c34b4295891e) (q (ReplayFast.packedGroup 6 0x1a444f40c38186033c01141c986421582001c0990005070e07884ee83670264265409b8632026a0d6c31507f9056e01683e882ab1044279414f9692053a0a0c3d7062104d609a85ca8037006c32b412789d216ba08dc3bf0661043e1468297023104264148835083e20ca01ac09f006903be0a280ef02c902ee26a885680db01b417d82d505a62722036c401138a0b5c4e8404f809e056c0af86ce809f06cc341401383c61de43bb810900261dbc3c0804f0ec21e0c20f810e809f004c3b7878100da013c3c180bb09da13f42cf827509361d44087841d0ed20d9c20381550a0e0b9426483a9162e10fc19d84c3096212fa086c4bd065a130a036c0130ede046c0368761083e1e0a036c11b0832004c3b785ed0bde04243c1841d0ed20d9c2bd8409035a15c43bb83f30dd60a0c3ac849b0ea201b43e682e5021a072c006803700761d240ec81bd02820a940eb816707ce070a08dc11b021304243a4411b8f02043e3c180130ede13b408782570501043e2cc87828213004c3b783cd0f0102ee20c80bb0f021d24009876f0f060f3449184a10f1a043a05dc777092a1dfa00ac40f07a1004e3bc824b0f02095419a83f1075604240e481090e82095400a875107e2004c3b083d9047500563608783024e04243a08255002a1cec12d80bb0eb209843b4810b07de1d841ea835f089a2b3c08d4261925e18143e5823a8177098436082ed0e92095415182a10ed20c3c1bb87610176149433981f707b20e82130c2610f050a863a482a30f06098448d4127881a092a084c78304aa042429083f10ea104261d582550fc6165c166856d05421b04290875100260cd43b0815702e60f54339875901762c2c09387690212108a150c25502de109200ac501002a088c3ac401584aa00543c182550fc6165c2b683570ea210341a5830715860a840aa891b0ed10d5e1ab8afb12361d84292876880271e0c12a840d0696129c3ac84a900260c1c150826115f512a63608783094e1d6412a833506961cec25f84a1027a143405d825b0ce605cc3a044a7809e139c560404f8d82140427f8b3d009e1cec0858768884b092c19ac40d0989095612a834b0495095625f87810832128412a83ab066909562508781083210943b082550f061d6439a8922884b12843c08419094e0cd6491878284ab102c22a84c309ce10941af811b097e095427b84650881095619a82550a0d129e3c083bb0e91078e0f1823304721d02252c4a5117612a445f44a5894a129c45c44a3917a231425188c28ad305a40668b14865b0cb413f8285014e0e021dfc3bf077615a21dfc5df077e0f2c40f45df8d160ec434641fb8822046a0f2c1e503f50016108821303b600122eec12f0875176e58a843b019a0fa20c1c04503050bc64e482f1138d17363e18a428ab3003400e80da815f02cc2ac4097815e025a2e5c09f006300c403845c580d222aa2dbc4c909a2141a005c01d001606622d5c02d16610aa6154891c8433086421d41a187b2134c0d0843b0b560da416383a48b57164c01b802d0205164e01180c10619134e0f480b488030bec4e943838326035c0e940b9815e02e20d3c4e109a6083a0c5c099080103961db83c30fd900160c581a680070c540a280f105aa0e3c07280030009039607882d5028a0e3c07242eb862a0b441c141bf85d606fc20381ac88df11ac23784e4862f052418b42b9813a0e6a072c0e505710ff616883fc8b2306340de45818a66157c15f456f95da039a2b0c391057d154625c87c0862f0c5c496454f828e073c165454d85261c0a220c44107510f4e231864c85f7272c16889da84bf097c2b782fb07a60f3434c454b95e22c542a4c03701b515063328517893e1a4a266c49b0cc50e762668814872f0e741cb84e489eb13a40bf819a89df05141c780e689970c5421c82d50689001638a80e5000a0ae2244c44905cd04fe06a8413027d0dd61ac83b106e9121626b84e108e1113e2478658887b26dc24489c284bb017402d8592821b01b4086802304ba1f3221bc78b038d10ae24786b8880b077c31e43d182de113a19cc339097d041e0b38106875b10dc2a486b48747139c265439b88ee0e1c10584e48313076c59a81a503122bc21c3c1db10a50dee058802286e300341c342f785ee008a188c35f09f60e92141c4e709fe236a12ac5cd051e011a121c413023108fe1a58484845b076c0d241d983b206f2114c01b055d088e2058b20836f06340db401f8016007a0f3c1e70485087e18c83231401007e00f82ae83ab05140ea421d828a03bc0eac8cd01c5061e0c381d50349065e0cb83e9043307a401b8116841308d437341698b0a008c0608116827b0d641d886e0825f07a431585c48253035458a40fb89c6135c1d140ed89d2185a06fc1710509037627f88f881b30b8c141409b81362d2a065c9130a2e03ea05ec4051255022602085de810f02f404380d9011210b429a82330be6107c06e85f30756032a06ec04309dd032e20f8598817b021c11985e4810f18e406c808701d20f92043c0d9011210b40918535010e010c2df80dd016e037c32e85f1017a181c106821304ae138c0f8894f0b5a183413685ab0c5e17842a680cb06f606b456885d1021618fa05ec65d09ea02dc1d58041062203b4317837d0c46082405e82d1139903b632e82090b59037e11f853481bb) (ReplayFast.packedGroup 6 0x1ec1ae8461012a03a40528081050213d41e88a41145a0b5c21c814901322944105836f085d009e0288063075600b43c5817f034a16ac56c807f0f3213e4020807b06ba118404a8025011e0a0427a803d00ee2a0c53a831909720b5c17a802706860e140a5856502a229844998a7100ca082c08e805b020101de01e805100c60eac016878b02fe06942d58ad900fe1e6427c804100f60d742308095004a03a410380a5011e0a0427a8145087202a403b840115360efc50f8027016209ec10e855b015a14fc29e8a6b12660b2c0c58065062605945584077805a2b64047802500c610e40a2803d00a20c64165853d04f6156a031c025005a2b642d580a5011e0a043c58063007a024404d80cb01f2280c5408aaf00a2051413d83cd063201dc29440cb805a05fc18681a48153051402880ab0196195418c83fc81370244031802d15b216ac0bf81a5040e0294140878b14022aa453f80f9143a01dc2954091805a2b6403f8799008216ac03d817f034a0d7427a878b0502023c052820709f21184012809500c60244186803d01d203e44c58ab7150a281c18780b1064609ec0a280510596014c37b853d14da0e440b08ab5023a2464297829e812b13d40bf83e903360aec1764091804a00b456c807f0f3216ac0bf81a508ba023c140878b012a024416882eb0aba17542898567061a03e450689f904f612e404d849f03c1024618a8090812b05fc01681a50b560a0456c808f00fe1e6422e802500c60c54020807b06ba118427c80e9040e020427a805100ea02a407c8095127a284c055865502a2054c5378a7b04160e6c1ca836f0a85025618a803d028a1bdc165865507160e4429e80ab012a286a054c315007a03a4103804107a229e40a286f705960e4429e8aa1012b10b4218827b01dd02460318025005a2b6403f8799008216ac03d817f034a0d7423084f901d2081c047828109ea066c18681e9163203e402d8a7914ca0514029407585d6155c49983e903820252031c041005a2b6403f87990b5601ec0bf81a506ba009403a8063007e00b456c807f0f3211840bf81a509f20294047807b050216ac3c584f5123e27bc52f8a591462014419184b902020c3c13d80910416025c1498309049e291c16882850fc102461c98a3d032a051c0e0852880eb01d403bc1c102b501d6012802d15b2029404782810b561e2c5278a53145a27a452680f90972283c048827b0a8e1472012c02d0b5605fc0d2820705021e2c012815b038201d407381d1140a2abc541852b01f2287a03ac025005a2b6403f8799008216ac03d817f034a056c052878b01e205fc27a81cd0382249403b807506ba118427c845d01d2081c0cd82cd03d22c641b784e5015207445568a9b05ae06b2078c02501cf0744529409782fe00b40d28ad900fe1e6427c82810b5613d4105829b0201019e1d5807b03e20dbc27282f706ca07e42a18452804b056c020802d15b201fc3cc85ab00f605fc0d2835d08ba0a0421b8925004a07440e78067012e018c54540978f1616ac140802d15b202940bf81a5040e0704073807f0f32118427c807b09ea010418680f901622a6413d820b053615341bd83091546025c13182d10fc1039e55b8a89141603e42958a2480cf01dc03a80e9040e0e3c07385330abe0b041438569033500960e8802480c703e418640258b5610dc49281c100ee01d4140878b039e009452f802d15b201fc3cc80410b5601ec0bf81a506ba118427c845d014a023c140878b09ea29744f88a3f05aa082c1cd8101061e0a6c143829114ae093c07880671495009607480f9146627c45088025024a09ec03141cd839a074454941ad835a02b410283350a5a2a6c5028933012906b65358a67035a27ca0e4c153072215bc0e4412b828a0544539405380a604aa14dc05f09ca0a6c187440187de0ff40018aa305ea28321feca9b05ea28121f7ca7d05ea27f204bcaa305de2aca02dc05b06de025a0a5c03d00a6052c17d40298052071a085c10b07dd0fce12e826c843b09ec10e42bd955a0af454f43d189f60e9426f84db09c60bda1e6c4b915510c9e14483b885ef0c9c17b43bf928e1984001898e835b0e3c0d643b9807e0c8c468439389f20e4a1d4c0c3023d0e4e0f4821082cb047448c4099949a294c5168a39013209dc0a38345093205921bdc961038d0dbe27f84e506db0dbc1b6802286f30de43db82390f210de6113822110290dde016819a81db0a6c07642bb924a071a127c7c30b9a27ac17a8a5481e3146c28f85d5049e0aec1a08a4f087228b2071c14501e2038a1b3c6350fd50cd619a80e286bb13e40bf8471033611642b44313862a0c641898aa686af09e451d838f152d0d1618c84b906890cd61c78580835b06b429b8094866309fc142817107010cb63b984210ebd0c4620e841b1061069656c807f03490c3e020802b06f50bee18c855085db07a458a84e506f20e9a166c03b02fe066c021805d030e07a458a854d018e0e9a151c38b02da20e41dc869085431294251429782da1a8c41783cf11010a0605185c28453002411441e782160d6c2d481e684c30d7c35e422b902a08ac3bd425b847218b212ac34b0985092e3d3880c8247048c477404f809e203436c81590d61076626b84cf09ba138c2c8418d89c2135c26e84e3031a25840ec847284770d742108392819f))) (q (q (ReplayFast.packedGroup 6 0x1e00383d081c7001c1b740d3800e0db2065c0070751030e0038330807f001c01f40bd800e030a05dc007080902be003810c815b001c0d040ab800e164a054c007015d02960038530813b001c29c409b800e2d7204cc0070a99025e0038380812b001c2cd4091800e05a2046c00704c902260038584810f001c0fa401b800e006a040c0070e5d01f600383ea80ef001c16f4075800e0232011c007004501ae003836480cf123c424404980920a12031c22f002501461518296808b001c069858e80870bc44cb40418cce0a1200ac40d0a3100465708284800f014403e80450082001c31180150a6a0044142804301220cfc19e865b0c4a12fc2088415080e0b74476862f11e6174403683dd01ee026c47b8117017e17c2021c0070022014414281570a0a005429a8623067614ec46984110c7e18bc1ad83c1087e160c2b681310ca10056003862300a201140208011055a0a14223844900d9004604b88ca800f08f402880430022001c033806300d616e42dd809504660f1c106866d0b66170412b8b150132166406d83e308320052035c0510dde018e033806307ba01dc04e406380ce089c0318233008a010c2e384d30176162c12b85f3053a10642cc406780ce01ac03a85bd012a08cc33680990b6501d603a8087044e034458a85fa80eb0f5c03a85a080cf019c035c40b0102025411985b3012e10ea033c06b0a6a0edc278838b00a201040088087044e022458680d100f203f458a8157033a106420d806680d714d41db84f10086025427e820d0b2a01ac2e040a381aa154c27181b0812f144428c8096813b010402189bc8137011448140998a22010c05d8126812b089c04a4097800e094a04ac607047a16d2048c043008226ea047c137050902061ed8051008205cc082403d81aa00f203ac0d10245019e05e85fc80cb03542d2824280a3184c11c861300ce01d407f86130a2201f40228043008202ec33681270c8e0ecc2c682390c4618e432982b700a20f8c2df80d502ee17440ac89ae80a3184c07f88d700ea0ecc11c865d0c8e194c31180430176144433681270c720adc2c680b709d6083412b81e9075613a4586805101ee18bc032856b101e15cc287823b088a106431f840308a101d607f86130a22010c03a80bb0cda049c32383b3010208e402280410c4616fc31c8653077a0adc4e940818086191c05d85110cda049c0228041161a08e431186390ca618bc15b83af13a501de03b83c70776189a03bc61f0762187203ac6130472184c033c2210c0d01961ac83ec80c717fc247860280a301f402086c702fa19a4082403f807e1b1427180d1022a018c028811880c700fc20882fe80a300ec291403f8bae1b140f784e3007e034408a8b0d0326008c0aa8051021e104c13f8115050a05c417c8053038d014627386c509c6137426b84e10bae034408a805100c607bc01f8193097a138c0118155092d018e06f80d1022a139c36284e309ba135c27085d700a207bc01f8193004605542e1827f01fa1014261849680b7138426b84dd09c611d41b9848480a3120423e828504fe05c4028839a80ab120423a405383ae0762028c4ab070100fe0f686c4807b104c090402d83760cb43b2402781460a12012c055008d0006016817f09ea2b640d285ab00fe1e6400084f900f601041bb81e9072615a425b84c6800300b456c80a50102261c000400385020a12000c17f005a069456c807f0f3213e422e85ab01d20294047808100f60a043c584f500820d742308025012a018c1d583d1000200fc01e82d5062a000c01380531456279c25c805103660c5c2b18a490a9e10bc51b820b06dd014e16a82eb00ea17544f2856708720d12013c9f100ea292a001c31505aa081c001838f03920afc2ea8567004e0d041a283ee804f0eac218802713f601d43c7403d89f211740748207011e00f45178a7713ee2a244a0838f05120b4c028832303920ee43248a870256298c1cd8067013900f603d83ab07a213e422e80e9040e023c0408053007a009c56a806700b60e3c0e185330abe019419188fd0ded019654f82d30579016e22e8a5d13da291402882d3064e051c0a18a3b057228a201ec3ab08a600f41c68321105618dc16986f71489014e1038431086a009c01eca5b157228241c7832300a21bda013c3ab00790006020802d02fe13d40d28ad900f6018c1d5807f0f3216ac1ae83d10f1613e42308095014a0204140800114fe009c2188435155600f621382b303f1009e0168ad9014a0004556828114fe2604020807f0f3216ac03d817f034a0d740318a4d09ea0eac1e8846101d2081c0478081004e0c9418f8aab154a025c54b842f04f20fe40ea80ad14d1009e020802d15b201fc3cc85ab00f605fc0d2835d00c602940008a4d050229fc0a2878b1402014401e802508c213e40748207011e13d437b82cb0caa014c29e80ab14d2058c2ad8a1d023a0d5c105805a800301040168ad900fe1e642d5807b02fe06941ae80630f1613e42308095004a081c052808f0502009c4f489f5140a27fc01e81450872087c16b83450ace158c48882cb0002038a013c041005a2b6403f87990b5601ec0bf81a506ba018c3c584f908c2025401280a5004e290416b82f514a6019402884b905f612fc3104065804e018c1d5802d0f1605fc0d285ab15b201fc3cc84f90082) (ReplayFast.packedGroup 6 0x14a02bc00b000600ec03289270482014e46f85188017000c01d8413081e0f7c005403b82ce032407e400b8006103c20a816b0076000c20a8053162a045c10284d709c211f4033806d0976002c23b8285058a1222029c08f000500ee001808f0229009e26d83630076140c157400b897607c2001c003007e002c01381d0806b040c142400b8006002c205803500a62bc201ac03500ba000c005807300ae00ec20584b30a4601bc0354073801600d4001840b0b921c6c13f814f044501ae14181b280a7137428c40438086089c11286b88017002c57884dd0006140c01a82fe804313a4473400b800600fc1f2805111be140c01a84b30016000c01f83e500a5002e001803f07ca014446f8503006a00844a2847d006a000c01f83e50566002c06b81fd07d20784142827f00fe02e4167827080bb00d407540518162014202bc03b06fa148a01ac02b006a015c142847d0205015e0018057006a13a423d805c80af00d4001803f00ae0a140bc80a70afd015e01a81930322000c01f847b01ea014c02b807307ee01ac1a8407380a212bc55e81c90375014e01f805280d71044153818f0295014e159805301622782029c05101f210a455d4035800600d402f805300d60a0c142827f04b201cc0ba8097097d01ae274848100bb23943614053806a000c0c8819300be052c147806b007e03d415981fb05d22bbc142403583260644001803f09d200d42ec828504fe01ac08180530816088c404817509ba174c0a3811701be08fa029c07f15de05e403e80a7038e2d2425f805307a500d602e8191000613a404a86c3050a09fc26e8b49022e016401a80df854e047204ac1930322000c07a8481012a037c58a858d022e063402d81c700b2060a06fc8e5032606440fe80df02d20abc27c828d07ee019a06fc37f054e063c08e409586a22484180811301bd01760c8800309d2017420586c3050a09fc40484db16922d042e986bd028e112c183405d8326064400180f50016017402c806b03f605da02ec48111ca002c0fe80c70326064427481c700ba01ac04a8187138103d600180e7807e0f9206fc2a7031e121406f40b182da073a005c5a5023d000e00581090006002c07a811b01ce10ec13f822d137900ae0e2827f00a62bc2005c003024602c400584c3005502c6142800301ea046c46f84e90379002e274802b00060a1407a80b10236237c13f81bd097e077c0058b150177163413840b181ea0a14001802b09d206440c9811b08fa237c28c81d9097e118c22f80b101b609fc2c680ba83b32b4c0538aef05ba0d4a0decad3063503d600183e2817713a403385d303b2071c05d806d80da119425f40bb860609ba001c02b000606f407a828504fe2c542c685d7017617a426040bb817612f20dec00303ea0a120a2c3e91381040e2ec81448007040c00187c4820713a4081843b15e2138c26e84d70dde09fc0fc83dd070e26f2081c6ef07ba040c37783dd03f2237c015827f050a05c42748037137a05fc59a81db0b62098c0de846704160662106c5d90102025c105c1c7028e0c0c25f420780060422100c20104f9010e02187a483cf1b8c43a87dd03ce2272102cb3504fd01fe03f81788403022c59b8354805712041008115040a03841f1811b00562782102c201022a03d41008115090208140b980f703f22a32102c1050dde0f72100c2010246080408d83e309022782100c481050a0a040fac17303f20f744f041f1840211da0f0c1e9040504260248114816313a405840f981f20424188883a83b30aac28c8305038d072642281c883ab10f44dc41d3829e09fa01cc039007604520e8c215169a035c08a415986fa0a9c0ac41cf839e0f3c1da86a2839f1acc1de8880839b23a42d5811482cb138422c816481632c540ce84f901610726421884c838715d4142408b811609c20e0c46b042506ee420884a836f1fc41d887fa83670d2c17083f0812b1bec0528094834306841138640835b068411382390f2501be388806f069a11520d2c3c3087d05660ac81168343123c1bc419f8cd60f0c337419b87ce0e920acc4e302b10636267818c8147104c05140538492014a056c4f7015902ae055819a833b07a42a54195833e06da0afc04f091e057c12682170495057e366865f02be1b5a0c5c0d50b0d05f640687f30dda1ff20bbc135050905a6274838307e9059622d80de82c709740f5858d018e03a2041c08307e50586591847682bb0d54184415b81a216942d3415983da0474154808882ab2c2c1ba887e80b7133c02d41538112011408b415195e2045c005c00b0a91039e0f680e6828f051c0e240e989ce03a2050c0a105f1052e04480df823a045a046c0df0119036e05880da8227149c08940e581ca1fe41d887ee82931244009414785f2071a017c02f0205051625e84c3017609fa0a1c41f02b904c61a7834700e904ae2808014804300840078198805b0eb411a802c824f08f41198670824b139c27f836109c9006e007801a823b035c08e4123863a0a12090c559000d04760638022823307a458a807715e103fe1b4809c80cf03fc033883e81ff089c07f410f84fe0a1459b8178821b13fc201851882030f5413040ff8f3e123c3ce40f982121074210882a81e3136c28c40ef807601aa031c48f00c503a61af809c8087010c17982ef05ea2662073c55903a5)) (q (ReplayFast.packedGroup 6 0x14c248881080a70034029405584720cca029c063000e126c24787e680770edc33e400d88760684003c00700a610ec01d82330e9e003402e40538076000c02c400d838a072c142827f00a605c4006403b807610ec009c48f0466004a028c2330e9900ee0018233093600ea005c48f0025001e377800b00b610ec02a800700a1017624f86e880b707140e5828504fe05d4006c26300e200342e94007846a001a02cc2330aa9002e00581cb050a1bbc09a811500b1002e0058233044e1cc424d873280b308cc11e85ce80af096c1b34055800e126c24e820880a70a1413f8aef013e0202028c6e9093e1d3a003c541000e1332026c14108d202d2025c35f07ae032a024c86702861b4a022c23901c9010e11981b88083098c2e9403f92c2174c107403d8af20f2c119819e8077089c3984039847a08e4341848d0d0900ce11c823d0d11002e00183790472002a018c0c503d213a40c88045013203b4049402b84721a02013c04b038d008e122881a8043035c074401f8c96193a00ec0d305ca06ac1e4813306560c2a008c39d116d003e17188ae8017126c24e86fc800f127428b400580d21714067841b111d000e1038005124e000c003800502522c640058005000e13a458a84870509001e002800702de263413580050c86001e0018005000e1374363811701aa002e1f38026800f00140038519050a09fc09b8139038e075c05d4007800a0a140b3800309d2001c08b84e309ae002c1f385a30789002e28182fe800f0104002c00509ba045c26884db0006001c005800f050a09fc01a8b4902ea110423e8465130600c2005c011000b001c001800b162a08643778285003a13ec0f484e9002a007c0ce836b08820174002401f82d2040200ec00b0876000c27d81e9032e084a005c00709d2002c377827f050a05d400e820d15a600ec045401d800e0a140ba84e91582007417c827f03121bbc00184b30202054427184d703d611040ca827103ee077c0de81d50085007600384e9158200ac17f400b8016081424089c0801712044da40078016001c27f8003003a00442ec828504fe00d45a4809f04ce11f401c807505921452008c4dd0022045a00ec00f000d002e00384dd022e13fc26884db0006002c01f828515c20f12008c71b03a5003e24088e48017001c280810e800f001c001800b08762c5410c800f032200442ec80350a06007423e4011801610ec0078191000e000c27d81e904322c542748065074e00440548005003b07a4274849309f602ac02e8048801f000c0058219001e10ea008c05900be01ec042815c801f0fa4269400b8016175c057847d0006001c005827f01ba0a142eb825702ae007415a8065058e062400781150b1a045c0338271011212b40eb8193097e2bcc19d802103aa007c46180110f75007e08884fd08ae16742cf825104ea0b6421f82a51141003e001800700160a140328ae1001e07f401b80dd017209fc0c4801d059213dc12b84e900722b9400f80db03022be40618af3137a008613982db044e0754008c1b503cd003e14280dd15e200e407d400b803a0194011800b00a20452005c47f001606a44e0400b88fe175c0018af109c6135c0f68021001e033404880670586070c008800a8047001c2eb801d00060b241638023022a163408b84e303de008404480330902019c01e82c705920c24005839900f206fa011c003003a019401181fd006e0b1c274804d032201dc054805b04be11bc4de404d89020512011c003058e0b240268023007b15d4100402395e2008404480cd0902008a00ec065000e000c00e80dd050a00f401cc8ed088612fa00ec0390bae0074028c1a908fe270201cc0650006045457884e309ae015a00ec00300ca001c02880dd00a6045c5788037040a01b400e8559007212ac0614053800613dc27184e1050a014c01e8115040a23b423b4051800613dc032806b00a2045c01b806d030a05fc02a406d89ee13a40fe80a9013a03040cd406b80a22bc2032c8f5000d01760f484e90382036a003c007092d016e27483e7072e0a64048400f87ce0384007814c8047008c0334057850a014e57083a480a3120402d404989d20f9c090403d807a240c08b403d95c20e8201cc4f7014a11da010c0390305001e00184e9050a09fc010803d08762c5410c81e909a6099c07b80070bb2065a01ec021007a0a1413f808b05ce03cc138403d850a05c413f800304ba02342c680f7007a0124164833708fa1302024c339074100f61c485770741008602483e7007a008458a4049850a05e403d807f000613a401e843b162a08640f4800789f6084c0bf800701522324263846f065100f613f828500fe09c41428aef05ce00ee026858d006e000c27484c3097e11f422f84f702c6036a013c18b04be237a011c3e70015007e28480ff0045002e4f089cf05ae2772001c01f0016000c08a828502ce0c7200fc0490017002c001892701ce0f72005c003003e002c0018057055608a41b880d5014603bc0d8401f803e249c028846c803f0324083400b800600f401d811b13c2120400580030076009c00183e307ca007c09f8158803f0354209816f027613a400f8b2907fd009e005800300ba014c06a80a3004e06c2029c0030076014a02ec00b0006015e20984150555002e02b800b000600ec00183e301aa03c412140538236) (ReplayFast.packedGroup 6 0x140018001044e088401140018002001c001800a800f00240038000800b001410d823300010016005895880030004002400b8002004c02c400980020de2003c001002500163dd848f0f6d00062eb80050002002400385010006162426981a304d9001e000800503d213a40048493000e134c08c85da801300042ee8004800300140008b19000f001c0044001800a0004003800d162a02dc00b810d001e08e400a881700161fc2007c10d0dbe221c44c80110256003a008c8b70022042c3eb40178002005c45b8887102a21c401388a4802f08e440b87fb027a1fc200ac239036d003600281e9000e1b14004c00100121adc11b8814801308f401540078006001600080090002001417e800100120004006801504fe099c1428035000a05c403a8021005a12fc09880a1000e0362004c0090455005602d801e800b049c002400d802e122a005c6451009002611c82330e7d00163bd82310d6d000600080190016002421d85d903310006005801b000a07a4274800d0002005408c84590006007406c840d04aa012c4c14001801600140068029005e005400080d9032207a4206812b069616dc01e820f004a077c4c14001801a00bc25782a108f200c400089e2806312bc1508a90804b07a41584005801613a40148015162a10ec0c98191000a02a400d81190b12134c09782690cf1006e014800d003500160058b15016e00a40068033001a002c00a8b15087606440128005005202dc018400582520012012c00b162a02dc014800d004a00ce0688031891e230c43a888b1036009c45440258016005421d8191005207a4006802509a200cc01b88ff093600c201bc00b162a02dc006848f02be0cbc44588c30d9622a2019c00b002a10ec0c881e9004a1344014800d0936140c018c695046e1faa00dc48f0061001621d81e90406000427c84e902ca049408e8429000a238400d40318d7208dc40d402f8876002a014c003001700342278053001600a417e801d005200342458285051609fc0ab802100c200bc24787dd0dc600c40f28b01025900be01a827f04ae0a2c141802f091e1f7437188c3113a042c44540318dc602fc43a40298052002a016c4ab08f900a600682310855009e2d682770d95009610885b1042500860e381cb0302010200ec00d003d0056241800d802a000c006801784660fea00ac00d047210ca006c5d9002e008421d800d003a0094013801502462392013c00d002e009412a801d00710096010800300a200760108003001a008458a843b032200b400e8017016e0434018401d802e0084274800d02b607344728ac10042005c0ad800300a1005e01080030052008421d8b15006e13a400e801700be020c023803b0a0e104446c401d804200a401984ed0876064458a803703d213a400680430252054c01d8415003a13ec47f880911ca00fc013401d816e090400e802480870084014800d02f6123c02781cd136100ee02880298042000c0108b1501a22c6421d8191016e00342ec802d00520374024402d818200dc0f484e9025e134c054809d00022392014c0210bb22c5406080d1163210ec0c8803703d213a4006802d09f2029407184170a322024472803f005100b6010843b162a034401d84ed016e04bc022848f03fe00b201dc48f0a150086029800d006a016a006c03b000611f4006803b09f2120401081e90426119c4c18050807b077425f403b801a12d4010847d09021764142827f02ea099c03a83490a890036010803b07b2003421d812f0b12134c00080ad020a05cc041403b801a000c010800d021a2c5406880b700630a5401884ed004b123c0ff8024806300f40ff84f1091e2232012c04304721fca010c025000600ec27d804d004a07a45788b15004211f412f83e7039a126c02e88df00aa10543df8030804307a409480c708fa073402b80210f62020c23081a680af05ec467848f009d00ee0128003009a00942ec803b07c209040f48af1162a11f427c805d039a237c01880518936015201dc025000600940f48af1162a00dc0c8814b02520134274803b08fa006c1f281cd11bd00ee11e8239007619fa026c02503d22bc40c88b15006e13a4026812f0afa134c0d1800301060464054826904d901362ec8025162a03040688b1903d22bc40c88037016e13a423e84f9014a000c0718049809213b427882391001012e23284671012015a024c04509fa123c2cb859f0ada09d401e804302fa012442f404396160dd411c87f6807b055411c87f4805b08e40be40258902176400684b5050a09fc133815704ae06bc01680250af200f424d87e30a1a167c2508275097e0cec098804a804b095c133835f050611f402184bf014e05e404d83a309b204c41c48025048d010e250846511da0e7c286402d835e12d413f8257050a055c2ec80430fc61664286859f005a128413a8283097e15e419d81310936012e0d28050801b12042ec800d08fa018c029402f87ae050423e804d058e07cc043804b017a00ba031c28504fe099c0b881310a8a01d2029c48f03c50036031800d05fa014a031c05305160a1413f817116860bf40a3405d83d213a427c819d040602cc230800111be139202dc2330ef1015e27c8161041d014e24d8056802706b40018012801b001c029800d04721f92006c00d00b608bc0a4405b800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16816 : (runProg 6 (evenMask 217) (s16816,get4 s16816 0) p16816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h46 h54 h64 h75 h79 h88 h94 h100 h114 h117 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u19 := (R u28 (R u24 (R u20 Z975 20) 24) 28)
  have u18 := (R u28 (R u24 (R u20 Z981 20) 24) 28)
  have u4 := (R u28 (R u24 (R u20 Z987 20) 24) 28)
  have u52 := (R u28 (R u24 (R u20 Z988 20) 24) 28)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s16816 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5624 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z7017,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2346,Z4350⟩,⟨⟨(R u71 Z322 71),(R Z5800 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7470,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R Z4832 u114 114)⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z6112,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,Z1961,(R u126 (R u121 Z3157 121) 126),(R Z5243 u117 117)⟩,⟨⟨(R u65 Z843 65),Z6636,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2183,Z3758,(R (R Z5413 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5665 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z7163,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,Z2413,(R Z4501 u100 100)⟩,⟨⟨(R u71 Z364 71),(R (R Z5839 u114 114) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1712,Z7812,Z1712,Z1712⟩,Z2825,Z4869⟩,⟨⟨Z654,(R Z6224 u75 75),Z654,Z654⟩,(R u7 Z1995 7),Z3382,(R (R Z5299 u114 114) u117 117)⟩,⟨⟨Z958,(R (R Z6735 u4 4) u19 19),Z958,Z958⟩,(R Z2237 u75 75),Z3866,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5698 u100 100) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7265 u75 75),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2487,(R Z4646 u127 127)⟩,⟨⟨Z469,(R (R Z5870 u117 117) u127 127),Z469,Z469⟩,Z1791,(R (R Z2929 u88 88) u128 128),(R Z4948 u117 117)⟩,⟨⟨(R Z704 u94 94),Z6332,(R Z704 u94 94),(R Z704 u94 94)⟩,Z2052,Z3471,(R Z5348 u117 117)⟩,⟨⟨Z1076,(R (R (R Z6816 u4 4) u19 19) u52 52),Z1076,Z1076⟩,Z2253,(R Z4046 u127 127),(R Z5515 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z5759 u124 124),Z247,Z247⟩,⟨Z1569,Z7300,Z1569,Z1569⟩,Z2643,(R Z4747 u117 117)⟩,⟨⟨Z492,(R Z6020 u4 4),Z492,Z492⟩,Z1898,(R u121 Z2962 121),(R Z5051 u117 117)⟩,⟨⟨Z779,Z6468,Z779,Z779⟩,(R u121 Z2115 121),Z3656,(R Z5386 u117 117)⟩,⟨⟨(R u24 Z1206 24),(R (R Z6879 u4 4) u52 52),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2291 u124 124),Z4270,(R Z5587 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5631 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1347 28),Z7028,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2384 126),(R Z4366 u127 127)⟩,⟨⟨(R u71 Z329 71),(R Z5811 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1663 1),Z7482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,(R Z4837 u127 127)⟩,⟨⟨Z599,Z6134,Z599,Z599⟩,(R Z1973 u118 118),Z3231,(R Z5262 u114 114)⟩,⟨⟨(R u65 Z851 65),Z6674,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2188,Z3763,Z5423⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5672 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1404 28),(R Z7183 u75 75),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2450 u79 79) u127 127),Z4562⟩,⟨⟨Z387,(R (R Z5848 u117 117) u124 124),Z387,Z387⟩,⟨Z1756,Z7823,Z1756,Z1756⟩,Z2836,(R Z4877 u114 114)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6244 u19 19),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u71 Z2010 71),Z3388,(R Z5307 u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R Z6749 u4 4) u75 75),(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2241 u75 75),Z3881,Z5466⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5703 u100 100) u117 117) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1484,(R Z7269 u75 75),Z1484,Z1484⟩,Z2495,(R Z4670 u127 127)⟩,⟨⟨Z478,(R Z5960 u4 4),Z478,Z478⟩,Z1808,(R u121 Z2949 121),(R Z4979 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z6352 u18 18) u19 19),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2064,Z3566,(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z6858 u4 4),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2257,Z4082,(R Z5547 u117 117)⟩⟩,⟨⟨⟨Z289,(R Z5772 u124 124),Z289,Z289⟩,⟨Z1590,Z7378,Z1590,Z1590⟩,Z2649,Z4786⟩,⟨⟨Z546,Z6032,Z546,Z546⟩,(R Z1921 u117 117),(R u126 (R u121 Z2998 121) 126),(R Z5202 u114 114)⟩,⟨⟨Z797,(R Z6488 u52 52),Z797,Z797⟩,(R u121 Z2123 121),Z3696,(R Z5393 u117 117)⟩,⟨⟨(R u121 Z1265 121),(R Z6910 u75 75),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,(R Z4290 u114 114),Z5605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5639 u114 114) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z7052 u75 75),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u126 Z2391 126),Z4434⟩,⟨⟨(R u7 Z336 7),(R Z5819 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1694 65),(R (R Z7632 u19 19) u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z644,(R Z6172 u75 75),Z644,Z644⟩,Z1977,Z3322,Z5278⟩,⟨⟨Z895,Z6690,Z895,Z895⟩,Z2207,Z3840,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5679 u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z7198 u75 75),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2454,(R Z4586 u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7831,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R Z2873 u117 117) u127 127),(R Z4885 u117 117)⟩,⟨⟨Z680,Z6280,Z680,Z680⟩,(R u71 Z2018 71),Z3427,Z5316⟩,⟨⟨Z1032,(R (R Z6791 u4 4) u52 52),Z1032,Z1032⟩,Z2245,Z3974,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5739 u114 114) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1496 u94 94),(R Z7275 u75 75),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2504 u128 128),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z482,(R (R Z5976 u4 4) u18 18),Z482,Z482⟩,Z1819,(R u121 Z2954 121),(R Z5006 u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z6400 u18 18),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2077 u100 100),Z3596,(R Z5369 u117 117)⟩,⟨⟨(R u24 (R u7 Z1139 7) 24),(R Z6864 u4 4),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,Z2261,(R Z4114 u124 124),(R Z5568 u117 117)⟩⟩,⟨⟨⟨Z295,(R (R Z5777 u114 114) u124 124),Z295,Z295⟩,⟨(R (R Z1605 u79 79) u127 127),Z7454,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2660,(R Z4793 u114 114)⟩,⟨⟨Z553,(R Z6048 u18 18),Z553,Z553⟩,Z1928,(R u57 Z3021 57),(R Z5216 u114 114)⟩,⟨⟨Z801,Z6580,Z801,Z801⟩,Z2151,Z3713,(R Z5401 u124 124)⟩,⟨⟨(R u121 Z1274 121),(R Z6916 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2319 u46 46) u61 61),(R Z4306 u124 124),(R Z5611 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5647 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1395 28),Z7079,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2401,(R Z4462 u124 124)⟩,⟨⟨(R u7 Z343 7),(R (R Z5826 u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1701 65),Z7793,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u54 Z2787 54) 62),Z4861⟩,⟨⟨Z650,(R Z6200 u75 75),Z650,Z650⟩,(R u7 Z1987 7),Z3373,(R Z5288 u117 117)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z6725 u4 4),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2220,Z3860,(R Z5445 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5691 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z7258 u75 75),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,Z2472,(R Z4614 u124 124)⟩,⟨⟨Z452,(R (R Z5864 u117 117) u124 124),Z452,Z452⟩,⟨Z1787,Z7847,Z1787,Z1787⟩,(R u24 Z2888 24),(R (R Z4899 u117 117) u124 124)⟩,⟨⟨Z693,Z6316,Z693,Z693⟩,(R u71 Z2023 71),Z3454,(R Z5334 u114 114)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6812 u4 4) u19 19),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2249,(R Z4002 u100 100),(R Z5503 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5748 u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1554,(R Z7283 u75 75),Z1554,Z1554⟩,(R u121 Z2547 121),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨Z487,(R Z6004 u4 4),Z487,Z487⟩,(R Z1839 u52 52),(R u121 Z2958 121),(R Z5038 u117 117)⟩,⟨⟨Z770,(R Z6432 u19 19),Z770,Z770⟩,(R u57 Z2086 57),Z3645,(R Z5378 u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z6869 u4 4),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2275,(R Z4240 u117 117),(R (R Z5576 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5788 u124 124) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u24 Z1614 24),Z7464,(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R (R (R Z2714 u84 84) u114 114) u124 124),(R Z4809 u117 117)⟩,⟨⟨Z587,Z6088,Z587,Z587⟩,Z1952,(R u121 Z3059 121),Z5227⟩,⟨⟨(R Z806 u79 79),Z6600,(R Z806 u79 79),(R Z806 u79 79)⟩,Z2171,Z3737,(R Z5405 u114 114)⟩,⟨⟨(R u28 Z1291 28),Z6942,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2336,Z4330,Z5618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5625,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1339 u94 94),Z7018,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2377 126),(R Z4354 u117 117)⟩,⟨⟨(R u71 Z325 71),(R (R Z5803 u114 114) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z7473,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R u54 Z2720 54),(R Z4834 u117 117)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z6116 u18 18),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,Z1965,(R u126 Z3198 126),(R Z5246 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6648 u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2185,Z3759,(R (R Z5414 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5668 u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1401 28),Z7164,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2428,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u71 Z365 71),(R Z5840 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1723,Z7814,Z1723,Z1723⟩,Z2826,(R Z4874 u124 124)⟩,⟨⟨Z657,(R Z6232 u75 75),Z657,Z657⟩,(R u7 Z1996 7),Z3384,(R Z5300 u114 114)⟩,⟨⟨Z961,(R Z6740 u4 4),Z961,Z961⟩,(R Z2238 u75 75),Z3868,(R Z5458 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5699 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7266 u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2489,(R Z4650 u114 114)⟩,⟨⟨Z470,(R (R (R Z5871 u117 117) u124 124) u127 127),Z470,Z470⟩,Z1802,(R (R (R Z2930 u88 88) u118 118) u128 128),Z4968⟩,⟨⟨(R u7 Z707 7),Z6334,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2053,Z3472,(R Z5350 u124 124)⟩,⟨⟨(R u24 Z1079 24),(R (R Z6817 u4 4) u19 19),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2254,Z4056,(R Z5517 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5764 u117 117),Z268,Z268⟩,⟨Z1580,Z7302,Z1580,Z1580⟩,Z2644,Z4773⟩,⟨⟨Z514,(R (R Z6022 u4 4) u52 52),Z514,Z514⟩,Z1899,(R u121 Z2963 121),(R (R Z5052 u117 117) u124 124)⟩,⟨⟨Z780,Z6472,Z780,Z780⟩,(R u121 Z2117 121),Z3689,(R Z5389 u127 127)⟩,⟨⟨Z1235,(R (R Z6883 u4 4) u52 52),Z1235,Z1235⟩,(R (R Z2292 u100 100) u124 124),Z4274,(R (R Z5596 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5632 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1378,Z7030,Z1378,Z1378⟩,(R u126 Z2386 126),Z4386⟩,⟨⟨(R u71 Z332 71),(R (R Z5812 u117 117) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1672 1),Z7485,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2745 u61 61),(R Z4839 u100 100)⟩,⟨⟨Z609,Z6136,Z609,Z609⟩,(R Z1974 u118 118),(R (R Z3232 u61 61) u64 64),(R Z5264 u117 117)⟩,⟨⟨(R u65 Z853 65),Z6676,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2189,Z3806,(R Z5427 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5673 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z7194 u75 75),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,(R (R Z2451 u79 79) u127 127),(R Z4566 u114 114)⟩,⟨⟨(R u1 Z389 1),(R (R Z5852 u124 124) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7824,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2857,(R Z4879 u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6248,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u71 Z2012 71),Z3422,(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R Z968 u84 84),(R (R Z6760 u4 4) u75 75),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2242,Z3882,(R Z5467 u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1487,(R Z7271 u75 75),Z1487,Z1487⟩,Z2498,(R (R Z4678 u114 114) u117 117)⟩,⟨⟨Z479,(R (R Z5964 u4 4) u75 75),Z479,Z479⟩,(R Z1813 u100 100),(R u121 Z2950 121),Z4983⟩,⟨⟨(R u7 Z716 7),(R Z6356 u18 18),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2070,Z3589,(R (R Z5361 u100 100) u124 124)⟩,⟨⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z6859 u4 4),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,Z2258,Z4086,Z5559⟩⟩,⟨⟨⟨Z292,(R Z5773 u127 127),Z292,Z292⟩,⟨(R (R Z1602 u79 79) u127 127),Z7382,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2655,Z4789⟩,⟨⟨Z547,(R Z6036 u75 75),Z547,Z547⟩,(R Z1923 u117 117),Z3018,(R Z5204 u117 117)⟩,⟨⟨Z798,Z6492,Z798,Z798⟩,(R u121 Z2125 121),Z3707,(R Z5396 u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z6911 u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z4294,(R Z5606 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5640 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1391 u75 75) u92 92),Z7074,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u126 Z2393 126),(R Z4446 u114 114)⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z5821 u124 124),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u65 Z1695 65),Z7672,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4853 u114 114)⟩,⟨⟨(R Z646 u79 79),(R (R Z6180 u18 18) u75 75),(R Z646 u79 79),(R Z646 u79 79)⟩,(R u7 Z1981 7),Z3326,(R Z5283 u124 124)⟩,⟨⟨Z907,(R Z6704 u52 52),Z907,Z907⟩,Z2210,Z3854,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5680 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z7201 u75 75),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2459,Z4590⟩,⟨⟨(R u65 Z422 65),(R (R Z5860 u114 114) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7839,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2875 u117 117) u127 127),(R Z4887 u124 124)⟩,⟨⟨Z683,Z6284,Z683,Z683⟩,(R u71 Z2019 71),Z3430,(R Z5321 u114 114)⟩,⟨⟨Z1051,(R (R (R Z6793 u4 4) u18 18) u19 19),Z1051,Z1051⟩,Z2246,Z3986,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5740 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1497 u94 94),(R Z7277 u75 75),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2505 u128 128),(R Z4702 u124 124)⟩,⟨⟨Z483,(R (R Z5980 u4 4) u19 19),Z483,Z483⟩,Z1820,(R u121 Z2955 121),(R Z5017 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z6404 u19 19),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2078 u100 100),Z3613,(R Z5371 u124 124)⟩,⟨⟨(R u7 Z1145 7),(R Z6865 u4 4),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2262,Z4200,(R (R Z5573 u114 114) u117 117)⟩⟩,⟨⟨⟨Z296,(R Z5783 u117 117),Z296,Z296⟩,⟨Z1606,Z7456,Z1606,Z1606⟩,Z2661,(R Z4795 u117 117)⟩,⟨⟨(R u28 Z558 28),Z6056,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1931,(R u57 Z3022 57),(R Z5218 u117 117)⟩,⟨⟨Z803,Z6584,Z803,Z803⟩,(R (R Z2157 u46 46) u58 58),Z3716,(R Z5402 u127 127)⟩,⟨⟨(R u121 Z1276 121),Z6931,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2320 u46 46) u61 61),(R Z4310 u127 127),(R Z5613 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5648 u117 117) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7149,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,Z2402,(R Z4466 u127 127)⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z5832 u117 117),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u65 Z1703 65),Z7802,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4864 u117 117)⟩,⟨⟨(R Z651 u79 79),(R Z6208 u75 75),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u7 Z1990 7),Z3375,(R Z5290 u124 124)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z6726 u4 4),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2221,Z3861,(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5692 u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1413 28),(R Z7260 u75 75),(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R (R Z2475 u46 46) u64 64),(R Z4618 u127 127)⟩,⟨⟨Z453,(R Z5866 u124 124),Z453,Z453⟩,⟨Z1788,(R Z7849 u52 52),Z1788,Z1788⟩,Z2910,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R Z701 u94 94),Z6318,(R Z701 u94 94),(R Z701 u94 94)⟩,Z2030,Z3456,(R Z5336 u117 117)⟩,⟨⟨(R Z1073 u117 117),(R (R Z6813 u4 4) u19 19),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2250,Z4010,(R (R Z5504 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5749 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1557,(R Z7284 u75 75),Z1557,Z1557⟩,(R u121 Z2548 121),(R Z4722 u124 124)⟩,⟨⟨Z488,(R Z6008 u4 4),Z488,Z488⟩,Z1871,(R u121 Z2959 121),(R (R Z5043 u114 114) u117 117)⟩,⟨⟨Z771,(R Z6440 u19 19),Z771,Z771⟩,(R u57 Z2089 57),Z3647,(R Z5380 u124 124)⟩,⟨⟨(R u71 Z1172 71),(R Z6874 u4 4),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2281,Z4254,(R Z5581 u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5792 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 (R u24 Z1623 24) 28),Z7465,(R u28 (R u24 Z1623 24) 28),(R u28 (R u24 Z1623 24) 28)⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),Z4827⟩,⟨⟨Z590,Z6092,Z590,Z590⟩,Z1954,(R u121 Z3060 121),(R Z5231 u117 117)⟩,⟨⟨(R Z807 u79 79),Z6610,(R Z807 u79 79),(R Z807 u79 79)⟩,Z2175,Z3738,(R (R Z5406 u114 114) u124 124)⟩,⟨⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z6943,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,Z2339,Z4334,(R Z5619 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5626 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7021,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2380 126),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z326 71),(R Z5804 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z7479,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,(R u54 Z2722 54),Z4835⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z6118 u19 19),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,Z1968,(R u126 Z3205 126),(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u65 Z847 65),Z6652,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2186,Z3760,Z5418⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5670 u100 100) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z7166,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,Z2432,(R Z4546 u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5841 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1726,Z7818,Z1726,Z1726⟩,Z2827,(R Z4875 u127 127)⟩,⟨⟨Z663,Z6236,Z663,Z663⟩,(R u7 Z1997 7),Z3385,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R Z964 u84 84),(R Z6741 u4 4),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2239 u75 75),Z3875,(R Z5460 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5701 u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7267 u75 75),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2491,(R Z4658 u117 117)⟩,⟨⟨Z472,(R (R Z5872 u124 124) u127 127),Z472,Z472⟩,Z1803,(R u57 Z2947 57),Z4971⟩,⟨⟨(R u7 Z710 7),Z6340,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2055,Z3475,(R Z5353 u100 100)⟩,⟨⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z6856 u4 4),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,Z2255,Z4058,(R Z5519 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5768 u114 114),Z269,Z269⟩,⟨Z1581,Z7373,Z1581,Z1581⟩,Z2645,(R Z4778 u114 114)⟩,⟨⟨Z515,(R (R Z6024 u4 4) u52 52),Z515,Z515⟩,Z1902,(R u121 Z2964 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z783,Z6476,Z783,Z783⟩,(R u121 Z2119 121),Z3690,Z5390⟩,⟨⟨(R u57 Z1242 57),(R Z6902 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2293 u100 100) u124 124),Z4278,(R Z5602 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5634 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1388 u75 75) u92 92),Z7033,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R u126 Z2388 126),(R Z4414 u124 124)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5813 u117 117) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z7562 u18 18) u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u54 Z2774 54) 62),(R Z4840 u100 100)⟩,⟨⟨Z632,Z6158,Z632,Z632⟩,(R Z1975 u118 118),(R (R Z3233 u61 61) u64 64),(R Z5271 u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z6684 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2194,Z3823,Z5432⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5676 u100 100) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1406 28),(R Z7195 u75 75),(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R (R Z2452 u79 79) u127 127),(R Z4574 u117 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z5857 u114 114) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1760 u100 100),Z7826,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2858,(R Z4882 u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6260,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u71 Z2013 71),Z3424,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z969,(R (R Z6761 u4 4) u75 75),Z969,Z969⟩,Z2243,Z3883,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5706 u100 100) u127 127),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1490,(R Z7273 u75 75),Z1490,Z1490⟩,(R Z2501 u128 128),(R (R Z4680 u114 114) u117 117)⟩,⟨⟨Z480,(R Z5968 u4 4),Z480,Z480⟩,(R Z1814 u100 100),(R u121 Z2952 121),(R Z4985 u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z6368 u18 18),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2071,Z3591,Z5366⟩,⟨⟨(R u24 (R u7 Z1132 7) 24),(R Z6860 u4 4),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,Z2259,(R Z4098 u114 114),(R Z5565 u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5775 u114 114) u117 117),Z293,Z293⟩,⟨(R (R Z1603 u79 79) u127 127),Z7388,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,Z2658,Z4790⟩,⟨⟨(R u28 Z549 28),Z6040,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1924,(R u57 Z3019 57),Z5208⟩,⟨⟨Z799,Z6570,Z799,Z799⟩,(R u121 Z2126 121),Z3708,(R Z5397 u114 114)⟩,⟨⟨(R u121 Z1270 121),(R Z6912 u75 75),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2316 u46 46) u61 61),(R Z4298 u117 117),Z5608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5641 u114 114) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1392 u75 75) u92 92),Z7077,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R u126 Z2394 126),(R Z4453 u117 117)⟩,⟨⟨(R u7 Z338 7),(R (R Z5824 u114 114) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1698 65),Z7772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u54 Z2783 54) 62),(R Z4857 u124 124)⟩,⟨⟨(R Z647 u79 79),(R (R Z6184 u19 19) u75 75),(R Z647 u79 79),(R Z647 u79 79)⟩,(R u7 Z1984 7),Z3337,(R Z5284 u127 127)⟩,⟨⟨(R Z911 u84 84),Z6708,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2216,Z3858,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5686 u100 100) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1410 28),(R (R Z7224 u19 19) u75 75),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2461,Z4594⟩,⟨⟨(R u65 Z431 65),(R (R Z5861 u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1765,Z7843,Z1765,Z1765⟩,(R (R Z2877 u117 117) u127 127),(R Z4888 u127 127)⟩,⟨⟨Z689,(R Z6300 u19 19),Z689,Z689⟩,(R u71 Z2021 71),Z3451,(R Z5323 u117 117)⟩,⟨⟨Z1054,(R (R (R Z6804 u4 4) u18 18) u52 52),Z1054,Z1054⟩,Z2247,Z3990,(R (R Z5495 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5741 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1498 u94 94),(R Z7278 u75 75),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2506 u128 128),(R Z4710 u117 117)⟩,⟨⟨Z485,(R Z5984 u4 4),Z485,Z485⟩,Z1823,(R u121 Z2956 121),(R Z5032 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6416 u19 19),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z2081 u100 100),Z3620,Z5375⟩,⟨⟨(R u71 Z1167 71),(R Z6866 u4 4),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2269,Z4224,(R Z5574 u114 114)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5784 u117 117) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 (R u24 Z1611 24) 28),Z7461,(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,Z2663,(R Z4797 u124 124)⟩,⟨⟨Z583,Z6068,Z583,Z583⟩,Z1937,(R u57 Z3030 57),(R Z5221 u127 127)⟩,⟨⟨Z804,Z6592,Z804,Z804⟩,(R (R Z2159 u46 46) u58 58),Z3733,(R Z5403 u114 114)⟩,⟨⟨(R u121 Z1277 121),Z6939,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2321 u61 61),Z4318,(R Z5616 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5649 u117 117) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1397 28),Z7153,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2404,(R Z4474 u100 100)⟩,⟨⟨(R u71 Z361 71),(R (R Z5833 u117 117) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1704 65),Z7809,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4866 u124 124)⟩,⟨⟨Z652,(R Z6212 u75 75),Z652,Z652⟩,(R u7 Z1992 7),Z3378,(R Z5292 u114 114)⟩,⟨⟨(R Z915 u114 114),(R (R Z6731 u4 4) u75 75),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2223,Z3862,(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z7261 u75 75),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,(R (R Z2477 u46 46) u64 64),(R Z4626 u114 114)⟩,⟨⟨Z456,(R (R Z5868 u124 124) u127 127),Z456,Z456⟩,⟨Z1789,(R Z7851 u52 52),Z1789,Z1789⟩,(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z4933 u117 117)⟩,⟨⟨(R Z702 u94 94),Z6320,(R Z702 u94 94),(R Z702 u94 94)⟩,Z2041,Z3469,Z5341⟩,⟨⟨(R Z1074 u117 117),(R (R Z6814 u4 4) u19 19),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2251,Z4014,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5754,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1560,(R Z7286 u75 75),Z1560,Z1560⟩,Z2613,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨Z490,(R Z6012 u4 4),Z490,Z490⟩,Z1879,(R u121 Z2960 121),(R Z5044 u114 114)⟩,⟨⟨Z774,(R Z6448 u19 19),Z774,Z774⟩,(R u57 Z2095 57),Z3649,Z5382⟩,⟨⟨(R u71 Z1174 71),(R (R Z6876 u4 4) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2289 u100 100) u124 124),Z4262,(R (R Z5582 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5794 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z7467,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),Z4829⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z6104 u75 75),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,Z1957,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5236⟩,⟨⟨(R Z808 u79 79),Z6618,(R Z808 u79 79),(R Z808 u79 79)⟩,Z2177,Z3739,(R (R Z5407 u114 114) u127 127)⟩,⟨⟨Z1322,Z6945,Z1322,Z1322⟩,Z2342,Z4338,(R Z5621 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5628 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1341,Z7027,Z1341,Z1341⟩,(R u126 Z2382 126),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z328 71),(R (R Z5805 u114 114) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1659,Z7480,Z1659,Z1659⟩,(R u54 Z2729 54),(R Z4836 u124 124)⟩,⟨⟨(R Z598 u92 92),Z6124,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1971 u118 118),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6656,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2187,Z3762,Z5420⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5671 u100 100) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z7167,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R Z2449 u79 79),Z4554⟩,⟨⟨(R u71 Z369 71),(R Z5847 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1743,Z7822,Z1743,Z1743⟩,Z2830,Z4876⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6240 u18 18),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u71 Z2007 71),Z3386,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z6744 u4 4),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2240 u75 75),Z3880,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5702 u100 100) u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7268 u75 75),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2493,(R Z4666 u124 124)⟩,⟨⟨Z476,(R Z5956 u4 4),Z476,Z476⟩,Z1805,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4975 u117 117)⟩,⟨⟨(R u7 Z713 7),Z6348,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2059,Z3550,(R Z5356 u100 100)⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6857 u4 4),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,Z2256,Z4062,(R (R Z5528 u100 100) u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5770 u117 117),Z270,Z270⟩,⟨Z1584,Z7376,Z1584,Z1584⟩,Z2646,Z4784⟩,⟨⟨Z518,(R Z6028 u4 4),Z518,Z518⟩,(R Z1920 u117 117),(R u126 (R u121 Z2997 121) 126),Z5197⟩,⟨⟨Z796,Z6484,Z796,Z796⟩,(R u121 Z2121 121),Z3691,(R Z5391 u114 114)⟩,⟨⟨(R u57 Z1248 57),(R Z6909 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2294 u100 100) u124 124),Z4282,(R Z5604 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5636 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1389 u92 92),(R Z7046 u75 75),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2390 126),Z4430⟩,⟨⟨Z334,(R (R Z5816 u124 124) u127 127),Z334,Z334⟩,⟨(R u65 Z1692 65),(R Z7615 u19 19),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4842 u100 100)⟩,⟨⟨Z635,Z6166,Z635,Z635⟩,(R Z1976 u118 118),(R (R Z3234 u61 61) u64 64),(R Z5273 u117 117)⟩,⟨⟨(R u65 Z856 65),Z6688,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2198,Z3830,Z5435⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5678 u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1407 28),(R Z7197 u75 75),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2453 u79 79) u127 127),(R Z4582 u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7829,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R Z2872 u117 117) u127 127),(R Z4883 u114 114)⟩,⟨⟨Z679,Z6272,Z679,Z679⟩,(R u71 Z2016 71),Z3425,Z5314⟩,⟨⟨Z1023,(R Z6786 u4 4),Z1023,Z1023⟩,Z2244,Z3885,Z5474⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z5707 u100 100) u124 124) u127 127),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1495 u94 94),(R Z7274 u75 75),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z2503 u128 128),(R Z4682 u114 114)⟩,⟨⟨Z481,(R Z5972 u4 4),Z481,Z481⟩,(R Z1815 u100 100),(R u121 Z2953 121),(R Z4987 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z6384 u18 18),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2072,Z3595,(R Z5367 u114 114)⟩,⟨⟨(R u24 (R u7 Z1137 7) 24),(R (R Z6861 u4 4) u52 52),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,Z2260,(R Z4106 u117 117),(R Z5566 u114 114)⟩⟩,⟨⟨⟨Z294,(R Z5776 u114 114),Z294,Z294⟩,⟨(R (R Z1604 u79 79) u127 127),Z7453,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2659,Z4792⟩,⟨⟨(R u28 Z552 28),Z6044,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1925,(R u57 Z3020 57),Z5209⟩,⟨⟨Z800,Z6576,Z800,Z800⟩,(R u121 Z2128 121),Z3710,(R Z5399 u117 117)⟩,⟨⟨(R u121 Z1271 121),(R Z6913 u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2318 u46 46) u61 61),(R Z4300 u117 117),Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5642 u114 114) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1393 u75 75),Z7078,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2396,(R Z4454 u117 117)⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z5825 u114 114),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u65 Z1700 65),Z7777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u54 Z2786 54) 62),Z4859⟩,⟨⟨(R Z649 u79 79),(R Z6188 u75 75),(R Z649 u79 79),(R Z649 u79 79)⟩,(R u7 Z1986 7),Z3372,(R Z5286 u114 114)⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z6723 u4 4),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,Z2217,Z3859,(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5689 u100 100) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z7257 u75 75),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,Z2463,Z4595⟩,⟨⟨Z440,(R (R (R Z5862 u114 114) u124 124) u127 127),Z440,Z440⟩,⟨Z1773,Z7845,Z1773,Z1773⟩,Z2878,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z691,Z6304,Z691,Z691⟩,(R u71 Z2022 71),Z3452,(R Z5326 u127 127)⟩,⟨⟨Z1070,(R (R Z6806 u4 4) u19 19),Z1070,Z1070⟩,Z2248,Z3998,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5747 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1553,(R Z7282 u75 75),Z1553,Z1553⟩,(R u57 Z2518 57),(R (R Z4714 u117 117) u124 124)⟩,⟨⟨Z486,(R Z5996 u4 4),Z486,Z486⟩,Z1829,(R u121 Z2957 121),(R Z5036 u114 114)⟩,⟨⟨Z758,(R Z6428 u19 19),Z758,Z758⟩,(R Z2082 u100 100),Z3644,(R Z5376 u114 114)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6867 u4 4) u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2272,(R Z4232 u114 114),(R (R Z5575 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5785 u117 117) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1612 28),Z7463,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2665,(R Z4798 u127 127)⟩,⟨⟨Z585,Z6080,Z585,Z585⟩,Z1951,(R u121 Z3058 121),Z5222⟩,⟨⟨(R Z805 u79 79),(R Z6596 u52 52),(R Z805 u79 79),(R Z805 u79 79)⟩,(R (R Z2162 u46 46) u58 58),Z3735,(R (R Z5404 u114 114) u117 117)⟩,⟨⟨(R u121 Z1279 121),Z6941,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2334,(R Z4322 u100 100),Z5617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5663 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1398 28),Z7157,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2407,(R Z4478 u100 100)⟩,⟨⟨(R u71 Z362 71),(R (R Z5837 u124 124) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1706,Z7811,Z1706,Z1706⟩,(R u62 (R u54 Z2792 54) 62),Z4868⟩,⟨⟨Z653,(R Z6220 u75 75),Z653,Z653⟩,(R u7 Z1993 7),Z3380,(R Z5294 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z6733 u4 4),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,Z2236,Z3863,(R (R Z5450 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,(R Z7264 u75 75),Z1461,Z1461⟩,(R (R Z2480 u46 46) u64 64),(R Z4642 u124 124)⟩,⟨⟨Z459,(R (R Z5869 u117 117) u124 124),Z459,Z459⟩,Z1790,(R (R (R Z2928 u88 88) u118 118) u128 128),(R Z4946 u114 114)⟩,⟨⟨(R Z703 u94 94),Z6328,(R Z703 u94 94),(R Z703 u94 94)⟩,Z2047,Z3470,(R Z5346 u114 114)⟩,⟨⟨(R Z1075 u117 117),(R (R Z6815 u4 4) u19 19),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2252,(R Z4042 u124 124),Z5513⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5757 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1566,(R Z7289 u75 75),Z1566,Z1566⟩,Z2640,(R Z4745 u114 114)⟩,⟨⟨Z491,(R Z6016 u4 4),Z491,Z491⟩,Z1885,(R u121 Z2961 121),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z777,Z6460,Z777,Z777⟩,(R u121 Z2112 121),Z3651,Z5383⟩,⟨⟨(R u71 Z1175 71),(R Z6878 u4 4),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2290 u100 100),(R Z4266 u100 100),(R (R Z5583 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5795 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z7469,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z4831⟩,⟨⟨(R Z594 u75 75),Z6108,(R Z594 u75 75),(R Z594 u75 75)⟩,Z1959,(R u126 (R u121 Z3156 121) 126),(R Z5241 u114 114)⟩,⟨⟨(R u65 Z840 65),Z6632,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2180,Z3741,(R Z5412 u117 117)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z7009,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2344,(R Z4346 u114 114),(R Z5623 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16816 ok16816)
