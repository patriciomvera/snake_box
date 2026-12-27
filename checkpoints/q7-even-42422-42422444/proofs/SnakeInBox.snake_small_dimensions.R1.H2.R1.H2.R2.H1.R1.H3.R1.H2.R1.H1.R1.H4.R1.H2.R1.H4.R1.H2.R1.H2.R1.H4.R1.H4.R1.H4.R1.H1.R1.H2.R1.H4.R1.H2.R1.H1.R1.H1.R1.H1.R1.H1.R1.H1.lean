import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 8191120065332397817882) (lf 90117)) (node (lf 4228112407) (lf 8855247886883911794712) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 123157382692916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181459523) (lf 1130494775330652172) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155085) (lf 3318163) (lf 1071967769371410506) (lf 1155085)) (node (lf 10847144907794593103878) (lf 774704901438930972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898083468) (lf 131948912394294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 1130522264866586662) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 774704900767711243) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 9150611967044938924060) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 117661971955796) (lf 117112149942421) (lf 117112149942421)) (node (lf 991349) (lf 5903624711100845686792) (lf 991349) (lf 991349))) (node (node (lf 5972959257) (lf 116555346771979) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 9150611975841031946284) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 8855464099248444571744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 76972793659404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 3506491) (lf 7969849215037097885734) (lf 1597573)) (node (lf 15100813469) (lf 8412553050711841521688) (lf 15100813469) (lf 15100813469)) (node (lf 14564335813) (lf 954865381221548086) (lf 14564335813) (lf 14564335813)) (node (lf 13134604255219358924836) (lf 1130534357749841932) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 918828892453732493) (lf 3342697) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 58827831877675) (lf 8412526031313100505116) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1008908578226700346) (lf 13893198023) (lf 13893198023)) (node (lf 131957436039342) (lf 134703730999344) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108257235091) (lf 963864884028997643) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405347) (lf 8412526040109193527340) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 8855473099850629562452) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 8191327221019652587528) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711117960) (lf 1117015860944044043) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17181425824) (lf 1008905279020384308) (lf 17181425824) (lf 17181425824)) (node (lf 9224362949183415074970) (lf 1080989262411546724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 7969669061156398088212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 8191327239711350259754) (lf 4630814725)) (node (lf 15235063971) (lf 8855392002071987912728) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 1035944469373550646) (lf 113813212455107) (lf 113813212455107)) (node (lf 65428391780423) (lf 137998776008726) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 10469425180) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948559) (lf 8412670172889455689804) (lf 16174948559) (lf 16174948559)) (node (lf 140753663541456) (lf 1103496271203270726) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7822230220957885309074) (lf 1008905281637974068) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134152566751380) (lf 11543167020) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 7969660049559096819724) (lf 2056379) (lf 2056379))) (node (node (lf 119859250954395) (lf 1117024657037197323) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235375299) (lf 7896125296833490157620) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162959) (lf 137999850315814) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375389) (lf 8781343815899115896854) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3342673) (lf 8781650082664010203198) (lf 1237127)) (node (lf 15369281699) (lf 8855446045267516456984) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 14630469686) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108016365720617126) (lf 1130534358689366042) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (node (lf 129753983303820) (lf 954848890023739420) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430150867) (lf 9150611993433217990732) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 1103512764549021776) (lf 2056437) (lf 2056437))) (node (node (lf 117657878806662) (lf 131948911968263) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064487979) (lf 8855392013067104190508) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272279) (lf 123159932829786) (lf 15101272279) (lf 15101272279)) (node (lf 2105593) (lf 6272613637970259607564) (lf 2105593) (lf 2105593))) (node (node (lf 121506572230805) (lf 6862963498122637312024) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295867589) (lf 8412679166894570913844) (lf 14295867589) (lf 14295867589)) (node (lf 123710025179345) (lf 1103496267042521096) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 7969849206241004863510) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286727) (lf 3326257) (lf 7453250305681208459296) (lf 286727)) (node (lf 53328528793629) (lf 954846689523843096) (lf 53328528793629) (lf 53328528793629)) (node (lf 14430101703) (lf 9150611980239078457396) (lf 14430101703) (lf 14430101703)) (node (lf 15369789603) (lf 1103486371706159116) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 999917871512141912) (lf 81000833945388945089052676)) (node (lf 15503515811) (lf 8412490002516081475612) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 16107044918) (lf 6376005711) (lf 6376005711)) (node (lf 1080994217999302828) (lf 138000118186026) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7748434236364146507923) (lf 837755296490422283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664260774) (lf 1080949679992946716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 8412724220483030745172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 7674521149379438624776) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 14227767307) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 126455380754476) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844702937114) (lf 8855473106447699329120) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 882782499758440460) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3244351) (lf 936839988938145830) (lf 1335443)) (node (lf 15100813457) (lf 7822338305145354944536) (lf 15100813457) (lf 15100813457)) (node (lf 118761216065732) (lf 1116994970222805046) (lf 118761216065732) (lf 118761216065732)) (node (lf 1099004218327990436) (lf 1103490770289606676) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 3457387) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 9150395794262824747036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 8855464078357723643962) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 138003205521456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657349) (lf 1008900880973791243) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 9150395803058917769260) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1117009263874359380) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147497) (lf 5534689831825006821388) (lf 8121147497) (lf 8121147497))) (node (node (lf 50031738724379) (lf 1080989262411497479) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 1080962874132054068) (lf 4765294659) (lf 4765294659)) (node (lf 14832853197) (lf 131956697071716) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 7453250299084138692628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 1071950177185366058) (lf 10000375941)) (node (lf 12013887651) (lf 8412679151501408124952) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300482) (lf 14227767350) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 108203214782563847118798918) (lf 1130525562327777302) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113261375783046) (lf 3252619) (lf 113261375783046) (lf 113261375783046)) (node (lf 33538393350181) (lf 8486340029205837201436) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 116561923440716) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 138001997692998) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 98965107064884) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 8486340038001930223660) (lf 4228309031) (lf 4228309031)) (node (lf 48934106603545) (lf 8855464093750886432854) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105595) (lf 6272568601973985820684) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236565) (lf 6641530511643681980440) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 8855355988668131672116) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269373646) (lf 1103458883646619656) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522845) (lf 720658410730946582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 8781650085962545086532) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 1026904285038542872) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082829) (lf 1080987063388209206) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 137999447556128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 8265105201110486532124) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 9150621000632472748108) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 138003205652568) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768329) (lf 102261695397899) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558541550665770) (lf 8265105209906579554348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 1035947768177016922) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 738667311682322444) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 8412490000317058220056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295801989) (lf 117659824472116) (lf 14295801989) (lf 14295801989)) (node (lf 123709890896033) (lf 134699302060040) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 8191291199919214952470) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 8191102056431446442020) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1035911484024471576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023109831) (lf 9150620987438333214772) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (node (lf 11141415048) (lf 9150359765465805717532) (lf 11141415048) (lf 11141415048)) (node (lf 7449731147) (lf 954865382698156090) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666798638) (lf 1130522265135022122) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 29139004497941) (lf 85769020735499) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 131951865233436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7969714090555602108424) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 119853881704455) (lf 88520954912905) (lf 88520954912905)) (node (lf 1432179320012849182) (lf 9150666019036560490540) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 121510733373595) (lf 1117015860944126048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 936825695286984716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3547567) (lf 936842186350526506) (lf 1089541)) (node (lf 2885984291) (lf 8855355973274968883224) (lf 2885984291) (lf 2885984291)) (node (lf 118761216065672) (lf 1035940071326974006) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029942616163) (lf 134700107366420) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 385035) (lf 3244399) (lf 385035) (lf 385035)) (node (lf 102816082649251) (lf 954848888547098652) (lf 102816082649251) (lf 102816082649251)) (node (lf 62128917192781) (lf 8855473085556978401338) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 138004682096688) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108257235077) (lf 1116987273641295883) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187605) (lf 954857684640120876) (lf 3557187605) (lf 3557187605)) (node (lf 122609976533143) (lf 136353669906516) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200477940) (lf 6124985642184786214924) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85232590957988797898440714) (lf 15436144742) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13356277955) (lf 7896044232040197341236) (lf 13356277955) (lf 13356277955)) (node (lf 15101304989) (lf 15435907174) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 972858890352525332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 999917870841004080) (lf 13221666949)) (node (lf 29140078338083) (lf 117657945423896) (lf 29140078338083) (lf 29140078338083)) (node (lf 119860593516738) (lf 117654858416182) (lf 119860593516738) (lf 119860593516738)) (node (lf 135805726941383) (lf 1130494776270176282) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 11068316684945203691532) (lf 102265050841116) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16174948497) (lf 117661435084876) (lf 16174948497) (lf 16174948497)) (node (lf 1007715) (lf 1130525565817438282) (lf 1007715) (lf 1007715))) (node (node (lf 84023517438318590189256710) (lf 1080962874132037643) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421721) (lf 102266124582956) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769429) (lf 126458199326806) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 7969669056758351577100) (lf 2105581) (lf 2105581))) (node (node (lf 33537050976269) (lf 8264843990133075312664) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 8265096207105371308084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690018385) (lf 1130488177992351752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 747680008495218710) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188963496839159814) (lf 3408215) (lf 936857581124190278) (lf 1188963496839159814)) (node (lf 15369412773) (lf 8855473066865280729112) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 125351439925302) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621361844068098148) (lf 1130525563267301412) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1543675923) (lf 117656804573195) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 117658213859356) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 13691076684) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 134706147213416) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 112157300195339) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276699) (lf 981879283881033772) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 1080983764853407834) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 94568200896536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 8855419039062914973748) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 666609718919331852) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244331) (lf 8781623039076013375510) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 972867685371478052) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 10200989720) (lf 10805813401) (lf 10805813401)) (node (lf 13356277897) (lf 12080463924) (lf 13356277897) (lf 13356277897)) (node (lf 57731139018789) (lf 1103503963892465676) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552966797) (lf 3457383) (lf 112711552966797) (lf 112711552966797)) (node (lf 1360008) (lf 7527082315773431414812) (lf 1360008) (lf 1360008)) (node (lf 14027448523) (lf 117660227125306) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058031) (lf 1130534359763107882) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 10469212171) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 8855464092651374805076) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969714099905612644488) (lf 14630469643) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819316910) (lf 918833285130797108) (lf 12819316910) (lf 12819316910)) (node (lf 120410684874907) (lf 136354475212896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 8781623033578455236620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 7674755355251759988778) (lf 4630585349)) (node (lf 87650737709102135901454371) (lf 8265096191712208519192) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 99739700883462732043010058) (lf 13690830902) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273252903) (lf 1130488178931875862) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3375473) (lf 647215) (lf 647215)) (node (lf 102266125508770) (lf 1035913683047727132) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716473473078755344) (lf 12483117114) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1153054011731837136) (lf 134703328591940) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136348821) (lf 837768490630152203) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 1026915279751790636) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 119861129461846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007723) (lf 7231790286609372577804) (lf 1007723) (lf 1007723))) (node (node (lf 120409073885339) (lf 136348502524010) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 837768493851426868) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 1117024657037197418) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 693636809208578070) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3178833) (lf 7969885257028256448574) (lf 188423)) (node (lf 10773348927599370608674) (lf 119856968712216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 42336231399437) (lf 1008926169741606966) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846534) (lf 1130514567479771162) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125901) (lf 112160655638556) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 1130522267685158992) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 12080701492) (lf 118207768879251) (lf 118207768879251)) (node (lf 171527438237720) (lf 7896161321232462676012) (lf 171527438237720) (lf 171527438237720)) (node (lf 123709622509781) (lf 9150666042126304673878) (lf 123709622509781) (lf 123709622509781)) (node (lf 1941725) (lf 7305604284502109274124) (lf 1941725) (lf 1941725))) (node (node (lf 10478020867438799912972) (lf 9150287705672744402968) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15369543875) (lf 8855392017465150701620) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457315920) (lf 134699301601288) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522851) (lf 909809593067372566) (lf 3522851) (lf 3522851)))) (node (node (node (lf 106507) (lf 3391835) (lf 936859780147445834) (lf 106507)) (node (lf 125906229436549) (lf 9150666008041444212760) (lf 125906229436549) (lf 125906229436549)) (node (lf 8117504253868195217548) (lf 126450951569462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355992209000575352874) (lf 137999849750566) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10403094675) (lf 810731504870522904) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 8412679184486756958292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))) (node (node (lf 1677893641) (lf 13690830859) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 123156845821996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 131956025983066) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 765688909446594572) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 8264952076524132401176) (lf 6375612447) (lf 6375612447)) (node (lf 12027664488512300269574) (lf 8486511179185817124916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913040483) (lf 720652914045222924) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 8191075029336124031002) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 8191327230915257237530) (lf 155653)) (node (lf 6375596055) (lf 9150395792063801491480) (lf 6375596055) (lf 6375596055)) (node (lf 13893165251) (lf 8486529193584326639668) (lf 13893165251) (lf 13893165251)) (node (lf 7181459491) (lf 1130496974353940492) (lf 7181459491) (lf 7181459491))) (node (node (lf 42333143932933) (lf 3375457) (lf 972891875701358672) (lf 42333143932933)) (node (lf 10847144912192639614982) (lf 7527046286976412385308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 136347495776310) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1130525563401519142) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 810733703893778460) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 125354795368476) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 981901274113589332) (lf 121510599237781) (lf 121510599237781)) (node (lf 958565) (lf 7674512142180183867400) (lf 958565) (lf 958565))) (node (node (lf 5972893705) (lf 1080980466318344203) (lf 5972893705) (lf 5972893705)) (node (lf 4094124061) (lf 125355869110316) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 9150612004428334268512) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 1071933684510490636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3522875) (lf 7453376409769309945894) (lf 1204359)) (node (lf 10805780625) (lf 837753100688637976) (lf 10805780625) (lf 10805780625)) (node (lf 14027366537) (lf 1026922976333217846) (lf 14027366537) (lf 14027366537)) (node (lf 130307497435301) (lf 1103473178103300116) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828892453707908) (lf 3359083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 58827831894059) (lf 8486313007608072929308) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 123157785346106) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317645164718) (lf 138002265882672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626131) (lf 981879282806915079) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 8486313016404165951532) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 9150621005030519259220) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 972852293282758664) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 17181425824) (lf 1026919677798301748) (lf 17181425824) (lf 17181425824)) (node (lf 9224371956382669815962) (lf 1117018059967381604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 8191029990041315360788) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 972870984980430890) (lf 9463472261)) (node (lf 11476983971) (lf 9150539907251877609496) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 116555346772022) (lf 120410416455883) (lf 120410416455883)) (node (lf 65428391780391) (lf 1130512368188047382) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 7822257242551085383708) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 954875278302806092) (lf 15101206733) (lf 15101206733)) (node (lf 140753663525072) (lf 1130517868967493702) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 7822230218758660702340) (lf 1026919680147488820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 7822257251347178405932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 123159664394326) (lf 1777753) (lf 1777753)) (node (lf 1007677) (lf 8191020978444014092300) (lf 1007677) (lf 1007677))) (node (node (lf 981886983818403986) (lf 16107044875) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 8265060178308352278580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 138001997799494) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391773) (lf 6125039690877872898070) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 3375445) (lf 8781587035567761784900) (lf 1368199)) (node (lf 99517413499043) (lf 9150593950447406153752) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920055308) (lf 1026943867054456886) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9076870067985174806694) (lf 1130496975696117792) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 8855392004271011168284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 125358016593996) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 1130534362313244752) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 131948911968267) (lf 1253401) (lf 1253401)) (node (lf 33539064422427) (lf 9150539918246993887276) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 8855464095949909688410) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952545) (lf 6272631652368769122316) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 7822194189957278826520) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609413) (lf 963869283418030132) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179297) (lf 1130517864806744072) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 8781532972581023940640) (lf 548871)) (node (lf 53328528777241) (lf 963853888912801816) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 125356405981236) (lf 15503843527) (lf 15503843527)) (node (lf 15504007363) (lf 1103490769752735756) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 8781650096957661364312) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 8486276978811053899804) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 16643981366) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1130512369530224682) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 954848891969896476) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 1116978477548781596) (lf 62125695672337) (lf 62125695672337)) (node (lf 9002984002601856041108) (lf 8486511196778003169364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 7969669054559328321544) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929289) (lf 117654858416139) (lf 88520954929289) (lf 88520954929289)) (node (lf 11658617006051033448476) (lf 1080958476085968940) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12765696388194831515674) (lf 9150621011627589025888) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3277119) (lf 8191327237512327004198) (lf 1597587)) (node (lf 1008894837687255184) (lf 8265060162915189489688) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 972891882010476680) (lf 12482723894) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9003074083391570215076) (lf 1130514567077117972) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 3506539) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 98966515908636) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 138003608223792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339658901) (lf 1026915279751708683) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824099) (lf 98967589650476) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 14227947604) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121032793) (lf 5682263784414951669772) (lf 8121032793) (lf 8121032793))) (node (node (lf 50031738740763) (lf 1080989262411497483) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1116991671687888948) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 136354743648356) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 7969759133148945661972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 972881979022753840) (lf 11074117765)) (node (lf 15235113123) (lf 963853890255241240) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532354) (lf 1008923970718318646) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407143526599) (lf 82471627325462) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 837755299711893532) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 963882477557563468) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007735) (lf 1130534361642156102) (lf 1007735) (lf 1007735))) (node (node (lf 30238650343447) (lf 98963160465419) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309015) (lf 837764095804915756) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 125358687682646) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056429) (lf 7231799293808627335180) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 702645108377616408) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 9150503893848021368884) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269340878) (lf 1130480481410842632) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178785) (lf 8781370837496880168982) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 1071964470836527172) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 8855464059666025971736) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 1117015860944044086) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642341) (lf 1130534359092019232) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 85770966892555) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 8412679153700431380508) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 126457528238156) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1130534362850115672) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 1080966172666970123) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 8412679162496524402732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 8855473103149164445786) (lf 136903762043033) (lf 136903762043033)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 774702705905336344) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369543813) (lf 8265123228703135580212) (lf 15369543813) (lf 15369543813)) (node (lf 141302345375905) (lf 1130534357481406472) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326247) (lf 936831192845123606) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 7453250307880231714852) (lf 286739)) (node (lf 10625756950164884652048) (lf 83569997692952) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466157489704943750) (lf 126455917625396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139264581) (lf 1103496267310956556) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (node (lf 1360036) (lf 94568469331996) (lf 1360036) (lf 1360036)) (node (lf 6375989319) (lf 9150539925943575281722) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143398363182) (lf 1130525563669954602) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46731190542357) (lf 1080949679992307723) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 136349911810076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 123159530176596) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 7453250292487068925960) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394325) (lf 119853881704459) (lf 119307817394325) (lf 119307817394325)) (node (lf 1432179319744348190) (lf 131952938975276) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245066955) (lf 15033253984) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8781587004781436207116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3178821) (lf 972870983906361386) (lf 872488965)) (node (lf 2886000675) (lf 9150503878454858579992) (lf 2886000675) (lf 2886000675)) (node (lf 118761216049288) (lf 112157300195382) (lf 118761216049288) (lf 118761216049288)) (node (lf 65428391796839) (lf 81372115697684) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 647179) (lf 3285391) (lf 647179) (lf 647179)) (node (lf 837765199746654370) (lf 963856087936057372) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396644407632502292496) (lf 9150620990736868098106) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792662138928) (lf 1130517868833275972) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136316053) (lf 11543085063) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074917) (lf 963864884029079596) (lf 4094074917) (lf 4094074917)) (node (lf 135804653068439) (lf 981902373625217110) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153058410315284696) (lf 6272559594774731063308) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 9150666050922397696102) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 1071938082557460500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 118754235842608) (lf 13221798021)) (node (lf 55528894275619) (lf 981868288764755992) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1080981565829988406) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 1130496975293464602) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 11068316686594672459788) (lf 918820093004709916) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8855446076609906966672) (lf 9150566957436944203852) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007699) (lf 134703731245130) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546404981246148614) (lf 1116991672695062580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623157) (lf 8855355984270085161004) (lf 8120623157) (lf 8120623157)) (node (lf 53332287332377) (lf 1080981565830152278) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105565) (lf 675616916899020812) (lf 2105565) (lf 2105565))) (node (node (lf 10478020867438799962132) (lf 8412417942723020161048) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565911115702276) (lf 8412670159695316156468) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332690018337) (lf 1130491476527284232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293473) (lf 765694403246637078) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1122437) (lf 3424599) (lf 8191327255104513048646) (lf 1122437)) (node (lf 15369281669) (lf 126454038577176) (lf 15369281669) (lf 15369281669)) (node (lf 114912724033677) (lf 1080989262411497526) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 134701181108260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 123154362793995) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 8486484144393913319452) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 9150666036628746534988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 138004682096744) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 1080976068271767559) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 9150566939844758159404) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1117012562409242714) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 7674611223571009454092) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 810731499434704920) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 9150566944242804670516) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397715736690848) (lf 1130484879725854732) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309867) (lf 8781650060673777647638) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 90166933192740) (lf 1106053)) (node (lf 123705863938201) (lf 7822257240352062128152) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564335815) (lf 9150666023434607001652) (lf 14564335815) (lf 14564335815)) (node (lf 13134604255219359170628) (lf 1130525561656688652) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 774704907479523460) (lf 3178857) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1343624) (lf 7822230220953321111580) (lf 1343624) (lf 1343624)) (node (lf 14027448519) (lf 8855419042361449857082) (lf 14027448519) (lf 14027448519)) (node (lf 131957436235982) (lf 138001863180336) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 83417800140907063963435012) (lf 837764092583575563) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9150611997831264501844) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7674728314962298044424) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490711134356) (lf 1026943867054456843) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248542881) (lf 954862082686631988) (lf 17248542881) (lf 17248542881)) (node (lf 9224371956933029675210) (lf 8855473108646722584676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 8781650055176219508748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 8191264189316566958122) (lf 2483134469)) (node (lf 11208532131) (lf 8412670144302153367576) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 963886874261880886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808365639) (lf 1130493676490096662) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102266259726498) (lf 85769020948508) (lf 102266259726498) (lf 102266259726498)) (node (lf 14027448525) (lf 9150666026733141884986) (lf 14027448525) (lf 14027448525)) (node (lf 140753663541484) (lf 138001863475268) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136283269) (lf 954862086109429812) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025196665124454420) (lf 94565113970732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 8412724221582542372950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 7305577262904345001996) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 136347495776267) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 8855274923874838855732) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 16107044970) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 7231817313704694988822) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3211601) (lf 8191246185913173721150) (lf 319495)) (node (lf 10773348923200854310916) (lf 8412724187497681911832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 119853881704502) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 1130517866014703642) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 7896161312436369653788) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 123158993305676) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 1130525566220091472) (lf 679987) (lf 679987))) (node (node (lf 83573018345606) (lf 12080021515) (lf 83573018345606) (lf 83573018345606)) (node (lf 171531867439128) (lf 8265096202707324796972) (lf 171531867439128) (lf 171531867439128)) (node (lf 14564384981) (lf 131955757547606) (lf 14564384981) (lf 14564384981)) (node (lf 1153058959936815324) (lf 7453178237092054122508) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 88521223397525) (lf 85772107743256) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 9150539922645040398388) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315872) (lf 137997836484616) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195173) (lf 936831191234248726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 221195) (lf 3440987) (lf 8191327257303536304202) (lf 221195)) (node (lf 8412526040113556504708) (lf 131951596797976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 1080990361923141686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355992207350703931434) (lf 1130512369261789222) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 12013707411) (lf 918817891967762443) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 8486529180390187106332) (lf 7449600047) (lf 7449600047)) (node (lf 102762974708232082422267924) (lf 963886875604074580) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 1008922873824018516) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998013082) (lf 8486529189186280128556) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711884953) (lf 136354072559706) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 909804095509233676) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 8412526029114077249560) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 1008905279691817012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181475939) (lf 720652914447876108) (lf 7181475939) (lf 7181475939)) (node (lf 3506477) (lf 8781370839695903424538) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 972862188887408666) (lf 286725)) (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (node (lf 14430036163) (lf 1026919678201331764) (lf 14430036163) (lf 14430036163)) (node (lf 15504023779) (lf 134699570036748) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3408225) (lf 8781623070961850581072) (lf 42334217805837)) (node (lf 10847144912193109417990) (lf 7822194192156302082076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 868406) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 137999850209318) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 810733698323546123) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 8855473069064303984668) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 7969660047360073564168) (lf 958549) (lf 958549))) (node (node (lf 84628054144109948558278664) (lf 1117009264881107028) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094074925) (lf 8855473077860397006892) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844703002698) (lf 125359358771296) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 7969849200743446724620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3277117) (lf 909818391173873702) (lf 1335431)) (node (lf 123705863905425) (lf 8855274908481676066840) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564237449) (lf 102261695397942) (lf 14564237449) (lf 14564237449)) (node (lf 1099008066820260036) (lf 1103486372243030036) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 139275) (lf 3391851) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 810733701947621404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 8486529196882861523002) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 134704133701680) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670547) (lf 981879285827190828) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 810742498040643628) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 126458065109076) (lf 122610110881943) (lf 122610110881943)) (node (lf 136356019618006) (lf 8781650052977196253192) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 32437673631771) (lf 15033171979) (lf 32437673631771) (lf 32437673631771)) (node (lf 2097312) (lf 1035926877187260468) (lf 2097312) (lf 2097312)) (node (lf 15101305051) (lf 15301689444) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 675621314945531924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 8781623050071129653290) (lf 10000343173)) (node (lf 12013854883) (lf 116558433779736) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1080980466318344246) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808136231) (lf 1130514567211335702) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (node (lf 33538124898341) (lf 8264979100320919928860) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948557) (lf 8855392030659290234956) (lf 16174948557) (lf 16174948557)) (node (lf 974965) (lf 1130522267014070342) (lf 974965) (lf 974965))) (node (node (lf 7822230220957683957892) (lf 1026919677798285323) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566636692) (lf 8043618180232095678508) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287348821) (lf 8486529212276024311894) (lf 53332287348821) (lf 53332287348821)) (node (lf 958525) (lf 666609717644263436) (lf 958525) (lf 958525))) (node (node (lf 119859250946194) (lf 16644104312) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973774) (lf 138003608412254) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440925) (lf 7969714098252183502870) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3391829) (lf 8191327254005001420868) (lf 1630343)) (node (lf 125905692565667) (lf 123155503644696) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 1035951066443415606) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 137999447097376) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940557) (lf 3506557) (lf 14026940557) (lf 14026940557)) (node (lf 129753983254668) (lf 9150539909450900865052) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916739) (lf 1035940071595622476) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 999917872787210328) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 442375) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 116559775957036) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509721) (lf 9150612001129799385178) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105585) (lf 7453223273088327909388) (lf 2105585) (lf 2105585))) (node (node (lf 121506840682645) (lf 7895981166252251250712) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758931077) (lf 8855401024664405458996) (lf 13758931077) (lf 13758931077)) (node (lf 123710025113761) (lf 1103500665089097736) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 8191327234213792120864) (lf 155659)) (node (lf 53328528777233) (lf 1008889885857595416) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503909063) (lf 1035926877456089140) (lf 15503909063) (lf 15503909063)) (node (lf 15504007331) (lf 1130512367516958732) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 3375461) (lf 1071975465952804952) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 774704904928591900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 9150503897146556252218) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 1130514568553513002) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190509587) (lf 954848888546885643) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369121227842879504) (lf 10469851164) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002017000365523092) (lf 1008922871877861460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 675614717875765256) (lf 2007253) (lf 2007253))) (node (node (lf 119307817394327) (lf 14362402902) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 1116987273641803820) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 126458870415456) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 909804097522712588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3309887) (lf 972868785957175334) (lf 1597603)) (node (lf 1335331) (lf 8486421091800106762264) (lf 1335331) (lf 1335331)) (node (lf 114362498449544) (lf 1008918473160097846) (lf 114362498449544) (lf 114362498449544)) (node (lf 1099008066820014244) (lf 1103496267847827476) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 837755296490635292) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 125356808634426) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856716849) (lf 16442523696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525703317) (lf 94565113888779) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 837764092583657516) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 9150666041026793046100) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 5903624713299868942348) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85231410240267290920763402) (lf 15301927012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644342851) (lf 12080037940) (lf 6644342851) (lf 6644342851)) (node (lf 15101305045) (lf 1080990361923174502) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 972858889278455828) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 972891874627551280) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 8855401009271242670104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860593524939) (lf 1026938369496236086) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407143526567) (lf 137998776467478) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 33538124849165) (lf 8855274910680699322396) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 8855401037858544992332) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 1103496271471706186) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 1080962874132037639) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691307031) (lf 8855274919476792344620) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 8855473100950141190230) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056413) (lf 7453160222693544607756) (lf 2056413) (lf 2056413))) (node (node (lf 33537051025429) (lf 6862891440528599253016) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412128261) (lf 112162266251316) (lf 46734412128261) (lf 46734412128261)) (node (lf 122610177982670) (lf 1103463281693196296) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211553) (lf 8191093041535610290198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188959098322862084) (lf 3539285) (lf 909835983359918150) (lf 1188959098322862084)) (node (lf 15369347237) (lf 9150611964845915668504) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871749) (lf 15033172022) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551800420) (lf 1130514568150859812) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 936836693155217544) (lf 98965106622475) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4228259887) (lf 8855401011470265925660) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1080976068272013388) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 138003608305758) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233367) (lf 954875276826345483) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178115550791936065562) (lf 9150548925446248644652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272277) (lf 9150621008329054142554) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 7231889365801174908940) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 8855211858086892765208) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 8412697181293080428596) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191888) (lf 666609718516678668) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162411) (lf 8191327228716233981974) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 7969759141945038684196) (lf 548883)) (node (lf 10625756950164884619280) (lf 1080947480969265176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027382981) (lf 1080962874132480052) (lf 14027382981) (lf 14027382981)) (node (lf 57731139264549) (lf 936825696562053132) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (node (lf 11141415048) (lf 810733698457960476) (lf 11141415048) (lf 11141415048)) (node (lf 7449731143) (lf 116560715481146) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 134701583761450) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801155093) (lf 1116978478555529244) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369155862660497424) (lf 810742494550982700) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232775720983) (lf 8486529211176512684116) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 936823494652854280) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307817394313) (lf 1080983764853276683) (lf 119307817394313) (lf 119307817394313)) (node (lf 11732412989545260630046) (lf 136350985551916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8191327223218675843084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 93465468076074) (lf 1409359877)) (node (lf 3422871587) (lf 112160387203096) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1080976068271767606) (lf 1663051) (lf 1663051)) (node (lf 61029942616135) (lf 137998642249748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 3309935) (lf 385055) (lf 385055)) (node (lf 95669055742114) (lf 1008892084880850972) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396716465226540220432) (lf 126456320278586) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792259289136) (lf 1130522266879852612) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516339626117) (lf 11543830572) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074901) (lf 981879282806997036) (lf 4094074901) (lf 4094074901)) (node (lf 135804116066455) (lf 8855419057754612645974) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200461528) (lf 666609713886167052) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 102814874558611) (lf 131948912394247) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 8412553066105004310580) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 131956831289446) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 6125012669280108625942) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1071975465952673840) (lf 1105927)) (node (lf 55528894341157) (lf 8855419023669752184856) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1117010363385823286) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 137999044444186) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 8855355975473992138780) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 119860458373196) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 138002266128458) (lf 1007667) (lf 1007667))) (node (node (lf 84023517546408279848181766) (lf 1116991671687872523) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623129) (lf 9150503889449974857772) (lf 8120623129) (lf 8120623129)) (node (lf 66526426865689) (lf 1117010363385987158) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007277) (lf 6125012663782550487052) (lf 2007277) (lf 2007277))) (node (node (lf 10478020867438799962124) (lf 702645111867277336) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13758931139) (lf 8486457135990288580660) (lf 13758931139) (lf 13758931139)) (node (lf 53332689952801) (lf 1103473177297993736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 7674611229068567592982) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187977) (lf 3490135) (lf 1071965570348154950) (lf 1187977)) (node (lf 99517413499013) (lf 1080947480969691160) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 1117018059967332406) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355992209000575549514) (lf 1130534359360454692) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1812127763) (lf 9060565003) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 119857237147676) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 136353133035596) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 5460866824533992112136) (lf 2056371) (lf 2056371))) (node (node (lf 18143619751945) (lf 1080976068271767563) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 119858310889516) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762026649) (lf 14630600794) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260675) (lf 7969759128750899150860) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 7896017195049270280216) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 119858847760436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746396616225063072) (lf 1103464381473275916) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375405) (lf 1071939182069088278) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 972867686445547556) (lf 1204357)) (node (lf 10805813393) (lf 8043618169236979400728) (lf 10805813393) (lf 10805813393)) (node (lf 14027382921) (lf 131953475846196) (lf 14027382921) (lf 14027382921)) (node (lf 13134604255219359170596) (lf 134699570495500) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 918820095555379332) (lf 3228009) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1400875) (lf 7896017197248293535772) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 119859250413626) (lf 14966989007) (lf 14966989007)) (node (lf 131957436235950) (lf 134703462531120) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657363) (lf 918828887084204043) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 7896017206044386557996) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 125358553464916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7674755336560062316552) (lf 7986667575) (lf 7986667575))) (node (node (lf 972861642219094152) (lf 123154362876000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1556640) (lf 963869282075590708) (lf 1556640) (lf 1556640)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 1071933684510949388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 909820590197129258) (lf 4630618117)) (node (lf 11476967587) (lf 8486457120597125791768) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1008922871206674486) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029808365607) (lf 1130494776001740822) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1080949679992520732) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 131953878499386) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507124990160) (lf 1130534361507938372) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6641530511650192507012) (lf 954862082686615563) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 1080958476085542956) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1008923971389489238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 7453151215494289850380) (lf 1007675) (lf 1007675))) (node (node (lf 102265051635858) (lf 1106026) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235342531) (lf 9150422829054728552500) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034719) (lf 16643981418) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277083) (lf 7453178242589612261398) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3244369) (lf 8191327250706466537534) (lf 581639)) (node (lf 11611185315) (lf 8486511163792654336024) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 1080983764853276726) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071983720075411622) (lf 1130525562596212762) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (node (lf 95119165653132) (lf 8265096193911231774748) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933395) (lf 8486529206778466173004) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 134704133898320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 116553870131207) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 171531867422744) (lf 8412670155297269645356) (lf 171531867422744) (lf 171531867422744)) (node (lf 136903762043093) (lf 136353804124246) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018097) (lf 8781343810401557757964) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223397517) (lf 6641602569237720039448) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 116560312827956) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457250336) (lf 1103486371437723656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 972859988790083606) (lf 3227941) (lf 3227941)))) (node (node (node (lf 352267) (lf 3473755) (lf 972888577166475338) (lf 352267)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1117019159478976566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 1130514568285077542) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 83569997447179) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 1026906484061798428) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 8855401042256591503444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 7674476113383164837896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797321) (lf 1026937272333533268) (lf 2214797321) (lf 2214797321)) (node (lf 1126002723126591642) (lf 1026915280154820652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9150593986187843240088) (lf 8486529217773582450784) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326211) (lf 936825693676109836) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 8486313005409049673752) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504384708614) (lf 8855446060660679245876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7305676349792728727578) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 8781650062872800903194) (lf 548869)) (node (lf 1318945) (lf 918817891968008216) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 8855464075059188760628) (lf 15503777987) (lf 15503777987)) (node (lf 15369789635) (lf 137998104920076) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 1071971067906293840) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1117024657037197366) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 85770967105564) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 126454307012636) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 119860995244116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958517) (lf 5903633718300100444168) (lf 958517) (lf 958517))) (node (node (lf 88520954929301) (lf 14228185172) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094074909) (lf 9150620983040286703660) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844703002650) (lf 1035951066711900256) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 7453367388276404027404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3162431) (lf 8781559997477323096102) (lf 1597575)) (node (lf 15100813465) (lf 102264782405656) (lf 15100813465) (lf 15100813465)) (node (lf 14564335753) (lf 1080966172666970166) (lf 14564335753) (lf 14564335753)) (node (lf 1099008066820260004) (lf 1103489670777962516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 139271) (lf 3441003) (lf 139271) (lf 139271)) (node (lf 90068884478223274941366282) (lf 8855247889082935050268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1026922976736215098) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 138002668585008) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 981879282806915083) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 8855247897879028072492) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1080980466318524500) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1071931485487693832) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 125351439925259) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 98963160481844) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 9150666049822886068324) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8191048004439824875540) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 8781650071668893925418) (lf 11074084997)) (node (lf 15235080355) (lf 8265105198911463276568) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 1117009263874179126) (lf 120410416439491) (lf 120410416439491)) (node (lf 65427854647335) (lf 1130517865746268182) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 8412553052910864777244) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 9150539935839179931724) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 134703462809670) (lf 958563) (lf 958563))) (node (node (lf 7822230220957885309060) (lf 1035926879402246196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691405335) (lf 8412553061706957799468) (lf 3691405335) (lf 3691405335)) (node (lf 66526426882133) (lf 1026938369899003990) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915397509180) (lf 8781316788803793485836) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 1286173) (lf 1286173)) (node (lf 46734412128323) (lf 918833287144243252) (lf 46734412128323) (lf 46734412128323)) (node (lf 123160269373654) (lf 16442679400) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490077) (lf 8191075027137100775446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3424597) (lf 8781623064364780814404) (lf 1122313)) (node (lf 125906229436579) (lf 8486529178191163850776) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301387) (lf 123152416636982) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755045) (lf 1130514567882424352) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8855473095452583051340) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 1130525566756962392) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 1026922976333217803) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 8043744281021662281772) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 125358956118106) (lf 16711885015) (lf 16711885015)) (node (lf 2105569) (lf 7969732107153134878732) (lf 2105569) (lf 2105569))) (node (node (lf 121506840682637) (lf 8264916047727113371672) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369674949) (lf 9150548929844295155764) (lf 15369674949) (lf 15369674949)) (node (lf 123709890961569) (lf 1130525561388253192) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 972865487422292000) (lf 286731)) (node (lf 10625473221738958618640) (lf 1026904284635512856) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 8855473082258443518004) (lf 127008023044291) (lf 127008023044291)) (node (lf 1035953273856082082) (lf 909804098797781004) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (node (lf 11208532105) (lf 8855211860285916020764) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 8412670162993851039802) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 1130517867088445482) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801122323) (lf 1008892087498440732) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369155862660497452) (lf 9150666010240467468316) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002018649834291348) (lf 8855446078252865290324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007221) (lf 6272586614173472079880) (lf 2007221) (lf 2007221))) (node (node (lf 119307280507017) (lf 1026940568519524363) (lf 119307280507017) (lf 119307280507017)) (node (lf 11732412989545260630046) (lf 11543593004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733439179) (lf 1080987063388291168) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 8781559983183671934988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 1071947978162110502) (lf 873787397950718084)) (node (lf 2617548835) (lf 918817893981454360) (lf 2617548835) (lf 2617548835)) (node (lf 118760544960648) (lf 1026932871938015286) (lf 118760544960648) (lf 118760544960648)) (node (lf 1892455) (lf 1103503964429336596) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3162479) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 918820090991263772) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 1035930175990972474) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 16845176880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 1080958476085461003) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 918828887084285996) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 131955623329876) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315284696) (lf 6051198665889813790732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590831888008332066826) (lf 15301640203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 7822257255745224917044) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 1117019159479009382) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 114356189265968) (lf 11074183301)) (node (lf 1351717) (lf 9150548914451132366872) (lf 1351717) (lf 1351717)) (node (lf 119860459299010) (lf 1035945568885194806) (lf 119860459299010) (lf 119860459299010)) (node (lf 127008828350631) (lf 1130534358420930582) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 11068316686594672508940) (lf 9150422815860589019164) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15101206673) (lf 9150548943038434689100) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 1130517869235929162) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 1080962875676033076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 9150422824656682041388) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 9150621006130030886998) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 7674521151578461880332) (lf 2105589) (lf 2105589))) (node (node (lf 33537051025421) (lf 7895909108658213191704) (lf 33537051025421) (lf 33537051025421)) (node (lf 55531042021381) (lf 7896161325630509187124) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 1103464381204840456) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7969741119849947774998) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188963496369373188) (lf 3359063) (lf 8781560015069509140550) (lf 1188963496369373188)) (node (lf 12148056197) (lf 125354526933016) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 1035953265466703926) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068098150) (lf 1130522264732368932) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1204243) (lf 116557292929035) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 9150548916650155622428) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1117004865827848268) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1130534363252768862) (lf 2023603) (lf 2023603))) (node (node (lf 1677910025) (lf 963882476215304203) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276715) (lf 117659287601196) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622493337) (lf 126458467762266) (lf 123709622493337) (lf 123709622493337)) (node (lf 3219847) (lf 7305676342096147333132) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 9150359763266782461976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 981883681927544884) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 1103463281961631756) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 972859989864153110) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3309881) (lf 765702103586127908) (lf 548899)) (node (lf 88521223381137) (lf 1116976278525100056) (lf 88521223381137) (lf 88521223381137)) (node (lf 14564253893) (lf 1116991671688314932) (lf 14564253893) (lf 14564253893)) (node (lf 55531981545509) (lf 1130517865075179532) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552835717) (lf 3539301) (lf 112711552835717) (lf 112711552835717)) (node (lf 11141415048) (lf 6862999529118679597084) (lf 11141415048) (lf 11141415048)) (node (lf 7449862223) (lf 9150548933142830039098) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 138000118644778) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190509573) (lf 10470088732) (lf 46731190509573) (lf 46731190509573)) (node (lf 1369155862660481040) (lf 6862999537914772619308) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 48934106488855) (lf 1026937270387376212) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 74773770403848) (lf 8121147447) (lf 8121147447))) (node (node (lf 720660063086346376) (lf 14630838362) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325103) (lf 837768490630168628) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 131956428636256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 972854492306014220) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 7969849217236121141290) (lf 2483101701)) (node (lf 6644097059) (lf 7896161310237346398232) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1117004865827602486) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029942616103) (lf 1130534358286712852) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 3342703) (lf 647199) (lf 647199)) (node (lf 102266259734699) (lf 1026906483658768412) (lf 102266259734699) (lf 102266259734699)) (node (lf 12396716473473078771728) (lf 1080966172667363386) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192107217) (lf 1130525565414785092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670533) (lf 11543085067) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 1008900880973873196) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 9150566962934502342742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 7010429357724455305228) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 131948912394251) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 8486340042399976734772) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 136354877866086) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 6272586621870053474326) (lf 3522841) (lf 3522841)))) (node (node (node (lf 73735) (lf 3539277) (lf 1071978764487606320) (lf 73735)) (node (lf 10773132750418740527108) (lf 9150566928849641881624) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921869) (lf 14362001462) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 1130512368456482842) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125925) (lf 9150503880653881835548) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 8855446073854818779212) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 12080021511) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120606745) (lf 112161729380396) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769369) (lf 14362165334) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007261) (lf 6272586616372495335436) (lf 2007261) (lf 2007261))) (node (node (lf 10478020865789331144716) (lf 8855139800492854706200) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295802051) (lf 954862084163272756) (lf 14295802051) (lf 14295802051)) (node (lf 53332287299617) (lf 1130496974085505032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424547) (lf 7969759134248457289750) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1253513) (lf 3359067) (lf 7969930299621600002122) (lf 1253513)) (node (lf 125905692565637) (lf 10201415704) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132676) (lf 15301640246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355992209000575549482) (lf 1130496976098770982) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10134659219) (lf 774702701744422923) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 8855446047466539712540) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623812) (lf 8265105231896812109908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 1117004865827602443) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 9150593961442522431532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711950553) (lf 9150666044325327929434) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 8191120057635816423436) (lf 3285391) (lf 3285391))) (node (node (lf 4228128799) (lf 8043591147639215128600) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 8412724202890844700724) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 6125039693076896153626) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 8781650068370359042084) (lf 1335429)) (node (lf 123705863938193) (lf 8264979098121896673304) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 136351522422836) (lf 14564253833) (lf 14564253833)) (node (lf 13134604253569890156580) (lf 76974069186572) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58826892337187) (lf 8264952078723155656732) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040730831) (lf 8412724206189379584058) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317645164718) (lf 138001997414448) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190675) (lf 954857684640038923) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 8264952087519248678956) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1035944469642133588) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 936823496263729160) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711134344) (lf 123152416636939) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2097342) (lf 981883680853508148) (lf 2097342) (lf 2097342)) (node (lf 9224371956933029609626) (lf 126459138850916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 5903633724897170210836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 936842187961401386) (lf 4630683653)) (node (lf 12013838499) (lf 954846691000483864) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1026937269984591926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 56631493189671) (lf 1130496975025029142) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 1116978477548355612) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 136351925076026) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731837136) (lf 1130514570432561222) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7822122132367603810436) (lf 963869285364187188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134152566751396) (lf 1116987273641377836) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061472918) (lf 8855446079352376918102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 7674512144379207122956) (lf 2056411) (lf 2056411))) (node (node (lf 119857237680274) (lf 868363) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161633475) (lf 102266661453876) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 136355548954736) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 693636812966674454) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3293521) (lf 8781623061066245931070) (lf 1122439)) (node (lf 12148056227) (lf 1008889886529028120) (lf 12148056227) (lf 12148056227)) (node (lf 1495239061920104460) (lf 1117012562409111606) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108012517094375590) (lf 137999044902938) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 129753983303844) (lf 8412670146501176623132) (lf 129753983303844) (lf 129753983303844)) (node (lf 6107619411) (lf 8855464088253328293964) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 138002668781648) (lf 2023669) (lf 2023669))) (node (node (lf 117657945956486) (lf 116557292929078) (lf 117657945956486) (lf 117657945956486)) (node (lf 1531963) (lf 954857686116761644) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 8486511200076538052698) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249018081) (lf 6051252709085342334988) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 774702702415675416) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 8265105214304626065460) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401054597152) (lf 1130514566271811592) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260709) (lf 1071939182068629526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 614411) (lf 3490139) (lf 8781623067663315697738) (lf 614411)) (node (lf 10846928735012479320070) (lf 6641602571436743295004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 15435874358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 1130517866820010022) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 1080947480969019403) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8855464061865049227292) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486509076) (lf 9150548947436481200212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007157) (lf 5534689829625983565832) (lf 2007157) (lf 2007157))) (node (node (lf 48930482233353) (lf 116557293109332) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124085) (lf 8855464070661142249516) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 1026943867457142880) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 972854491231944716) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 810731502924365848) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 9150593965840568942644) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6913024035) (lf 1103473177566429196) (lf 6913024035) (lf 6913024035)) (node (lf 3178801) (lf 7453250302382673575962) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p35670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x287428890c30a623b2a861c485075e01741fc88370ed6216425a86af1de5287639f82210b8d06c6229873f21d611bc2348ecb1d7a3b8c02e8487075206c477784a30b9217342e785112185211e46b88368363121c02e81ff01761e743d0876b0ee6216441d84b30b760fe2005ceb1058638840f18e3701e60ba403e873f00163b5c875846f08d23b2c771805d090e06c477781ff035e086e05d87b911b21e7a0d8c73f21d6128c2e485e30851002e75882c31c42078c71b80f308a60ba403e873f22c23b8c242800b22aa3bbc10d88470eee1ef40d882a10432294a10dc07d0e821cfc21e843905420ebc50e8ecb0436438a005c1af0f721ef43b787770f3e211c05d800b08714586229873f218211cc7778ebd229207fc8b64a55a2c63ac405a873f22c23b5c06f8ee321823bbc8b885811c9e1d2c3a4873f1d620c2c06b8deb03161aec52a5161816a456474c87410e7e0e640638eb1089a0b0c06f9160a2e316e405480a7016a456474c807d0e7e1bcc3748149228245bc0a787ad0ede1ee40d681af0542160476b90eb1d96150428d8d56a2df1d041a6839906063a1a8b6c3ab035e10e43de88b3108d45ae06d820f017645343e551678e821cfc0e051638e920e925b8c0f702b52d160a7827f124b1ec445987e69247053c03482a38f56072e46b8784816b456474c873f0e82458c5a28b710546249449180b500fa1bcc374916b22ce02fc0638eb1228e072c7718e6b21823bbc8a4915101ae37ac0c5842702be107429b516b8e920e94727916b22b23a6439f874122c62d145b882a3124a248c05a807d0de61ba475891471dc643040758eef0192126c76585410a362d9a8b5c73f22c60c0c743834d1669458e05a91591d3201f43a0873f12662d445c782a322ce02fc06383031d0e3ac45a0914703963b8c73590c11dde458c1a68e4ea2d323a44605167a2b23a643a08b51171e0a8c499807d016a3ac48a38ee3126a1d2439f86f30dd20e9486080eb1dde03248a4849b22a23b2c8b38e4f0a82146c5b751598e8245628b3c0cb00c23ac48a380d101ae3b8c7108deb0086032425d809ea2c7452439f80c705ce0c0c8a98e871d62398402d91510b02451c06891631dad4596234844ca2c711348b0cee308d238828a0c0ef01ea45028afd0c11dc545763bd87e8914b237c452515b8fd202ec3bd87a4a2a71d0439f9152a2b30bfc15b5157a1823bba05ac741016a0e62543c23304fd02d639f80c706060bfc8aa8e871d623a6477782330b9202d405780a90e7e455c1868e610ffe07cc3b58e6b0fda088415281ab034a2a1a8abc7410e7e07040e2822101fe39ac0fa8e4ea2ab1d0439f820303fe393c730915381fe07128a8c30d229f02ec3ff914d91ae1e728a3c73f01be0c343ff876b0f3a02ec2428487228d072e3a0873f01b60c343ff88050ed61ddc3ce87d10176452477785c90b9e084c0e381cb038239820e5c1c70392072c71b8e212297012404d51498e7e124c24791479d9643ac76b51458e82030c1cc51438e8222f605f83988f031e0445e5141a272398289dc74d0de61b8489d513f895e11da89ec271067d44ee1f38506a2731d0439f81c48e671c341f085b30a0d091e386855d0e65091612282470df9440e2db9102a26f1c242b8872ea26b088c1d247838f062352899c077053144c610383a4a25f082c2ed512d8352074a891c4d1019117763a385dd22462372895c7090eba1cba894c241005d449e0958709064a0d02892c8652247237c44250d38e1a13842af85b5025a1422405c74721a6202a890c70d064a04cc1a0511f8e42159c88ec7612221231646286dca2371f14433c8d110cd446607583a4a22f1c2438f8730a22b21fc4458820a227218c43bc8e910ed4446384872ea21f161c886c6dd10f62344462510b90c621be474886ea21323444055107805200ac307510584960c0415a5103843a023c0f651018e3a15340a6851ca1ff0bfc15950fd85fa0ad287dc5b30d060fb423b50f9919e234444350f78e1618943ac8506847f08fc11e837ca1eb0de41be823d21e70bfc15a50f18a6214a408450ef8b5a08aa876c5af045514fe1dc853ea1d712841dc8450867f1c3c19f4ce7830e337e07b813c99bb337466f86650cd633a266fccf30cce339a66ecce119be19a466e50e98622439e3f088d70ffd0df63a0837ca1cb03042e450e3894e14c42e250e1818208aa86fc83d21bb22cc3d850db864a0cfa86cc0c5005d435e381862121ab1d1c44890d391a22382120c23f04821bf2868c4a308a1433e25580c88e6b1d8439a50cd81ce062c1154de78afe43046f350cb81ee04fa864c5af090115de2bb8734a18f1c2439a50c58e8232e2861c3f9096620dc2f5c8d710b114fe25084488a7314fc37685388bd317ac2f4875a9bcf377c2c08de6a17b0ecc85e50c18bca42fe24e85c8a17b119485dc4990891099e13c8267005d42e634386f30dca42de2db875aa16b1cec21b90b38b0a42c63a38877215f23a446d50ad86020ada855c243056542a6466888f91be223a853c7470ff222fc47150a58de61b94851c687214316bc3ad509f8e7610dc2c5509d8caa424284dc4bf099e032284cc107037d425e84b8d0f0a8e34fa84bc54b0aa233f284ac4e509ce00ba849c5731401424612182fd0519423e39d85bb09be1612396c7010e59) (ReplayFast.packedGroup 6 0x8b415d4e6180ee018437986e9084e14dc0af4e558e8245847494e4181be029c1778e411d063b6c70384270fc23b9c776876b0e561aac44d866e9c83037c05382ef0e921bcc37486e10eee381c73f8e7b084e3a143988e810a6e1cac2898d4e9c0f08cc140477781be02b405387e10fd21dac3bd889b107e1ddc76184271d8a3b2439586ab0cdd1dde1fd83ff0752144c3bb8423084e3ad23bbceb3084a3b6221ecb45001639e402d82f922aa381c73080a501961ddc8a991731caa3a241198299087a3a9c06e8e65031639047558eaf05021fa43bd883f1d463a7c1fd83ff0752144c74d84251d513a8e73c8eaf0e7e1bc437490eb1d46196c33985811ad139068a9806105f2016c37a8e41107e1dec3f482810c8a056c0af8e9f01ee43c2720d15500b6451c25384a31d3e3a8c3228ddb875e0fea21ec0430466454c72a82f91bb61f8c3f4876f0ef610f441f8eab093a455402d873f0f623a8c2e6916d0a223a7c32283af0801376e17c805b22bd10f68aa87ef108645343d88ea30ce61604153843d057a114c04f47b18e7e45923bbce610152381c0058b451cf20be402d8e4122e63a2411991571bb603547328eeb069a395413f80f50fce1ddc3d8816f029d455e5a28e790016381c8b98e890466390473080a905f2016c3a0873f22c60d341cc8eeb04fe031c72a87e701ea1ddc3d8814f02ae05cc2888ea90b9a107c755851b1d3d44e61d7851b080139867038b451cf2002c89c91731d1202d406391711cc2455a8b8c23305f2016c39f91531caa45c414086451d3e43ac751867322da3aac8bac5811ae945b639f916ca2e3454c72a915505f2016c39f87e50fd21dcc3bd87a1107e02ec8b881ff1cca3aac86091471d4d45ce3a0916185fe0adc16a8292a2731d0403d807d1caa3a2489c82ff00520aea8abce4122aa0be402d80bb0f421dcc3f2834d00b61d0413f8a87045a3a248a4c2ff057539868b88e611dd63992703c00b22aa2d1473c82f900b61d0439f8a1d1c0e456403c8e8922ae458405d8399018e45c473291491c82398410191671d5645be11085c8a29308cc17c805b0e7e454c8b78e551d3e07fc3228eab050243048a48ea6a2e307cc0fa8e5522a639028b7c73f22a639540ff8eab22db14c42e6516184660be402d87a10ee61f948afc2811d5f18dc75751579c0e2d1473c800b0e921ba437080d3019a3a9c6ed91570e623abc21386371d521cac6db51578de21ba432d51558e7e124424a8ea321d63a7a8a6c4970932126c7518e9f0ce60ebc2c0843ea29301e424587e90ef620fc3f1876f1086451c25184a71d463a7c3398457075e10ea8a3c48b00b61cfc2e685110a623a7c32283fe9dbf1ab43558edea28b05bc6f5400980fa0b0c0688008a28301a4001814ea1c70c4c05d50c3810e0c343c98ef391b22002771c49901913b2e75880ba9d0f3a1c05d47af91921eba758c7af1d3323243d04e878f4643740a743138f4a0c4c403c77b100d39767438e5d040638e2743c1fb03fe392273ac00707f50026177873f061a45443ff800900b201743b58e3f1c861fb487582a70ce63912735c07b00fa394a6f1c0df01ae378a730ce5503f63902727c1e3229538de421843a8f57235c3d54deb80d202ec8a687848f7b22cc3de4b45860602d63a08398801702d4005874b0e820b7c52ac2ff0731072e175805b22a102d63a080b5034b0c0c1cc40b59cd629540058eb1016a37ac16a8e991d0e08cc02d8e37057a06920d3c1cb0fc1069606b81c722ce3984174807d0e7e3b2c3b587ed054a06948a391511dc645248ab40b594aa002c16a8e991d0e08cc02d8e37038e459c730804b016a027475882e900fa0af43a587490e821cfc7358b450456130c77986bb1dc61abc8a381a7034a326a5a2c05b02c6062c7279141069a07ec5a24e6b9cea39aa777c1fb029d3bae0ee91669d97035c75ec7ff061938de52a800b1d623af46f580d700ae39d473582d51d320ba415e8741228a0e641818e8704660c343ff88030ed61dcc3f0878904fe0d347278ecb02b603dc71b803502f201a2765c05702c6061c03480351c6d3af673a8e6b14aa002c75882d51d320ba403e82bd0e821cfc37986e9051e3a1c1198399018e3af40c58219032a089c7278eeb0b920d34777853b0a2a2aca75ec05b1de6438c3f087e90ed61dec3ff883f061a02b406f8ee30846107475e8ecb0752430a871c05b00be09fc140834d0c72393c765915302be14c420e8e611dde3b8c0ff9146a18718e41fd4ed791ae1f8273ac20722c5388646c87b894ab002c50ec74b0e820b840d8c2e505fe06c205ac00b0e961d0405f80b505c21eb617281b1847a0aea05ac74901c60e92005d1591d3202d48b18eb10586388407191591d32458c75882e9016a0b0c71082bf1cea012c03e809b013e078c71b81dd1cc206c40e3800a83633ac43a6874b0e921cfc37886e902f605e47758deb084e109477986bb1dc611dc20f828f0d5e037c0d88ecb0cb23a1c31c8d6a801702d48ac8e9922c63ac41618e21057e39d4025809b03c638dc04f82e900fa1cfc0798a550016393c02c81fb22de053c3d687af0ede1dcc3dc87a1035e02ec0d891491dae3bbc242915e8017295405a91591d32458c75882c31c420afc73a804b0136027c22982e900fa1cfc00581b11dae160477790c11dc6)) (q (ReplayFast.packedGroup 6 0x6bc73b867322c602d4063863b0012380477586bb0cb63a1472886ab1b5a35c465b86330c62160c1b38363055118ee39f81fb04063944741916f22cd06be17f80b4814f2d143a08695014e2d140d7863b0c8639f23b9c8d90f25190e5a2800b0e7e43ac73d86351d09190606f80d11cfe1ec4700463d85862e3a31dc00b014e06bc39f86370c7643ac76a463b8016191431b8ec8835708cc02d873f1ae206ac3b581cb8ffe0c520d7d153014e2d1400581af1ca218dc72f41af801606bc0538b450c7a19cc0e58e8314aa39ec320863b1b8219cc3a08d6b0b0637141b18cb88c7b002c0d78673014e10f4321863d0c8a1dcc41b82c11ad6160c6e18dc58e6e0aa41b390c49b87370c52a8dc485531b743a390af118106ae3ce87ed017606ac1544d6b8e7e35d241bc6370c7a190c339874b0e7e1cdc5c78d75218a0b7c134826d0b060d9c1278c191b4a1c1c30e86dd22d222323b9c00b035e19cc0e5c73f22e906be8a98e6b014e002c21e82ef168a1cfc73b8e5300b6191474590eb14aa1dcc7468e93092207fc2c080bb0f3a1dac3ff83150d1a35d2053d153001610f41778b450e7e029c8758a55039620dc73b8e931ca63a3424b807f0ee6016c52a8e9303fe454452a8e930b0207fc03f805b035e02ec3b9c0df01ae3a3c20e8dd6835f0af403f805b0f3e1e843b787730f72210c3f282810026005c8a181af0872071c22980850142380a41bc7410d2b0bfc15b82bb04ba0a4a0e5c0a714aa454c005843d05de2d1434a81cb0ce626d472888371d0526d603e805b0466381c15387e311b21fba41bc00b168a10f40538695039619cc39f86f10dd2160432d8d68839701f452a873f21d6454c72c8e7d1da207fc24b81cb01be035c767841d1bbd1a5603e8a550e7e43ac8a982ef057a0afc16188370d5a1aac18586951cb239f476881ff00b6381c24b915a93233a643f246958e7e124433989b50d2a016c6b589908d2b124433986950ee61f947038e84916308841d2469591621a524dac07d1c3639c47418edb0096016c072809f1c0e114c23987e31d6e1dbc1d58e36906f29548a982ef106e1244339868f11621dcc3f289b51d0636ce02d8e06936b1d2c3a486bb0e7e26d46b88e071ad71604728483785860afc15e807d14aa1cfc875915305de384472c8e7d1cda3b4402d8e070096125c0ff87e30fca1dbc3b987b90f4222c405d868f01be0a8441b8ece94ab129c8b648378e7e43ac8a98e5905de039424d809b22da071c768849703fe02ec0d680db01e6399c7278e2a8f231e7446b87908ef7013404f46f38086026a189c043008a07ba053cb4514aa1ba43788663001610f4177874b0e92029c50e91590626380c73b8e8b01a212543bd8dd700ee1bcc35f8e8f0d5a398c53846f38e9a1d2c3a486f30dd21b8421184270d763a5c3978e910a0e1aac6908a710aaa36ca3bdc0331cc201b41408785002e1dac41b83fa8627454c0538a1d168a1ba43788663001610f417783130ef635ac6e582c31711372e52a8e011c1a372c70384951cc135ae03b8e548ef71cfc06d80d701a237f46e590c11c810c4e18980df01a2385a053cb450dd21bc43319153087a002c0538e6f1cd635ac3bd8de306251dee3bd87b189321ec23bdc2ef0e7e395c3bd80db01ae374c6e88ddf1bce19cc6b44e578922125475f477b94aa1d0439f877b1cf6395c75f8e070ce61f946578d690ee606ac73a477b9cf2381c3f48e610ef6377c41f8dda9cf31d0439f8e511cfa19cc1d78caf1ad20fec0d5877f908202ec3bf87a69cc31f843f4876b0ef61e1441f8e609ad72d147378a550dd21bc43319153001610f41778e771d16375c24a80d71ad602d406387b11d1a0ebc1fd8837107e1dac3bd87850fd201b400282809ceb1e8405d4d6b8e961d2435f8d6a9cdf1d0417f82b705aa0a426b5cde305de1d0439f8e6b1ca63a2c7478dd7092a1ab46b58cb1035639a605d879d0f421dac3b987851076398673a806c814f2d1437486f10cc6454c005843d0e961d2403b80a71caa398435f8edf1b693996464883a9cc71d2437486e10e6236cc1aa8c7a9cc301dc21e8b4500161d2c3a487410846109c35d8e610d56458474b4e618dd21d24370872f0e9a1bcc283874b0de218943a08a711b3634846d985551d223ba475a82ff056e186416a8e6e9cab295437486f10cc60bbc3a6874b0e921bcc37083130846109c35d85070e5e39843558a711caa34846d987ff0aaa1dac74087e11c0d398652a8ec91d763a1424a83a91cb7381c1fd87778fd2220441f431380fa295437486f10cc60bbc3a587490d7e1ddc1898e070fc21f943b587730ffe1e8472a86ad1d86396c76d849503fe02ea72ac7411b5a32c41508310862701f417787411cfe3944741848b0d5a07fc6d68cb101760a841894a5580b6017473d477780fa0bbc3a0873f0eee122c3568dad1ad632c415083110ffe1dac3ce87e10176381c0d58e508eef1cfc73f8ec31c0e125473040a781c22d1437486f10cc6002c21e82ef0e7e029c05680db01be1ddc52a8e551cfe3b0c7038e618fd21dec41f83fb07fe0ebc2888ecf0946173272ac74b0e921cfc24e90c10d761ec47348e670d5619cc6d64a5580c21cfc52a849d2182032417f8e6294ab1d0452a8e8e8eef037c05382ef0e82390472a87771cc23a3c73f82ff0502) (q (ReplayFast.packedGroup 6 0x1f6411c40198efa00623bcc77900311dd63ba80188ee31dc400c476d8eda00623b4c76900313a5e1b281fd05e60e3a72bc05b1cad3a4e07a80591ddd03ce0f980f294ab1cec52a4e918e3e44da123c721048d1cd638487348c4f1c2c31343438e1e0d0a747c06321390a36031828c86f31d041bc45098e1a14222cec73f0b39167e39f859e8b431cfc2d0459b8e7e166a0adc06102b5057e030815e82c301840b0415d80c20572312c70b0c4918b6385862c8c531c2c314462b8e1618aa287c70d0a1d142e386850a8a0f1c34283450d8e1a14321a0c70f06810d1638783448e631c24398437b8e820dea1bbc74106ed168e39f85a29d1b1c3c86d4b7180c64242413c3070c81072646b88270725061e030818716e103ce03d80f3039206b23fcc8bf0ff1370e071809d0136370c1154e8b8ece4282744c0610316056a742c68705bd1cbe2b387210e5d1f961a487e49d071d9c1cf47ef9de61fba6e1c767214501c606b8070872b370c1ca4e818bc608aa209c065082520a63d788289bcf17242e584e90b4120b6440882c9ad7035c6f347e585ee016c3f247e99ad61fa2543c753073d248e1a689228fcb07f41b28a87072a1f944648828909720bc4254e7f898a11da73ec02b07e939ee07c802e9cf3103429e4e77830208523d1c3010d4902ee3d180ba9ce315e42fa4e6f89360322736c49d01911e463c8808a9cd712a40644e69899a17d23d4c8b30f51399e02b8dea9cc71ab425a4e5f80fa002a72ec8470f09396e71088389c7f015c71f4e598d5a0c5221ec7490e9610f2708c3af1c2126464c880ba9caf0bc45434e559072210e46c88428f3b015c05d879d11ae1e1403680051bed20ee026809c8f4302ec758815080d702ec3ce87a111ae23243c2883b00d6001c1fc443d860a10f2729c057000e01b2728c5cf096d393e1a789229c930d3c0054e47898e0322722c0330115390e0d587f09c83035c2468e069c7f0c548738a869bb7121402b8dda9c7b015c1fd4e3b81761e7446b8859096938e601384509c6f03ac1d14e2b8996032270dc30105751f3620d853a8f731ee446c87cc8f4f1e9c05d4e1780ae05a40a84e118ce610fa706c5d50bd5381e02b8e688eff146c249877f07fd380e3ce80ba8f131e2446488030629380602b80709bfb02ec3ce88d70f0a01b228cc519055137de8ad82809bcf05bc4914dc39b8602ea6f1d0e70629230e46f88c30db901a602b80689bbf06ac4014069806e01a26ebc16901aa0bac4914dd380ae01aa3e6c7cd041d374602b803900d5372e2ea84b69247015c6e288810fd209fc00980051245371602b878d0f6645024c8c9910509370e3d1882b916620aa6e0c7af0f751fce44087f29b5b0184292815c9ae308f41704841905e21026b5c8810f7d1e463c880ba8f3f1e7c05d45eb817612dc2f5879c968b0f64133479580ae0334043806b03561e52152c3650549295626f85bb0b0d233e03e82a49037237c40d479b90c220bc3cd47998fe622043cc487984860bf415d48658fe600644408778906f1d1c46688df11b9206634586628f071e0c43547ed91be21e23f0c8d1119d1e963d280ba8f630e341d0479391be219205ac0b50edf1d241cf476b94260d5c5d347378dc20e92379c30700111b860718e4e8d2b0c1c1cc464381d6190624f80c88c7712ac2e440b580120c1c05a463181c21bca21ec6c30d41072e2f0853c835f23243f241ab91921e22053c169041d002e02c80bb1d62055a004cb45001610f405381ab035e39f439f90eb1cf6125471e80590c820bbc8b180b5018e0bfc31d8e77001201f470080bb0f621e7473f876b0d5a072a0d7c1af014e002c21e82ef168a1cfc37886e900b602d406382ff0c6243ac2288663074e190c7218e3f092a191472d46438e7e43ac1a686430d2a3a2a321c05b05de2a1c3f0876b0ffe190c06f80d10dc21a563228c7e8c632d1405381ab001610f4722834d0c61190e1778741061a0a8461546318e961d2437886e90d76196c3188ed48b0723a440c41af814e160c32181af1c7d190e2c181ab168a002c39f86f10dd2190c87586630d2a06bc73b46958e7e43ac05a82ff0d2a3a2a321c1af1d19160e0d580a7001610f41778b4500fa458c8a185831c8a39f402c8233069a2a1c3f1876f0fde0a9c15e82bf058639b47088e4f0096026c71582190c85160e5a280a70dd206ac005843d0e7e1bc487586630b051a56322834d18f1160e3a587490d76321434a834d0b051b8639f90eb089a38342348ec28d2b1cfc73e8e8521d61aac73d86351b5918f615387ed0ed63af2319c7ef1de60c422c1c74b0e921bc437486bb0cb6393435586371b5906ae2c1800b0922029c21e873f22c6450c05a80c705fe18cc71f8673035600246fb8eeb1c721a5415e82bf1c76012c04d82210b9239242c0863d18b51a5633982ef106e26d231ec73f0dea1b8410c81e314a60d041a88bee8357002c0539163016a0bfc3198e3f0ce610f40d58eeb143a18f46fb41ab8152002c0539163016a0bfc3198e3f0ce6160c248807f087a0bbc3a587490e7e38e472e90c10d7e06ac723464382ce284a0d5c6ad035518ce5a280b505fe160c005843d069a1d2c3a486f10dd21aec32d8c850ce63a5c318c6ab0c6e31ea2c1c00b0922029c21e8b450e961d243a0873f0e6e1bc43748dc11c7a) (ReplayFast.packedGroup 6 0x3e40de4141828e00740a0520d87c618923e1c7c31109482e28392098dee1892903c4e30e6548162718506a4071d843ad520181ca134a8ffc61b23fb224445351fb8eba1d6a8fcc67d0d8547de072809ea3eb21ac46d51f38e4244428f8c5a709c614228f7c2270ece17d28f6c3e10a1947ae3c9888f0c361b5c27b51e989c614328f3c325068547961928340a3c70fb428646799182228c33c51e18eca1aea8efc3e723bb138428551db87ce143a8ecc2710689475e3b385ec9cd31d8c73451d580ee06828e9c86709ed474641288a90cf5473e2708508a39b228c3fa51cb8cfe3a8a8e4c56d0a0d471e1f6862aa38b150c2f6481d90ce20728e1c5ab23794706451884ca37f22142ec51bd837216728ddc3e721ed46e6304802ea36f15a48dac077086546ce43384f8a3631d941d251af8f921d1a42dc83510b546b61348e8ca3571d943ad51a9826e14328d3c6090c0e00ba8d2c8a31181468e2a884f909ee042c1e281f10902081c25785dea343138c2cd519f8dbe1d6a8cec12d0a11466e08c81d6a3331ff416851978cd61cb28cac56d0bd9464e2c187c0a3231c2c3ad518f91820c742c1836c906f20dc396518d90a621f28c5c32506ed462618e836ca30701fc03c9182a30f01fc03e9180a30b1f8445351838962117a8c0c5fb0cf545fe3b3875aa2fb13642c5517b85fe0dcc1cc517980b620fc732915d1cea003c140517780fe124444551758b5216828b9c77310713df606c80cd01ae3df28b8c3af0b2b0fec72e806c843f129c29491550b2a087c2e2516f81d639b28b6c0590a36237c86f8156871f0bb41c751698072459e06b806ca2cb00e41fd91639cba374a8b0cf8f0c8a3e2a8afc0430139456e07f8e88a2b3170c274859aa2af03fc0de51558b2a42628a9c0c1017e1a822f9c34b029d17be2f987530bdd453627485a50b7e166a292c15b02c214940d0514781f2076c0de51418e5619ba319c2bf046218ca328c02b01f603f4209864b8c96194437e51398c1e1bf21dec34f1d2d0eee1de83bb0df944de0d38280a1eb22cc43d8584a1df109c0cd50ed8dd61cc2874c80b0675436e76b90c4a19f1e3c43084b6a18b0d2472b50c380c20322857c5f90c3d428e06680331ba542862bf81b2a13b0d940fe81ac9d333a640435091827e051c07d833e9de7156c27087329ddf0ea41fc4eed8f0a3802775c0f702c13b26030882686d33b241b44ee985023b7e00b83fa9db712ac75f4ed985d618dc355868e9dab0c1c8674ed1893a172a755ceab1cad3b3e1a68e9285b70b6c3ad4ec98b062302762c2eb0c6e1aac87482809d87146c0ab4ebf860e1a8a75ec75107493aee091825f005d1ea640383148eeb1ea43ba4eb78762104a75ac62f0825380e31c8e031b653ace24d84129d63031c1cc4eaf81ee056a755c7e7102a0d62754c4cd0d853a9e1838e6a9d471314361463385d218cc1534e9fa1aa187a43ac30701911b7643a86dc9d371eac7494e998f2e1f441074dd78356380231ec2c305d201f46eb80050c793986243888a9c8b05e46e94e43861a37dc4014e4181d608aa3f8c2a31ba50ede721806c876b0edc1da86fc8fbb0e6c3ad425784ae1f743f84e3f91b622242ec4e3d90aa236a6e1c04903c6370a70bc1631c0138461428e038eee0fea1adc72b06b520ae4158e969bef06ac036407180ae01c231ec2e90c79375e03c90c28f2301e43c84dcb80b637da4c8c05b132126d603f8e4091d30bac71f48e780ba3982152c07d054923962448dca91c70bb418a48e180fe384246fc48f22711e5603c879491bb1d9488b48d98b6e43b246bc5b521dd23463a090f4919307d470b48c783ea375a462c4871c7922fe03c8e44916f0bc44da45778e1215da036c05700d901be02b806e8cf31ce433c467b8e7219ea33bc7390ced19d639c86748b131cec2c445858e76161230fc7030c3d06b603d81ac84ff016c13f408b80f2022a153c07d054d06ce03d81b287fb01741fe43fb80ba0fea043c079010d10ee03f843a87f301741fc440180ba10021ffc05d07fd0a0e02d8282850f016c143428180b60a02142c05b0509055e02c815682a301640a8415380b2054a0aac05902a9053e02c814e887301fc21c408980f2022245ac4b108b90cee383833a89f71c1427d44ff8e0a13fa27ec70509f913e638284f8887f01fc21f43698e7a0da22c5c73b0b15161e39d858686db1cf41b6436b8e7a0daa27bc70509ed188638186208c371c0c30d461d8e061872397c7090e5d22ce46888c48473234411c487391a221ca448c8d1112122be46f88c6909f237c42747c391be1f0a3b8c8c90ee12276464889c8fbb23243ee488b91ae380a3b4c8d70ed120c646b88ae8efb20c43be48239062208a408c83110211ff641887fc8f9320c43e447b790621eda444c88b111121fe445887e90eb222c43a486b911621aa42ac88b10a91f1e44587c6915322fc4544899917e2262429c8bf10a5224e45f88928faf23a43eb48a391d2228a417c82f116d228641788a090c320bc4304881910222d244fc881113d205e4408816871722cc1c54815916620523e8c8b30fa11db646c876c906b236441a47db91b21f6a3a3c8e70e8d236e4728746918f23743a348c191b61d1a412c8e30e8d1f6647087468dbb231c36e47d791821b721c5c825071508e63eb82388efb)))) (q (q (ReplayFast.packedGroup 6 0x25da3fec72f12de1cd42b8857b12da49ac47d47f78e0e01e403e8255070a0b443fe934900fa01e412a838505a21fd445191870fee22443a8861d0cca19ac4d99117137524863838751123a24b439c91870bf6229c45588a91122219c43f892112624d2e335934a92434d3448f872f124249ac47b857b218d49ae08a926aa69b01ec03f92bf09aa138c2c58926a6972094199861ca6931b443a353478ab6141a9a2c5070dda44428b1c5690a7101ae03580010022458a9a1c0d711cd4d061d483fca67f057c77581a0a5ab1294180869e91cf16544734c9984664b52578caf107063262652c66b0cd2329299ec3cb24714cee2a384d70a3d3e7e1c3838916513c167cf8f0b02ce3c1299cc5ad0a114cde7cf81731dff05ec77f4a3194d628c41e58a4099cb486c30e85fb19c933a669183cb19d11e560198794a66b175c25b4925817202dc13f892502a9457e070915ea6672a0c54483cb15094cc6271859ca65f1bf41da932d8c1a00ba995ca19140a0d4c53e46bf8eca1afa994c37d073143f612190fca64f0bdc1a48990a64b010430c83d0a647128c2cb85c8a643196439181608d3b08ec146469b8d36031c34e531f9b8206ca2f5c6af0bd53e86782816f1f414c762a4854d0a9e344298dd17f045522063228880a63316cc286531783ba027298ac4d909ed4c4e11792e0a46348c42ef4e998b2e06fa067c0cf1d313dae03c807f1ed54c46101851b02a14c3e312930d8dee1432985c63905d6036c8bc84010022005c9705309869e231a983c7230a814c16117827e9e3b019403086f70dd6150245fc453117d3bf61198dca9b670bc46d942379e3a116477e4235846e08d43eb53038fae232a980c6050c4d4bfe37b86eb0a794bf62fc861a8cc31d94961465d8cc21bac32e4ff783ea3fda8f1c4e10b66478a97dc6870132120297cc0c5004e4bde33f844a8b2b005c00285949e03018402f8f00a2e745cc04452f58d0a1d6a979c4d709ed45961d49164a5e3377c18852ef818a019403085cb0b9213a429e4f0782e63c1a780cf9f1e0205dc0b58efe9e0301847cf805f1e0e059c7804f9f82fa05e40b78f9ea5db0a1c4928156a5d7018c02f8298a5cb4b9488052e980ca018c973c6050cbd4b964378882a217135c971910b22014b8e08a9218871f07dc1c752e185d6372a491c16f1245239e4738280a5bf1bdc37d824c9bef16ac0f8488185f20a02424c143027a16d428347f39bee21723ccc021004e00b484a850a8f2f030405f86a48d1f0ecc224443b88761a3c4408848810f0d941618087035a000c0098798810f1efc3de87f30f2e0a940028086a5bb16040d9479985d21e6296dc05904061e9296cc4eb25af0f0437e52d585e20a1a35ec6bd0ea21b02969c1030a5a058245bc20102ad0c2e322807f0ce608cc6e58281116e1fac185882f0d1d4b461f9804f0c554b3e11484c90be14b3625283c108954b2e41288a90ce94b26454887ca58f4b1c96489d3022a2b7a964c111023228ea963c9fb1542044c5e94903a58e240c08a890aa58f044c088893aa58b277c04289caa21f1cec18f81a9221d4a9e0428389254d4b0e3a0875aa5831c4c3964eb3885e3acc21952bf8ae21cca95ec5fb0c354aee2d885f0a5731b5c27a861ea5630e2495852b78eb207b40f58049013d4ad63028624a567215444a52b1810a4abe412885308c547fe2fd91ff0ce938f62fd888d114619d245ace3d11694ab634685fd0ce94aae343809905c14aa61ec83eb005d4a9e0ec911b09f939f600e8e7ca54b013405152a38e3e4a42950c0330f214a7e13482dca53b1d842ba9110a5371b4c27c5299a26e01b294bc07705354a56089926a9fcb1c6c2fe82a89e973f947a784551e953f9622b84591fc94a4e2588e3ea5231d84398528fa462176a946d1f52431158e2b191f2a5170f2c30d528990d613da943c437211d11f62db847ca50b15cc284528380ee15a4206842ea5031cf446d527f9126203293ec10b03dd49ee3918e78a4f316b42ac91cea4ef1d1c3e481d6a4eb17ec30e5273886e19d2938c4370b0949be2a9926d89b213e2935c4d70a9213e2934c71d029a1524089851d221613e2933c81110d9499641287810d61498e41288930c3549864548676a2e312348b843698e7a0e041b4525f8cd6187292ec22723a9496e40b878ca4b313a42d047838f0613e292bc4d924ab46cc3ec5253a3ea13da928c7010e5a2334927c88f115e1b4430e511d8e4215ac88e436985420da2926c24904961bf2925c6fd04960df2924c7ed110a176a72ac48d075e100472a843ea48f178c2e5524589220ebc3228400a487112c22885a9241d490603f848f111504be0978344a47f0dcc0de523d8b5e11b43ad42b3847a0aca91dc4e9237948e62fd861ea46f2dc414a5163a2c60fe20b8cf4102e23ca291ac0eb01c63cfa319c6730c651e661618798919f013c0a14799810e1e6446752338caa0a32918c88911b548be17f80c8a45b03c407a8f2a8f4301643d0522b80a600ba914c231058e233a153c2e904620afc1535227892a18d41fd522581fe0582765c1f51d960552911c37321fd48862db809903e1487e2bd873496a32efc1c28b50a43b089c1d24fcf86963f3a90dc5f90c39486626b854509f1485e134833ea42b04ac1a0521382660d02908c5ad0a0d483e274859c828f) (ReplayFast.packedGroup 6 0x1943a887fb0d8102c603c807d00fe3dc434090fd07ee3dac03f807901623bec02f87fb22c219744d947fb80f201fc03e89bf1ee102c605280b3016201fc03c88e70c723e322f8c95b11f623dc3fa87390fee114c38387fb0be20842489c44d0896138c1d9850c8be31d442f88499123d17c6057807d00f21d644ad87f708a623dc47d87fb0be2244c33e87f50ea201fc226844b132600b401083b3123609ec7b68f63123a12bc22f8f79109a18642c189279316259a48ec7390e0e01fc03e86c10d1619e2489c07b00f243f43a580c7094a128415a82b7005a092c22781b90b3a3d547ae8f590dda26623a5c44d089600b41df91bd057117c64ad88fb0ff624744ad88fb11ee1fd439c87f70e0e01fc03c85f10e9612bc3fe474b92b602bc47d88f700f201f47bb87f708a63dcc4898021089612847b7874b1dee011c0228f63066e3cca489c0af12b623ec3fd87f708a61d44489891f894a1b023a5c0a500021d2c036491380f201f403d8f570cfa1d64226844b0b3200b401583b3077209ec7b68f63085a01dc7bc813d0c323ccc28692c68e97029400880b300f201f43c2878f108e21841fc84b711ca146c28985cf1ec23d247ba818d21c117c64ad88fb11ee1fec3fa87f708a601fc03c807d21fa1d2c25786b70932117c225884d077217c2456c01f0042207e15a80c708951d2e4ad88fb0ff61d2c18086bc8e971fdc22982b5005a112c25286bc8be3197445189b30bfa19ea16cc64511cd02be4ad88fb11ee1fd439c87f708a61c1c4cf82d9015e08464978689070a24c2057c0af01ca1d643a880e30be21fd416c807f00f201f433e8211207640e480485d5125222b44cd4211817e43f44dd41dd80f601fc03e88771146461c33d898f02eb1b5c2c540af8fea0b643fb84530eb201ec03f877b0142027c02480af125e1a241c28913103e21f44c5896b05b626542c5917d09aa14344c140af8fee114c04f804901421dec3ac807b00fe19f40578385123624ac16d9187124e22ac43f858b22fa1354286891e815f114c04f8049008602840e387390e0e029400080af00f601fc03c807d0e9640ec7ff8f131f52077480481751ba61e2c3e882110baa1ff23a5c453013e012c02190fd05290b6e0dc859e85b31fdc3ac87550ea21d2c03f807900fa1a1434082db05b226ac80991871156215423086192079267e4ad88fb0fee114c4cf80c101ca038422583b3077210b24cfc7f708a61fec3bd809f0042010c2258499094210b24c9c75912e306e4496c59d11fb1bec1be47fb8d02270a3fac7f70eb201fc03c807d136e24b433e8385134e095416887f50ff621dc42a846108be0f141e584af130224044cf88fd0a0e13842718970931701ec03e918892031d643a8919491ff02fc06082b5005a112a47bc8fb12b61fdc3ac807b00fe01e403e85b911fe23dc4db892d0cfa269c12a82d10fea1fec43b88550b1211844c983c507962604271850711fb15cc2b888fc91ef256c47d85b911fe1fdc229870700fe01e403e8739120226944c58f711c1e093c02580a30e8e466447b4e0f80fa01fc80980791ee21c1c3fb890108a63c3c05180491c1d3c3e03f807d00f63ffc03c8f7103be383e19b8fa8931726944ad88fb0e0e16e447f890121fa262c05f89bb856a0adc11e875100f601fc03c89bb1eb627061b983a301ce0a524ddc0e10529262e4ad870711f616e447f890121fa26944c5867d001e02c403f807913763dac7bd89c1047a09ec15a8f8d008e014c1808efb1f0e3e3c8b48637226d270603c807f1ed63e3414a805f13823e3c35e86371366107432e49c1895626fe18080c8937743f43fb8453013e010c0258294934b256c47d87070fee16e447f89010e72114c0528011000202cc03d807f00f201f4251844b089a00b401083c10772165c4d28f571ffa027c0708f0f00da1e1442383fb0bfa47424d2c07b00f243f415c82b5017e0bfc180809f06f23d747ac8f550dde266632286631365262e38387f70b7223fc480873908a624bc3448931904a244e03f807900fa1fe442988a905a2118433d824f078a17dc31449018e721a1434089ab234a461a47fc387070a24b447b89130d02240247bc7f70eb201ec03f807911fe24bc33e892b230e22ac42a887f08c216241e283cb124e247c271850d025a141c47b857106ae24c247fc7f70eb201ec03f80790d0a1a044d591871156215443f84610b120f141e589951306138c286812d0a0e23fc2b88357138124b64db8681125923ee47d895a92f312c42ec48fb91f626fa4bbc7470f9207524bac73b133125c603f898b211e264a4b7c7070e7a0dfc412491b86fe0e1448d49218e0e01fc03c80a11c1e209448ec387070a240247ec9bb06ae23f247dc7f711f624dc342891d230e26ba48ec7f711f624741c3807f00f222ac42a918308c2117c25789a50eb21d444908919079608844c4856d0be925b60dc9330923b1fdc47d891d230e248649b8685135d247639c8707234923ee39c870700fe01f41c2867900fe01e403e90a7059e1ab43fec82510a6117a3fbc7f70d0625e23fbc9af00f201f43fb87fd11f619fc4db892f115b461c12a8385233222b247dc7fd00f201f448e8255070a25c416891cd230d1ff6340868712e91fde38387510fee248434389710e72461c2fd88a71152224443387fd2696)) (q (ReplayFast.packedGroup 6 0x1cfc14e84350eb61bfc385805517a2342456e860f1a1901561b980f10886114c15e816508ca25240d1801b00aa017c03180651282243c4bd895f023203320b2c2af06e606ec078898f0b52111422982bd090205941f2802e83a7016476541658346006c02a805f00c62504487897b12be04640b240f1931e068c14e80f112863aa449b8943088628dc722915706ea11942cc81a310361d843e68ad1053a2bbc48384af0232074c1ce4aef8e0a15442a28aef192e0e1c4d341d3840e074a3e6c7cd0dd61892578c73923a1206e49b894306ea119414e84351306131495a881b15e230365df838315552bc63828c1d104a22a49568c129037068c5dc8967182a30343b08c170aa21c4c334872d119a206c6ff493792860dd42cc843503460a742628ebb22ae068c14e893715e2373c568c37f070e2b426e7c7390e0a068c14e89a51b9e04643b089a70fb220946558867115215446ea84f895e32bc4704c37f070e2b2a578c705034626ea49bc705130638243b08999126e1544705898b0bf619ac33d88a70fc21cb438887150f9a2bc2705caa707062eea4ccc747104a208c45489989c13260c3828bb912ce1d1c4118dff86da0c7c5d348f9832e23e26fac2af037600bc13b82e49287250c4d6c26d05c9250e1ba8443053a10d44a1890b129125fe8fe861c92870dd44a1870508860a7421a84c7135e26f45e98953934a26b24a1c37508860a7421a89431293131c4d74943928625242fd867b0eca1d84453894f12a61f842a88995232d0dd61ba844312fd3776466872c9bab1b5c33d4dcf934e2b1a4bfca371c8a25fa6e4c207073925fe43c839d226608aa1bac375055e0dcc0dd85a90902110c22283e5005e37244bf4bd3870e245a4bfc761017a0194030839d0456458c392497d97a62f5c49dc7031349242e49d897f121625f4383860f870e26921bac73f0e9e0dd42cc86fd055e06ec2d48481088611141f183e50c1e00bc6e4c06500c61d944cd865c81e303c46e44dcd86a62ada6e4c4431ad728dc722839e83a7177c3e181d28f9b1f342a04bb390d6486251bc0bf057600a40de498586a6310a4afc0f9028924fe1a98abc922b152c51b49078e0e35aa078c98f0b3216a422184450e7e0a7415e81bb06e60abc3ad80f1120726bc0178795898e1e461f2848081e31b7c384843508a6006c0308065028a1504078846512b2257c032806300be01543848795019a046448a8353120d03367178e251c4e388c7148dcd040a00f417b8493019a1e423cac06300c238246f78df51bfe04641a7890681e30194031806100be0154384845309020f1449f80f102ca240c3ca811912bf26141a9895e8f2b018c030805f0f2a241c6ee8dd5069e373a0b2ce2f1c5a38947118dcd0912034c10282f7254103c67048dc91bde382c7098e191bea37fc102816501b2124c078851b05ee1e8249fc70b0e1224ec4a1896d129224fc2fd867b09ae2a7e8e988a6931f16a42218445012e02444c749c197662fdc54f898313822fea4d7c2ad019125ee4ce8941121e25ec39c899e931f068c14e898f135e3aa67548bdc9d772ebc754cc951cb30dfc1c38ac2992b1c1c4d38c949c8b0bfc91f802301912ebe5e98a9b175e2f5c4c189c18e0617ec1c191d0935f1cfc14e843503760abc017897f121624ec1c38707134a25f4385875b12be1d841a98984934b1ce44d7498f8102068c14e898f134a008c0dd922f0e0a270439c899f073e1d846b5837f1c1f2b3c1a98aac9ad7269c56849c18e0a270456589c386fe269a4e0c705070e26ee4d38cb8934b26940de49af8bf647424d3c73d231d26960d182ad019226f439c8917133f1c141c3811924ed266e18086a0931f0b544c7802903760aec17e8292933319ec36c85fb06da2ed24cac7171759263e4ac802f055603224c5cbb507062a824c1c73d0e722ee24b6c5510a8a2f9a4b5c7390cf1259e5dc8383154924de5548383177924c639c8c18925f135c7f2443b892210ea185c2e90615021e1768086925709bc75d492981be3962493c20322d9194625486508c7b034431e492185d635aa474c0d711d1247e38a933a923b0e0c8964035806a391248dc1ff25b923fe26b92688be708042f948fb8ec63aa2152c2f30549239606e88e491ef036c47148e1891a238246fc05d11bd21362d691c885b716ac16d47fb8b4e25b23fbc5b725f51fd6332921a8d830c1491946b78b5648ea2bbc75f0aed17c61bf898a8ac71d7c2b1421185fa42aa0eec6810cfe02c40ee80c10142027c4c98021089d0776340867f0162113422589930042028a058c8ff115a027a057c04b04f5029647d895b0fee114c38388f70fea1ce405785f1014a084403c807d00fe3dc43fb868505ae26ac7b291871156215423086191f190296057807900fe17c403e8f7112b61a0433e80a5018e0ad411e87fb1ec9029647b80af0be201e403e807f1ee21a0487e8f6b0cfa256c47d87f50fee1d64052800f0d82246c05884af0d6e117c7c78f8d1ef621342c188a303ba3b148c382db070a249a48dc07900fa01fc7b8868100f63d6c3a880bf056e0dcc10e83a28ff726bc12a89368d8302bc2f8807900fe1a044ad87f708a61b0405884af08be214c49046c180f202bc03e807f0be23dc434090fd00f63d6c3a880bf056a0adc11e89c0816301e403f80b11f16) (q (ReplayFast.packedGroup 6 0x30345ee4df58cf617ec60548b9914622e2606c4d9013216dc21a88a71156219c43f917d034607bc08584fd078a1fdc24c8451004e3032650c5b704421d9c9678ee3257530360f680eb01912fb62528451004e0ecc71587f6976b085c0a14ad18e821c2c8d54983818a11424b3c3c108a1245e2db88cd11aa1e4c44491a2920f02642db86bf097a119448b46c797de26945f64195832a1b1c5688c0c8d9338244b346c780aa065414e843513061b1c3648bb5120d2ee63918536920f1c1c4d287391bea05d40d48cac8d931c1c14e84350d9224dc65046c9934a359a363c19513061b1c586829d086a1b22410c7210a6d1b2665c81a92312208443f917d120d1b1e02a8d748b1721ac44a417582ea1b1c364867b2592162a0bac8c115e221dc0ba498380aa06544c18bb593320aec0638451175f0f041d986249333092c11e862693070a7421a8baf0e0a260c4608877177226944cc8bb517da06a45504bb997722fbc55281a922f938a625286b89c4f24dc6094dcf89da00ba0cacdcf0329389633492c09bab1c8c32c4dcf87c6119a57ac6f70dd614da49bc3e32569240e1e28624903703fc0df4195832a2b1402a90eb053a10d440d8767053a206c2d78741214a1d6c37f8dd51c1e24dc47cc6df0dfe23e44818dcf15ea13642d78b030bf619ec26188a70bda219c2bc8e2393b613e26e7c5af1b9d37d64d28b0292071ce41c3811912062bc46fa87d891f31bfc47c83871625386625286a09207150c2a385371205383e6958b0d070e04646ba873b09b216bc3ec88670986471427c4dd5903630644a48bdd183a2aac60f85af181607346e7c543098617b240dcdcf0e0e375440d8937926e382e1c38ae690371c1c705881b070e2be2705c7071bfe2c4c2a88af509b22c0c2fd89a50cf6229c433833509f137fe39c8707070e046447c8af10fb215446fac6d7236537566958d93161a1c1c1c381191b7a15446ba873b24ad373e1ba8c1912922f746008c1d183e15446058aab039b17ec335867b114e22ac3f0886710fe1cb45fa86cf22fa073427c41958ec206526c8c605182d35ae8d781d89a1b17e4332926288cf09b4316419588ce03040ca4ca18e0e2bd46b78387193f17f457841958e821c243ad85af055e0ab4951828d05321cd41d281950455325e1c38936992316ec88544678ec2119a5e9c7210ace14da233c0550e121d043ad846717a5305e38f865897a711441d9802721d60e7c1d2922f01ce10b24edc119022a276a5d9c3bf00561c84577c15b0a812b1602a8090946f00bc19689c189da1bf24ddc4d922fa444c27b460f8bf6183c30d49b181be38ea441c8771105269e38491fa81230ab43b284bd08a2009c1d98091122e119c361498f8eca0e7a48bce2b0901024625e8091019112f625e84a50d7d015606180548f5b154427f42aba67e067a061c917013211143d682e50556263c0db80c293470dfc8c4498f813216a40f781ed0b3a08642788987919e0b92061c26b018525063849202922f02642d481b903da167437d90b907360de2487c31b1fc9183e8fe867a8b3306e42ce86e5235501562d480550b3a1bdc278801b0b322f743838e59053a10d430789371a55166602a801b0b52167427886f70dca483c222873f086a245c4a08599053a45fc568890e92f722cc453867a9283250438285a90e7e0a7421a917f0eb61d8430789c1183e25b44a48e0b131617ec335867b114e1f844afc72d12a71c545f44949934a302a4a0c7651281245e02a801b0b521674372920f183216a439f917f1c12245a307c4450b33183c2cc80c2922f355c3828b0d1b2604645d98916928316a439f875a922f4a0465c40c38576030c01747958a8644422ccc23d0b31006e2d4859d09e21bec37b86ed0dca483c39f83790eb6006c8bf879491f326946d54795855e0ab4221829d0eca266c47c8387122e16a42218445005e025c3ca48f98e0e111421a88f91a5624dc3078987005d24de4d28d1c91f31c1c2218445086a23e4487860f005e018c032866315e217f44d8490f8e0e269440d8903121e0464581490f8e724a32481c9a51a9523e64de88f9005d1e563ca80c891f3025c1cd89030191006e39f85a90b3a1b943ad86fb06f20abc15684f1241e1114221839b02c223e400d890e91f30514017805f1e0223e2487c0c9012e240e1728047098e03b2307c3f104ee18aa02ac05501e31d9c078860f0e7e16a421a829d0346240c8bf49078e0e241a481c70912060dfc1c38e0e92071c2c3838903134a1c1c4d38cac920f269c64849038e0e26ea307c73f0b521d6c0788443053a10d496789af17a6183a411c8b3114d183e385870712a626f21bac7010e0a2f6a1b6c74715e2208c36c836d177d03c62218d6b0b52110c22281bb055e25644d7802f099202443e6405583460a744c780f100aa033460083750e0e269c65140cd888a03344d18df4819b183c06647cd8902014c172460f855e06ec2d48443088a0a7421a860f0f9a240a40dc9a51b091f36383890f070e254a307c2af03762674017826b05c9033614e843517ee2fec2fd867b114e22443b2876105ca2ff45ff824f24bd015607885a90e7e01548c880cc8b330f8c31540cd886a0a740d189c106ea033438389a719410dd61bf8387158905966c8835318cd033638389a5134e327a02ac0f10b52) (ReplayFast.packedGroup 6 0x207c48288ad016243f414e81750e82071c0a285f103a2183c08c83870e0a369467883cb0ebe24e65c789391909183e14e84350c1d24f65ab8c391273095448cc31b06751bfe25280c88c1f1ce408c83870eca1c144d288db15e225ac43585f70dae17f434584f90a861bfc2d28919182e47cc30749198cba367237fc74112824b0c5c08ce1010a37ba0e8c4351262245c3828175086a1bfc21a83891f3e2c8458c894123020f2c2d28591114e22ac58f886710aa118422e81cf03a23e9c2e884fe8dff25ac57889a50d1617dc37f8c17181117c614e8175086a24644778119070e0a7439c87650e0a269446d8af112d621ac36b85fd0d1613e42a185510be22fb248cc931039a245e59283891211073648b83890399245e3b28b2116320f2c8c088ab10aa244622e84af0d85198e4b58af1134a1a2c2fb8aa10dfe16ac0dc86630dda1672486c5fb0796460412a91fd0c3d242e04290a705a124263828908903f00a4015881e92132c946028bc70796241e04288db10aa1182482c8ad175e112c4cc90d891eb2c945e3808512ed225e025809c8b1f49fc19d40f1912a225c408886b11ea0cea00dc01b01e2163c3b282df05c2012c04e80e50d8523e613682de91eb1b6c27e48f38346267a478c4af0d7123ae43584fe8b1f163c00d87cd8eca1f345d7844a8f9b126471447a389e206ec2ce458f8eca1e8c3e6858f11d623c44c28d2891e31c1c14e80f1086a382c4d247cd8eca1f343d1c8dd0f451f362c7801b01e223ac21a829d0f9a36f4477c35319091f3638389a523020e1c45388ab112221543e68ad706a62aba2c7c8eb003605d4078874111de345c57e811918e20d4c6d1894111ba16942c78b711afe23cc407886b11e11e56390879491e70c6c57e83870676093c172915f053123c690c8bd31a8d23be475829d01e223bc1c38b0291df1c1c3b2843512d61a2c35d48eb98162f7400d88eb183123b624c844a91d70a7421a9181114e22ac4488855179a1f361e5933d08c2093c04082e48f471b0c35d84990f451d7e407881110d61d1c36984fc8dff301464f8c028d931d74863460f9afa15146a245f18b4a13342f64599a3ea13fa264c3cb25e50db654c8aa1153a0f2c8c084d70a8e2a7a16aca9915420f2c30741cd8e0a25220d8c36f0df905d61dc84a1089503c63a085ab0b3102462a38ae88037006c04840c38e7217ec04bd0d50c3902463b282e108d21b0a02ac7390bf64b2a00dc055003632840488055122e006a048c055003606c402a890700350156061801b85aa16a439f8055003610d404b807b053a25040e6809102ea03c464a41cd8e7201ec482893906ea0e0c1b641758e0e01ec4e1890881e31ce403d8079133d025e03d80790d92252c488898112d2466c8c985f081230e1c1bf890880370ab404b801b004e03c4048849909920322078c0970e821c2c7454091812e006c8758055086a02443a08e8b0dca16bc3a0875f053a3a2c3b386ff0bda150c078817511f2325c486417580f625540ba893d120a25440e6894481e3383c4a54091812e024400dc0f10035025e04b82d580aa256c4c4897500f601e44cf8918819b3e4c7c186af1f39025e157874100aa01ec03c84450b52006c0dd87cd0e161d6c06682d508de025c315802f1e3a23b447988ef11d623c408c838703ae446c90c47cd803601543e68469019a16a4961870906e6110c14e843511ea38dc4d740cd8036250c06647cd803606ec2d48445055e1d0402a829d086a250447a802f012e1f3247ac8f511da23cc4858dff11d53d660c385389eab1c7c3314f4981821142789d0950a0e14241d98f0f824a00ba780c24f06753bde95691851c493b2e2b985069d771c5438b8c569d5328141aa8bac9cf70d5c5374e5988a212642404e458bb643e439646c78a0e14241d98e7a82eb1ce44c381750d8d38ee2d983ef235138be1a98c729beb03e409e49878e021c0c60449838b66260c07c91ec930716cc1f087330a1a15cc09e41958e42447487585370a7213b40ad405580aa06542db80991306261a650c0990b6e261e65081c503de07b410c8986994300a401582bb018e1142606c21914ed2b163f691be8f2b1d843ca44bd919e07ba0d8c0990b6e1d9425e82e508a206c401583a30432233c4cec1c503dd260e0ca8055158a245e4c189171bea0ab404c829d086a26744d68099053a34bc68e85fb0cd6460445388911c5d267604c8027194226b421a8e3b181a46046c2855106ae267410c8a6e9c7702646bc85b71ace35842fd866b0aa219ec45388ab0fc2219c444872d0d9e468a4c1c9830e8216dc4a08d309c5b135c4594983922e0ab404c829d135a260a4cec4d9013216dc91081ed0216068c27c911322f9260e3a085b7128210d44c18c0d0cf617ec6d549838e8216dc4a08d7a922f37d471682af055a34ac04c89ad0132009c6508d75122e0d5c4ce4027804e260a4cec99d14be08649108129023a00bc1d984411c8e1fda48bc4d90aa2245c6dd8da50cd61cb471cc717190938be30e824f05c91d7e384875f0eb538b63a085b71c4f25046de4e0989d600ba19bc4ff09ee0cdc95c4907855a241a5f6cd7d0a86151c69d87230a6e14e437b84ed2641241e5f68907097a38e26fac2ad053a37d460c8bf517ba10d4606867b0bfa389a6fac2ad053a10d460c8bf51bea))))) (q (q (q (ReplayFast.packedGroup 6 0x6c4c94a9b89be2d62541d2bd13874a2444a456b877e15aa4d7c3cb1375267e1c288da93330d544fd4993889a129424c86bc931330e44878cea930b0e142c8498186a631da2b5cbb30ad614da4bec613055125d61e5891092e3042c19d496b8e8242da499cb030dbe2a4a48bc1a3053a0df2198c8db055221ac19884f891e3136448848eb86a62cda456c3cb23d51b7e1c286de91570cc4154486580ee10c2405cd751b4a24e439d880a903f2d045b7814d13e11b7e12a80c283b3044c50240838dbe1b8c32c401b810634ac00d86810cfe25c404181d915cd0bd642988a908be22ac33a41d983b20e1c39c87070036020c33e84351a3a0bd426e867f19911376042882500aa214c47842f58d022d920ecc08317b9074639c875e814b0a748c04083803619fc340843512e2020c586867f0cfa1a046d280a5171e33c41c3811903a102964988916810710d439c896b01060e1417a875f003619f4340867f12e22c0c17a896b0106006c340867f12e20774052875903b10b3e44f883e83b3021408c83850e721c143d18435104a236c4cf87f910a61f1c0d1845f03b2167449681f301ba0efc14e90fd115a112c64f82cf05a2051424193131e610bd600d86810cfe25c417a867f15b10bd64b58083003619fc33e868105e9136e36d833a85eb04641c2881e810725ac00d86810cfe25c426d808300361a043a882f5222e2a421b6c8eb11290bd600d86810be1094e2a18bb88107219421a801b0eb213741e5896b06da020c1c381190d0202941af893307961ce43828055104a269446d82f5112621ac129486580361a0433f897112d6136c3a88b2f06a6445c5aa44dd80361a0433f897112d6136c33e875116720d4c88b8b8089b71a044ba897d13022a4a129d33d09fa094c91484db09ba21924c0c68117120e1c08c83cb0bf61ce4382882511b6224c435861b09fe199c2a18735172925f633f868116ad25d633e8681170525ae00d86810cfe25c421a896b12e925de32e828b0d7a1264891496b92fa25ac555873912ed25f633e8c0a92ef0e243af497580361a0459549718eb20b344c9496b8cfe2f32324c3f70c9125a63898ba492ab15445fc494ba1da18924a4c62d0c4e0fc48dc4945895e48c24a1c5a90f46110c0dc82570b3a1bdc37d88d106f218ac17f83f1056a2424012922e927b1be446849118e0a494a486c3531581006e00d87651d45242604781ed176a07ba42bc397019119e623092b30c3d07460428678839b442419d401b83a2095c0e68ae7039a34ac0e6801b175e112c5ee8499094a215c69888f386a6312200dc1cd003623ca482c04b014523ce21a8bdd0e0e23ca3e6c7cd08bd23ce39c838711b621546648b651a3a021402a88f188be22ae34587cd895e1af20e6c1d104ae073458687cd0036074412b81cd0e722aac21a8a93070a2b643af8b0290331bbc948475f87961c1446d87d9134a21544488461058e4cf212bc5ab12e107363e6801b039a095c08c8387086a2e3c67880851b4a19e6382825507961d7c230833b10a61b5441242d5877e4b5a12bc43512622c941c482d5121107360e8801b039a095c5d7844b0932129442b8739103233d433c8b9490af1d7435c48198932129439c859106a630e433cc085133e068c35c8753125916461a98b4084af07340e8801b04ad0db608c838708c2214442b88670f9213f48cd84d50346167212bc119070e10d41b686790ea6164440f837d04ae1bbc3988daa8cf319e439c83870232206440fc7050e721d1c408893d19c519e61c38765086a2d5c5c182578e0a095a1b6c7050e720e1c46d886b0e8e204408c843506a619e43a9836d0dca31da1b6c70506d919e63828739070e1d1c408811906a6236c43584350cf21b946178819925a0214479474b8a8e154469d46e58e0a0954061833b0db61cac27c46798e0a0e1c1a9876506db2ce459782578796095a0e6c1cd05ab2ebc22584a509322b443a986b884af1ce446d805510aa1a2c478845c839b006c1af8435039a302c5e6825707122caa12bc3cb0e721c1446d87d900aa215444882f508c24cf404280830462095c91442cd903e22b4058867883a3006c40f8905115a02c40e882cd05aa0db457085ab0cf306e40f681ef0432050a1b6c29d086a1d941b68a8515be0e1449d42d58036207c48288ad016205d454d85ab0e9606e40f68447093207bc1fa81430322064c21542cd83a2006c40f8905059a34ac38390fd053a05d421a82d4859b10d400d829d103e24140e882cc85ab1ce41c3893b193e19e468a868b0cb90b3658d838912f9074600d881f120a43f414e8175086a1d940e8836d05aa2c343b2836d059a1b943b287051032460449d88ab070a2154541933312212066544838515e225ac64f85f70d16305c57d46e595ae2c044868a908cc7224499e42cd8e0a2a6453f8aa10796460445388ab1122215499e8461059a198a16ac76506da074400d881f120a43f40ba82d516190db62d581b925861b942ce42d5853a10d416a836d0b56373449d860f870a17c61a98a8086db1c1496186e50dbe1b8c2ce81b906da24ec8c08385114e4ccc44892bd0cce197c545436d95120e1464f896b10322bea16ac29d0be216ac1b68aa105aa199c551865d0e46441432f45f1a5861b9436f86e30b3a06e455082d50cce197c55141d18036) (ReplayFast.packedGroup 6 0x32246df8d5b06aa434c53d49099af6202e1a98c608ff31fe49568d6f211e35423fccd79211e356a368c6d116f11e8e2168795851e1972368c7c5032a1ce43838435070a209445486d12546365c9568d8c8da336642b5c35318d913761ab8a0c88c31bdc4c142538aea13720cacb8f0f8a11842b581951a56364c65087070f2a36ec6d2825504a61f6436886d5161a046419d880d101e224c43587f50c3a48646d8866b1aae1c8c9488dbc84a73284884889110ce1fd458681190676486436d831b18a213e463c84e9081a094a3cac4610ad606546958ca10e0e2c3408c880a85a31cec6ba42578e0e1f6441291090ff20cec168808124f906562308d931a56095c3ca83bf238630142b581951b4a0f2c6784257980a16dc23089390372095c3d184430b3a1bec1bc8b1905fe007c0128909019124e621a84610ad634ac3838da51aea1cec3ec88c1221221dc8be81a31272042c08a8c0d03d506566ba843511e233ac2a18551032a36f2478c73b11e11e5622785ab059a095a2b5c56b1942118438387c5086a364c4ea8d2b1b76316c5c78b0d1b7a33c408c8d4510a2214c433882524321b4c6ab879509f13516258808508bd316e6508707086a15445c78b0d19e20464258808508be21444298867253620923fec0850ff927564ea85a90d061d044778e26954b18c421649d58ad611846c98ca111de34ac6de8d750e0e10d439d84d90fb227544338195223a150c711456b88c215ac529c5ab04ae0b3434189428ad71c1c21a90eb1b2623bc529844f1aea2e3c6de838513aa1c842b54a538e161d0434185b70eb61d846de48218e8200bc195932e88c3294c41087fb1942169c271859d034610d4552846094a70f9c41085a709c6294c28385711b792a9641084e318b6294e3e288210ff632842d384e30b3a068c21a8a53154a0f84230ccf108c22c32552cca10a0e150c55283571a8a36945c78a7704aa49442af87151aad3516335857314d12a961ab857314e9294e1f388210b4e138c1a983571d96284a410c7c50e8210d487588ef154a294c22783bf0d12364c6de88211a8a33ac6ba4d45870e0e144a085b5151933ae38389d494a723bc6c98a5318b5327e105928e98b74afc6de4a53886a1bb464f8d73253a316c1a88a52993f13843838c0513a92c9643d887322012a9655283ed0766113a552d0eb086a364c552844f077e35d43838b25180b0e145c74b258e762c92552cd93154a35d25f6c4e110412a962d98aa50a0e30141c28bec980b15c45c64bed8e7643ac3838435164b230443b908f1b7a20846ab4b1f90e621ea552c6832411275639d88db10fe423c6ab499384c242524c1c5b307da143434180270df218241e08b1908a203e424c8bed037d23d60ed81be8f8b07744c9467993d60d5459d44dd825a143a0eec01b0e1a169c26e801b0b4e138c2ce81a30ff607743868741086a1f143ae8983193e250433e8b1f0cf227fc5528bfb164a3014498820b071223d233cc67915760d444ea46798b4e138c1c38678963f15d436448f58e0623d23e2c01b0b4e138c2ce81a30ff60774386843513061984340867d0f8a2a945e38b25130e24c41c48b1e8f8b1c342d386610d021fec3e28ca1870e0e1454647c58ff62c342d384e30b3a068c38685a70cc219f434084e3086a19e667884618e0e2e3c6d2808504aa1f14085850d078a118433c88530da220923e2c70703ae1f143e491090e8e1b5419d4c9f8d024b0a64bc4df0b092bc61c2825515e1077600d81dd0eba15c486348218aba208264ad1090db20cea61bc3851729305e1c28a9097f30c6c6454bed8b6638ec01783b30902077c2864b1986fa43cc1bc41dd83ba264e00d883713252c1e1ab8a0e92030e1c1c28a88906f1c3433f85b30cc10bd6380883683bb1ce400d870d086a138c2d387fb0b3a068c33086810cfa19fc17a81dd130e2aa45e58b291f3e2c7a0eec2f50036138c2d3870d0cc219f434087fb0e721c1c0ee8a9116020e1412a85fb0fb22a7c18d8abe89bb240433041dd85ea006c2d3870d0cc219fc33e81dd0d021e8c3fd84dc95e31f6454fd10911220cec578861e92670d4461b44dd8b4e138c21a8b9519ea36ac12a80850bf619e41e285070a1a15b42b98d9914fa04f410580210d7e112c8708f5e85eb006c3fd84dd1556137400d84e30b4e167438686610cfe19f434081a30e7210d449985fb0e0219fc3408739179a2cac1c4808505ea2092499c70116422a7c5e283891631137600d84dd126525de1a98ab89267169c38686610cfe05d433e92f90d021fec549838516061c0421a893300aa199c3458977160d137600d83870e02138c2d3859d0e1a198433f867d0d02068c39c843517da1c0421a8bb50b220e1c39c84dc97db338c58f8b82963320943a388530f922c625e9c35313970d5c4e54bb586a630e2480c4cd12012ece30482610c4d260e00d84e30b4e1fec4c1859c975f19f495a42e3855e0b8a597c7230df92c7e46d80850f8e215458c49838cfe0f844c184c50a1a01242404b1988c2075c578c3c50216143254fcbc5010a2c8235fc5a709c6014c027850c80372a7c00d867f0eca009c35f84a508a200ac58c8e2b15e12c661cb830106ee0dec373896b037d2bc633f87650d851afe00d8765004e1afc24c84cb15b30324568c397073d1afe33f86be953f)) (q (ReplayFast.packedGroup 6 0x98431540c58d0603141f8cbc32419031634184f303720fc4062920c87e316dc3418021012a0fc47054beb932a1cb2062c1b50372182430390d9018a3b2a5e1c6f90c122c624a1d3371e0913ce2798027128616dc34185cb07c61274221847692871a0c4a182da83bb07745d3c4a30b9513ce1f184f2958b135c48843779cb20dda158c025049a0ac406449fd843207ac912819a931b018402f819c89e71a0c0138461158a13cc2be872513fa017c75944f38d062b142db8e0b09e6118410c872513fa263402f8061032e077c31286f916312b16303862493fb16dc3418e0b09e602544c68eca8037006c73f48878e2e1c4c63f44f38dee1bec279862b036a2342013c3e7004d1fee2dd8e230bb210dc44388730ff527d652a85bb15891fee5f189ff174e1fec4c9c4df2201253e2fe868d0ced220e39d873917dd16262ec88830b111fee5f785bb17c5009e2da802709c61fec0dc85070b42128c2ad85ca928f197c32c828b0d41242609c83408f8b1d443124027804e16d42b887c50a0e1d4490447ed97ea1e8e2dd8be8804f16d449c8026826f242450040c58b923c72013c0270b6a3c4c7ae894f025a04dc09c8c1f12be1e8c37d8507018a1fb44a386690df21bbc37d898313ea39624c1c9fd06aa2e924a3d09312130d545d447a39e263d744a78137024a251c0628909072e260c38587410dfa18a43928261005e101c1e1844d1c3212643d14909826e04941bc81db13262422062c05f00ca02f40628f5e93eb101c32f865907860a2c70c49938c12181c302898321b2104c02f8f60928f1bdc4a38629034623424afc9f513f2153c5ef47ed983e30044af88cd0fda30645fa8bcd250e2fa24a3c94f0dee1bb426a80271e2604e40968f5d1802307c4fa8993128e18a2484c9090c4927d62ab854b13e9253e7ae85b50a1a1bec5e081a30682253a5e0cb1903d607bc00f821d013d253e0138f130b6a143c28686f709aa3d743148993183e1bb42a18947929e38945e092e9128d264e46687ed13262fac5e1909f17f53d8605e8f5f89a610b25e0c26104e642524c9c8cd0fda30645fa8a55213e2f024a7c273129e264a7aec5b50d063d74312862d0df2181c46881df1c153d7634185b5261d3d6e91281969e27009c2da867d0c4a1bdc30486070a1a049409b813912b200ba787ce5906f13bae4f7854d16d93b2e72c802f1d4706d458c4e8b96e629545b64e5986560cb40174e3ba1d62bba71bc73b0e7235ca707c4371c45382e72c847e99431c5438b8c4a97db1ce462c8c2d118221dc84f40278b6a009c27187fb0372168425185cb268e0fb45c7c3b3089513761a984dc931b1c2c3a0832b0c121bf24a0c4e10b6a4d1a3fcc575218d1f162b89344804f2fb41f387c5004e1fe46bd825314b20d4463042538b6a094a3fcc7070b6a1fe42a185070a1e13840968137128226341c28b6f0a9a27c24c6c5430a0e138437b84d50e76230443b89971942263484f9095034608fc31449978b76153485a8a349283355c2a68a768ff316d44a08997070a2e3c5ca8b9316ae1fe425884371c462dba4cbc9410e761c1c2da882511b622a444489971b22328421b8e0b0ff2356c95692a31aa1382e6ae90d314fa37fe1a88c8a9b231cec46088770fb221cc2da85bb211e137c52a928f086e068c10381eb187204b48808a34994333d43fc8cd0932f36f46dd8cf10ff212c46ab85bb0bb1250639d87070b6a1d0433e89d5128233d46de88c1086e21dc8478d5d127313849a340278f8a009c2da87410d0611fc49c899712830e144a08b94932f1cec34185b508fe025438387410e8e236c4088889194216ec4a089c51aba260c8f191c71916042c12789189273025434189971b211f161f38dff1c161f147078939070a2e4c5ba8b57096210dc7118b6f1c57434c713c35713e1388e2dd8ac5211d24e64058e0b0e72388c71384370e0e20944298727065e16d449c84b12462117c103808103e204b4714c3572655389e66890d306ae28d2711c7070b76137c85a8bb49c1f261434180270b6a11fc6ff87390e0e236c4448ca11c1e16ec4054e0f9c1e3bcc4c64e0f812a1a0c6c84e0b8b6a150c2a585570a0e143c270812d14a137fe1f38c0d06ae29da52bca5721a634da6c8c9830c4933ae2b88734994316d434190fb08fe12bc2ec85430a0e143c37b86fb03be23448e34c5b86aa27aa606c5b5025a15cc2874bed87ce364c5bc83850e72358401387070b6a1d042b58d9913aa365c5f68cdb104a10dc45492ad1b1a1c7c95a87510e612fb62da868308fe4c3c0ef893c93ab19f44d349838b6a1bdc30486071e1e143249ec625127a18b249bc4d50a0d24263a883a08ff313842ae85068f8b16d4385867d0cc11b461f38bae804f009c25185c8804f0cbc01344618d0624da0cac70b0d0625aa013c7c50b6a1fec87580270da206543fc8bed08c211342278499005a00841df83b31e2614342ba8eeb17262dd45b7881f16ae16ec2588fe88ff306542c88b94832b1b443fd90eb032a1ce438387c5086a0e144848bed08c211342528d91104a230445488770ff124260ca86d1070a1fec39c8707086a209446088a910ee260c847890893071fec87585b50f8a10d449c92ad08c2113c01583bf07661434096815b13060d44995498398ae4c1c63f44618d060fb423086249273) (q (ReplayFast.packedGroup 6 0x2e4a411c5fb0e8a1d0c45c838517122d0438d868d0636208c33b48b99656304c332868d12fe22e433b475f886e1d7a664c54d2492423a661c10b049e0d0a5f1c7210ace44aa5ebc4b124612f1e2a980a49787093c19f497f8bf61acc16082c912fe19da5d3cd7914aa356a5a2d0b114a915d609685750a112c96085812d24322f724d3c67f134d19de2fd8676963f1d049258b18945f062421542cd8b5606e4166859e93ff16ac0dc91c313eb2e9c2d049d58e72435495e49bd825202540f749bb904a17ec93049b9829a1c7426f85bb14aa262658f851c930b12ec723492fa59219d23fdc43708b9198e33187d8814b10dc1e59315137621a40d188a9014a0df23bacb2514a91cc61dd84128e5f1c0c061445f8a7614f425385c887e3007c0148882828707ac0f68049028509e65f48a05175a1fb488040c58182172a013c0c503720fc413c80c5004e1dd422f81b9178616ac38587410e5e1c8488e84e90b861bf42d0832d13111cbe2d587610372172c25185a10dda1cc213cc0c504cf06e453a41e1a5ca17620d6cb1f211d065621a913e818b0314393892e818b03140f0819511fa2fea0cac1e104f206543b081ad1372099a13cc1e11b7a35d4062872f137a09e460c472f804e03144c28bc717ae30542588761243e1cbc4ff8be30aa61fea4c2c027064a449c6958cf11b7629dc25885530ec21cbc19f8d5711a2068c4fa41e183c2031447e8bf483c3078406288fd180107860f081950ec224ba0f0c1e1125f06b447ec3252279206640c926e83c303140138761243e1cbc0f087ed17ba13645e68be9175a281421b8a2e83c31d843a083250e620cfc1a087350e3e23440858543034607844ea898510f621f443388a924da24ba13cc32504f239fc33e88fd12ca2d143134c91894611325a2c1b51689310e1388628986f12642264267864a1a0c78281b504f239fc312862707ba099a5e0c867103213e253ac32511a23a32419d0b11ebd09e609a8279068520660858340818b009c19780c50ec2065441981b90b56206458c8bc1003e00a490f81429313112c010888382863d72419c833070a009c19780c50ec2220c397921f13122d92517cb25211d26265ba8b6f168232444f84833804e0cbc0628883131229d441982d10e0e1f6443388af110a23044378761032a35d4517873494eb068c38382d1118221dc3b0872f1aea29546ab498985a22624013832f018a220c38388c10fb221dc4338a7517864a4439a86ef11a22c641be86290486109414b4a758ec21cbc0ca81a314ea26146834a758ec21cbc91281a31e2634e49359219021629642bd821903352626013832f018a1d840ca8cf10ec2065495182d113120e145ab49899992335438384d9131128fe02681ee945f150c397857b145e28fc26c84f9022a292c53a85bb12f128fe6218cfb147e30ce26f85bb220128be6618c3319963244517498594aa33447898d00925f33246838d251a5e10dc956492d87d618a2441c70708be009c6898d9316f231b439c838506364a44390871f1a8624bc6c648338cfa1d7478286ef0e611f163468d8c87e31a0c1f845dd87c611da22fc0c5183e06b40dc80c512b23aa410c8ebd106503160628027035a220c3ba85b90f8a366461b8bf90e0e06e42d58d3111b621546df8cf5096224b42ee8545040e35740f684e90102168421a845e8f8b009c0d687750b7215ac4c281b90e0e2f0c2d5802711e6154447787390fb24a3c433820703d6042c27f83c50f8a0e9278ec353190124b64578885037216ac91885d9040e16e40f6892d0162167a5fcc7391b79220e0dc85ab1105294e251844a91072f0c33e89651e0a0fac1ec86fb06560cb486c844b0b411dd60dc85ab14a6167a1bac739115d06b60d68bf5035a0dd460f45bd8c0a3dca1bac0c5035a009c1ba8c01110630645fc85510b7a2f3421b8c1d0962388c5f48ef71826103439186050cbe375418286a11c32127c754856920ed16f62a884d9038e19f45e6843712b2255c4ad8bad11fa1c5c0d18f61137621ec1e283cd078e219c2de811b86aa13e419183210eea046a5fcc02717b9259633e8624927b045493748fd8cfa20ce782893d06560cb495447bb8e463db22dec93d0c4a068c2fb910d213d06b606281ad1af630dc2de4769881a10c22dece370b7a1eec6de854309b21c1c46d887f1b32151478e81a319ea42d45fc85b91aba1da464547bb8b7a1c1c71b88db10d6136427c8115021623c41e2887f1b7a366478e81a31ec60c6467a8437216a423c2dc8d5d191629f42b487699fca23f46db45bd804e34c20d6c80b018a3dac4c281ac84a31da441983d0835b06b42b542398c0a18a20d6c55109b21cec38381c706be236c46087d906a623c45da886b10fe0f141e683c709f2042c08a810f1eee068c03d8f63063228645a08965190a10dc85a908f0b7216f462b81ad0ad21eec47e8771110e0944301829f046a08e27bbc4d9213e32127b9c40d1ba923f65e1840d0e46197c29b90fd11f93dc610c91b09edf19f43164f6d881a197a7b5c02711e53d9610391b09ec72f0c4688b190c56007c3ac8f5c9ec345f45e6843718313d7e26c85869ebb07ac0f780e3013d3c768be8cf5086e36f2789c4d9213d3c165e188d10c4d0b4639c82d09d9709cc3164e7f8c12181c7654bef8e2e1c4c62044f38c12) (ReplayFast.packedGroup 6 0x15d46308c39191221dc26c88f10b6e0f1400d40a597ea3074052876523962f32262c1b906fa234426248b9990a229e1a98c189033164459547c5983a1ee61a98c88898b43f414942678562095c1339215098a32141aa8a76898b48542a887b9098a3a34127927508ba225438b886b103228623dcd2150cd60cfc468834103b646c464484e986aa29ea262ca5906aa3182158c257056223cc5ee42b19a5648545228c490aae1c5c1588bc308b90ac63358d2f067e23441a081db2361006e33f84c5003611dc2dc84350b09095e01280271b5600946cc802504ae2e52125c1b906fa092c01685ab0d6e13a42e185a10562440c22542578f721f1412b802506321bec3818bf9138a307c6de88a7070a09540dc85ab0b421d1c2ba881119ea0cec0ee81152655095e3dc87c5004a095c453c70317f2307c6de8d7b070a09542fd84d90e8e1f644088867127a29f410c8c8b06361b7419d8d5d0216220e2b491d484af2fe40dc85ab06fa0a7460f8c8b070a095a422c40d08511f163e28823804a36623e2c7b904ce00943e247f987960db499e47c5864a36f46bd833f11a21f141a081db07391f161278325242a29f45e38cf5138a0e5c4c28341034616dc0ef87c510d2218c44988772472208c8be47c5821604ac9378a7c8f730094698475f86a62f823a2c077085d030e3818745115e230406188bb11461acc15f86768e8b25fc45d888f114a49d416286768e3f037c35682ef21c519ee1a98c508cc738dc38186630bf62e346b983851689198e33d83851d16198c59f467b8fb2236c36e887f14aa317a331c6dd10f515d638187390cc5157626886bc88bb1cb48549274888715542a38a468873223c3c99275198613e21f8c9890b0d03ce8c6845c804b03cc0138d85004a03cc6c942538e721d7a012d11f004a17ec39c80f319e21c0c6b08b791802094c19ac3850fb10b6e0148ea284f3245c4d2425398da350c3a28c00804b1c243a081b90b56009439086b709d22c7c2e18de7064a0cb49758761223a094a0eec5ab037211144de8e58804b16ac0dc85fb0e721c0c0798709004e1d8453a92c303ba27fc34484d50dee1bec881837906fa2c641cb829d21fa0094064844305b612ac2538f55048e19dc6368d4318021b7445342478f8a365a0d6c761048d03ce88f81ad004e071c1af827919e20cd41688d4b1ace36946058c7709be16ec383831b115e23047f2887110ee367c8808a550e3e29bc079929d1a390cd613c8cf1035a1d843848027037216ac4ff81dd2586135437b86fb0d1223441be8b19220643f4158844305b612ac2538f551b4a302c63b8d9f0e721c1c48741dd837227fc37d8b1909c61c243b085ab25861d040ee8e7f05b60fc466a85ca84af095418d825684f309e438181ad0e820cd416884390b6a15d43dc8e7f115e1f64438867b0ff215d42da87030bf6157426f89971b2119ee6ba85fb0cf5207e1a88a588f730b4438188af0f7221c46ba87f99aae32146198a768aeb16d42ba47b98bf61c0c3b088af104a1f6443888930cf6157426f85bb0f721b743fc8a188f7344045a08c8904aa1fd47488c7e8abb2dbc2ae8c568cf72dd4630855d84aa0c6c94886ed153d10e61af82d10e06071c46087d910ee219c21c8d751aae34ac52a85bb25c603ca21cc703115e21c43ec87610bf610e42ae82cd0cf503ce3ec8867115e22142a29219251e176407981f301ba1ee23b8cd0118921d1626f86dc8cf7219c33d84d9127a294450c86dd86361c74459467b9a0231244c98a4488731c0c3ec8867243e10e22aecd3918c2341c18d871d1c5910e621c85bb14a224f468044399a72341c9718a58866b27fc3769290859b08641d242798e0606b4678893117d230645d682cd17ea1fb426f88af11821f6485a887110ee219c5e6827914aa16dc10c8b250647068c0f542cd97d21c7460c85fb12b6255c49887030afe06e44ff84d50df6138c1be8b1917ba0a741168545122224ec46082a907960f241e788a3064619dc3b88491108a10e20d6d11f0359094e0ad825322062b62129c72102ea112c29e80210aba220a0d6c027035a33c45c18385181506b61668e4719e20cd43a28743180a17ec0d68253070a2dbc5ab8b4109be10dc18d871d221a423a129c5fb17d22cac5e68437211e21ec43e8891115219ec1629239267a0f141298bdc835b3c4c3a28743035a0e145b78b4113e2137c18d871d0dba44020d6cbe9179a137c21b81ad04f10cd66788c050b6e0b347238cf10b8e009c7898335103e15d694e86ed0ae9207e19a815f103e22e41c28b4106a227c245ccbe9140a15342b88fec866b0cd410c87758ec20e9225ec7450e862fa45d684df14aa1c741a3910c866b1d042db89a719a2207c0af83351f9a0ccc59582c5254622e219ac81f066a234411f832d015e12f219ac1a3036a233c7d1833517d22eb450284df0ee9207e40f838517d22eb40a68a049e2716ec3f6838516dd391e1668cf11c8d3c162a284c89cff16dc4d34e4796ea0e145fa4cf18ec20c9453a834103b60e92411c3c5086a11e2166c7610e12009c3a081b90b5627fc53a92c309aa1bdc37d84e306fa0de458c802510461a2416683f103ba379c66ac21901824ada411d0fd053a06e453a85ab0e82440c4d3922f08860b6c76a84a71eaa33444118c05980a3062668cc1d070a)))) (q (q (ReplayFast.packedGroup 6 0x1bec1a04b258df24bfc90a83410246056a583c3070d492a7e54f8b948fdb1fb46004af194a6168256cc3b115052a7e6de82a1197d2a6e091802e95070c9c194802e94eb16d484a802f024a142223ec09908f92966095834494af221c3964a4994b216ec528406b80ba01aa523c0fb01fa1bf210bc217019128be3a981ea93fb16ac2cd49f7811a07b24e2c4f10b390296052833e937b153c52049a79a5a29e42a48d58934b26942a3855513c926965ac854f13c516c690385b093331014218499796c62db42a489ee9327056c29e49898e2e32224acd22503d517b6333866b181d16c62d883e109861ccc28784e50bda1d44240847703c643442f745ed8b6217d42f681e321a211e24a9c5fb0ce924f621b8cce926f3c7460a493589b2135c69a490f881a158421748f1899a1af2422c561108923be38a82f491d71ce469548c382360cfa459c221236122c61c282550ae9208e5c882551835206600d880d8ece22c23eac0770af210ca3afc0c10b991b962618e708dbf136454d46b789b2137c67f45918cca1a3406142578b6a1422013ca5b0a9e34ea012d2c9213d006e00d802704ae009419281d086471d7c62641658a96059216dc2db160e2e8a16dc3531331095e00d8027004a0744013801b004a485463b824b86aa29ba0e8c981181505962ab8a488163152c67c4025804e006c0128daa8037009400d8325016207440b28bfa83a307443ea824b0b6a02c400d83190df60b6c475424b84ae02c400d831903a223ac2fd87390e0609541c283530dbe236c41288c10fb230f4394886b11261f5c88492b90dc90746058801b064a3002058c0b103a223bc05880251b790776096928483a3006c0588325183102c600d83190df61f5419181d10162208c71540b183a202c43ea801b064a0c6440c85fb0e721c0c1c283530dbe1ca440582a909b231220e8c32303a2434c0ee41d18faa006c19281d101621f5400d83250632077410c85fb0e721c0c5fa8bad17ba136438b88c3119a46c44878bea83bb1f5400d83251d51050e6488e3a81630c8c3ea801b06321bec0dc85ab0d6e16842e180b10496042c0a190d30b56389c12a8385067620344499239078a4d1a0a1c32521a63aa2058c1b90b56006c37d85a106461adc2e185b90faa1bbc05881430a86155c2a892ef148a08640ee81eb03da112c0ba8129076614f48fb8a2e828706e42d586fb0b4210d439c8325065a050c10c81eb0216164418c870304aa0e1487441438286081c10e88b30bb622144529181053a0dec1cb8935019122ce39c8703070a4a3a3b8c35306ae2822058c01b064a2cac00d87d5064a02c40e8c55117b902c600d83250faa3aa42d581b9043207ac094810b03da1bec2d08435064a25645ee81dd23622f348fb80b1183a07443fc84b1058a0b2481843238faa006c19283190df60c8c3b8882310311dc6191801b0df627fc3ea8325063220642fd87390e060e1440586df0fb21ca415484d90ee10c8e00d83250df627fc47887d50bf61ce418c870317ea16d44a98be909be3aa4459812d043221ec19148f180361f541928319004a23c42fd873912a61c0c5f48bdd09ae3aa44618219119a46c4396890f8cd630723eac7d504ae006c18c86fb004a2e54411c5b505b51f5600d8325004a307a16dc5fb0e721c0c5784279813e07b2125c5b50a1a07bc23789128037006c6c987d50496434c411801b09ba0b6a125c7d510460b6c00d824b11d61c0c12a838506a6312c62c84df121e19ac6348837185a2fb421b8278921f32842da845d09ba150c09689fc9047006c41149098e461bf4439c60b26591f5612b82db003615aa3d1c60d0512197a1e7c5471a85092e12583ce87e30f1449b43c987b6143216dc2db0036300490a8a6506aa31b216dc01b004a2ffc484825680371e8c16d83c90aae152c1f8801b0faa2dbc86989f08fab1c0c49e43c987921e8e1f888ef05b514764f18355166112f643087d487930fc416d83c9004a006c25e90d31c5112f600d85b507e2243c16d83c9097a04b410c81eb0346206410c873b0afe1c0c1c286df11b619ac43f91b1174d12f600d83f1121e0b6c7138703070a0d4c36f866b18ae1cec3ec88730b76137c38a8d910a3a4a3c41b816b14f50fc616d83f10aae0f2400d84bd21a6281225ec54b17d10fc61e483f118310c8e1918a5487e3243c16d83c9003626242da8219025a07ac0d190d30f4646c44a985fb0e762fa460e84df07e219ac25e82f493130f2475482da92ff0d54500493d8e561b7a487c93d121e092c40582da927b0f24487824b0036434c4fb82db06aa2e7a48bc7652395243e1e482db00360f3c4058bf491e3152c4b68bce9173152c2a88b5885b70f24012825705b6434c331cc8b14fa13161a88c1e85b7131401283c905b622e460f81a31aba15fc26f8662917315fc468837d0b8e357460f8b95191643f42dd825502c240441a68fcc898b095c01283c9098a092c5f98c5f0a220d4452b424b8372234458c837d21fa092a262c02504ae35ec1e7c4e313fd0f26484801a8563156c8e74267878a303208dc25f04de00ba052c8d103b60d0200dc2570562099c26288b905a2154438081c70bf6206400d86df17ea255c4ad8bad17d6136438b88cd11962a0c3eb879307920f3c08d401b903219ac05282d10e020e1412a83531182) (ReplayFast.packedGroup 6 0x58496981010c95393e79481711c9d494e7a29251925218d417786ad090e1ffc4188692a2a73cd417786ad01be3d143d48e53907e1e3472992268f131e2403644cb890e125479f8f471daa4b342659152a49f1aac79a524b8c8a0ea424a84009f9b122c06c86ad219e3802046c08d03e13f16027813e9e2315542ab8d088a5314a429782449e0f3c1c788816f1f893c1e0c18f0681ab2e545bc855116c9029e06a80a696371a7414d49a5934a3f324f1c9e316362a1408a8a7e963704440898b1a93c7278c4e3811913b93ebe2db847688b3492c7d784591e7d492e22d84551e791fce06c87f3207549260fa851702a948ee243933480a7014c1fa446f80920512026c04d0e161c341d9846ea077115481d479ba1ba1e2c03744b58f3612d24edc01507f107664ed81d915551a3e08281bc88d711ac2c6868ea4670f8c8f1512b87c644aa914c701251d487625885dea41b135c2a384f8a40b136408984f89cd315b4734520387ce24e2900c5ad0ada476a8d7d1af123924be147842e8b0b10dc497858480ab1c0c02a50b78d0e42da8fec6ef0df21962231c08508c547ee3b291f8935b1a144d651f79e5e186479c51f38b9647b62d285a0a3d71a2c4dd4e5b91be396c48d49498d0625228f1c6830c4929661348a58a3ab04840ac855f0339474e2d983ed261a3a1a8bac02b09de06f48ba48cf919e0abc1bb48cf805e06ec787432d865a233a8e8c60904ca3a1a8e6c26905bd471e1a98c6ea38b12a486151c38e9e1d5436151bf8cce29c23b8c1190ee146f61518152a37317b46018669180d46ce2cb85c4a357036406b8ea4a353118c959862088df11bc1fa447388e620ea8d2c119179545ce0698f7508ae45ca8d1c2272361342e3348a6a947b342c2ab8a3ca33b15442aa8a5ca3372b9408a8aa8a33315442aa8a60a32f056c8c9c0290519348668c86671a41464610c81a0a31f1344361518d8d32190a8c4c6990d750e4e41683929493292453250f981be43e22c9c3bf0b2611428c2ca47005d275638189d4a30347ac6ee517f855e0df28bec26d0d0a189a8b6c0e7045545862d983ed0a0d3f1e0fd81f303fe3f1a8abc0d70d5e43628a7c75903d9377e6ef80689f5319ac57d40e18b6a3ea2021c04301c144fe02591f6a26f0144283512d89be49c2895c6830c59449e07c80fd0b3943362da850c9bcf0d248934469893a0e7454385e5219a07bc1cf898f08d21d246f3512785ee0a12891c4450785446e175906f8c7242c2836c63905ee3842808c7230f4640440175027892a0b62812c5b30a1d275633589d4a047408c812906d0c8a4202811d06f204618d4813506f8c7218dc8375117860e1a82785c16b02fa06047855115805204f2889ca4702791a3e251868e9bbf377c186510d875e12341fd510b8ada4ce2882c2552011440e0818160971f12645c7436b863e0daa880c80711ed3d5e03e807b1ead43e6177914f125143b6339863ca1b30ba418a50d18d0a189285cc0ff02b9337e0228cde9afb35f468a85511b3942d625083b9082542c68bc83fb2157004400b8dca8bb3125c24585d8a15319f48f050a5873e1d4416f508f81ee057283bc0d725e201b281ec5bb0bb540ee24284b4a073014c13d5033950600bc08f8340a063197420e82988ec716b426687632329406620c8294a02b1334809c0771c4d4046305840f0cbd40263358fff8e06494436686cb012d3ff609985730a153fa637b859d0b420f045294fe58df61bbc29d49a5934a279c2a889e29f9b2d8c5bb855313dd26962ab855516b5265e4d289969c570e047154fa9a12a141a7d3c4ed0a793e8e9518fa196e20a4a7ccc76507453e4e0298ba688d311a49004587a22a161a4ddc7031375198634086609f1f0bac9a14339867213f27c5c2ad00353e1e0758ee29cc7037c7314dfd80ae37f27c1c45526493dfe1a68e569ef7124c7774e6d81d2017c7364f7785fa03227bac48d075e0fe2761c2031d853db62d393309ed70f9c34292b49ecf1e2c6e94f638b6a467252ac1a914a907762da81dc9ec315cc8f84f5f87ce25927adc38921a93a8e2b98ea29eab1cf418e87d69e3b169c2cd4f1386321f5a3c1c7830e593bae34091e09d470f9c7384e9187ce4ad2745c661073124a6177892892430d344904e878d06471a2dfc5a50b7d27162d589c4999f1a146674e718b4e48124c3c707130d391e39c8fe49c771c0c9474e2d80b23a1a23dc767243911e623d875908f11dde32292450eee0a12715c703115d389e206856908613646381924e9aeb044c92a4d738e2a153c3964d618c4a2ecc9544d5586520d0269dc56f267134de26c811309f2446c48e4d35811a0b92683c6990d7933e637686ef02110386070809e99e3181c1ef8624810f03440434cd59eb607a22b2c56525fd334632986fc999f18241328626998707c40f680f9119d32e601781b51e1d328627583c2993b056408445bf8b7e483a648ceeb16ed317e39e87391971314639d873d193930ce1ef84e50a19270639189c0982b06d409181ee97f72fec8198f7f058e4062602c2c31f312fee5fd82bf05963dd25fdcf67058640525f9d2591da2167a4e2c1b713892fb611e82b897d73e840bc81671e152f1e07f815a927b34dc49e8d54974f0ecc0174b7587020dfc5954b6f82a200344454b5980c2040c7048160968b)) (q (ReplayFast.packedGroup 6 0xd3c8364de79e623d144df8f3b0c7208b44718f3f11363ce402f8643060e3cdc79a91f71bce36cc79487eb10824d04288815e9bcf0d3c72b87eb1082145c9a049bfa4c2238e1168f4501ce017c85c8f3b095226fc79980c9045a3cc47a283071e6e3cd406f86af0692238c8738e56913710947a08f450846106479f90b91e7508b67a28f311e8e18dc17c924f24fa3d0479a872b0cde226c76b8de705024a641168f36a4fb3d14213841f1e7e49f479d524fa49e3d12930c41d1e7d47de11982eb1e8a058c0c58f29069a09fc3f3881506b50b3e18180e700be0a3c7978f351e8a47dc0648f3b059e127c79f885b90b642e493042cf80be3d1c93e86350d563cfc8b7842709323d0c7a08f3d0e56144c7ba82cf0cdd47de02f80e70606032424d8f3f09523d1c35484a71e86120c79a80df25361cac2e884b710ba2274338828f083247da6e2c41b1e7d0e4e10082ed083e3bd406b816f072637124dfc4a901ce017c4df529b883e3d02753c6390c6e3cec7538f46a533037c79f80ab0196017c6d982851e660d241a68f371e5248bc764849b1e8e398c79d469385fa3ccc03e8f35060a3d1c02c82e701be122c35686930f4d4a361008059069e4a3473a800b035e004c143528d801a003c9764929860624a479849b18d5a26c2728ce510b954a260b18169250b056c7944ddf85d20afc6ef527f8a22146c0aa41d3840607fc0fc8f291e563cb48ad81d31de949a63cb8ed4a493211c7478b711e76490631783fea45714c47a14e0d891238328f9c48b1e7d3e0e8f985cc9dfb248c7984b6f90ba21643d78b6e9cbb07dc176888a9c070fec72e8e009b5b01f41798e74971f395c7994225815a02dc11249db85d63cd2492c015060e3d1a112c487090a12242458f351e763cf47a18f47044a42d23c4c3b5245508be02f80e7084a3ce420f84271e763cfc1d484871e8a49f425580c905ce0c041828f331c063cc20c7cf41031e36b20e9c05d1e6a037c01b806d0f0a211c0e98f3105d62e3c7a384ab094a3d0c79e92411eea080c0ff85111e52489479541d39e6a037c01b806d0f0a211c0e9862f22a63d1c25584a51e863cf47ba851b0a263ca47a0818d232d074e6ed8f3d094a494c7a3415582c23ca200ac4930f123d0a001c22f1e6205cc001801501720bb41778f371e8e3dd41ff8f3d0c5e1294583400380c620f442090dd0f1e49240a981551e5a000c05482010406374c79b8f431dea0c0c0738e6d1daa3d1493e8f3e802b08bc798817303a63bd406b80690f0a1eac0a98155002a02dc1fc41d382e6249424380df07f200440e98f2d21723d12492cf3f124a12542498f471e860c143c449259dde108c79c422f82e60bac1a6822f260a24943f387eb21ba21044ed815290b70ea4243927d0c323cd406f86af1dfa18e4798830524d2129479e903b10b63e0a934c0e700be0322913c0d900d93bf677e83faa173039c02f92270022005c1d78f3d24fa49a425290b90c723cc418280c8a173039c02f848707fe144428b85131e523d0c0c590b921863b5479583051e6a3cdc0fe8f3101be4b8293ecf4724a23cd2913d27d1e8e18d491386a9107e450644f9140a4fb039c243926907f60fe431c85170a263cc47948f43060a12ac861526981ce017c41f915d24d2399442e848709563d0c2e88f3524e3037c35784b6a4d303241738301060a3ccc79882330c720a02930cf41084a3ce2879c63523ee489c77ec2cf0cd9164e25185929db301f477e4ec580fa01fc7998f3d093248ba731cf450d56191424a84271e821cac337889b108e3b5c73149299d8a200c4944ec58c8a125473281af1cc70fec6f1c01711012e3e06f82f9204d20be79c846588ca2e3a3c4c4871cda3cfa38fc0a90c6e36cc3f5882f0f1219cc79e8e6321d508b6355863705d6016c116800f002e00141198f3305fe0ad415d82bd06e60c4479588031cca06ac913806d1e763bd438f8f43092e07fc871471f80ca0bfc2538e6d245e3cfc073848b0e3e07cc79647898d560bac76c848b092e3cfc7a18de3000a08cc79982ff1cda1e2477a4de38d5618dc1758de305010ade355863721c601f403d800f1e663cac762837305fe0af415b50e385d6016c6e590e3045a08cc15e90f31e65398e13e84af1cc648d479681f303f24982731c4a100ca18dc9178f331b663b5c3c2817508ca3ce48b4841d1de909f631b80b71e7e494479d806509420ee487592691e6e09f49178f331b661fac4308e6308a6112a934c20503fa49867a185971e5509f635582eb04fa498479581f31e5a039c14c52618c6e02dc2cb8f43040607e47948f2d01fe087491f8f331b661fac349c82f0d25495e79f862f05d611ac0338df31bde1e74243848b09123cec7a38f4300ca089479680ed1daa3cdc98492571e5111ae000800f2531089631784a700ca195479882eb24c245bc0648f3f01ce3bd423582251e7911ae03f84850f39089620680e7094e491c2e58433044a057c235492192423ca2930cf450caa3cc4175862f06023ccc03e82331b66372c3f58861094e10342e585cf0bca3cfc357848509723cf492fc45302e911b605482011e5214c485c81630316380477a446b87623ca4529846b0caa3cc479a82eb1be637bc23684651e7e037c3ee8f3704023cdc32a8f31082e37cc6f792571c9e106477a5257881a) (q (ReplayFast.packedGroup 6 0x8cc24180ff1e5606c444086450fd63b6442081ff07f63d0c1d784a31e7907a64b980ff020603747358f3f093a12642d181e91ba23bd20f4cf2b01ba3cfc24c8f3d093a3d0c2c0849b1e8e000c0f4865d00063cb479880dd1e7e126c79d864515e6083425f8d5e8507120c4b98f3101fe3cac0d8828303fe07cc7a18f2d0956129c0018f471e760b6477a4283890625cc798805b01fe3cac03d81b101761e9473a87bd22ba39944158f470506128479d86451bc60fee24183fa850703fc795807b0362120c4b98f3100b602ec3de882b1e8e39d473280ef00523cf415d835f12363d0c2538f3b0c8a0a0a21fc483087e0ebc1d58f3b1e72106420b8ef50f963802415c0ef005212ac2528f431e7a334448d46a381fe3cac08080ef00520e3441586a30f7a326425584a51cee3d0a64cc6a30f7a20ac73580ff1e560e344b98f31020604040148df31bde3a4c317864b1e763264753c1fd036203bc01583651db23a5e0d9848d0afe114479e4e938d4a20aa73bcf3d12360d9464c483d88a2112c2d4859c845f20f411748058a6208ba351c101105603fc79581fd00f606c44b98f3100b639ac05d8483100a1f9c1c680291e6a0c5435386a30c5e36cc64c4e6b8046032c06e80c9093e3cfa64ccc991e6520ae7a389731e6220ac72dc6371e890a1e76f82869c0f040407f8497092a12447a18f3b1e7a43c485a482b81fe3cac1c689731e6204040148c991e660d244154de78056008c241848b0896261479f4c9986f20aea415cc9910561f9a5acc7a5105a3a5a4b9c103020200a46f98def051a25cc79d89bf8c9e195c37e49739bde37cc081810100520a343268f4701fe3cac0d88973137e3bd46e88b5903fe3d0c24e91531e7d374606b8f3499a30d7c15d4b599bde37cc32689bf1dea3d1c24a862f00f6381a4dfcf47092a017403d80031e5a3cd47a281f301b61e944d8c807061d25ce6f78df302060404014828d0c9a3d1c01180c912e63bd40e480e91e7d25ce01180c9019637bc6f98103020200a4146864d1e8e125431780ff1e5601ec0d88e07004603240f98f2d22a648d2471d31102a23d0c28885170b963d042f185e101d9055e761814f02ae3d0c28885170b963d042f1865291373cfc91a80e91e5a3bd40b48e008fe300dc3f8814e836306c47a382ef1e69216e7a1891b1e7920e641c81568363216c173802903620a3241cd0df1ee906c644d84a91e76129479e83af09563d0c42d80b901de00ac00e80231be637bc31783fb107238840d8835f1cb2246c32681071e5506c617380290361226e1738029113606c615d81b091370b9c011885b005600746f98def1cb2226c352864d8c9a334244dc02b06be216c17380ef020613c408384ed1e5211447958f3d0d4a18bc32a8f3b1cb617347a1485b93b63cc241ec4a524851f2e0c18f408a270f1421942fb89160bec73a43a990823ce42eb80dd09663cec02e848724760ea477786a70d5a0fec2898f470c5e3d0c96a8edb1e663cdc03e81f71cba1f2c73b44b9a4e23d12259c5d701ba3d14357925f0971116606e84af1e7a116424284b2902f374479c481582da3d023d9ce010f0a1eac76740dd81b203743d94813a49a0aea3f7c2bb08a20d7c85047c181b6035c3d9cf2d00063bd23d4cf450edb3d1c187c2ef061d1c7e86e878b1c011a7e0b78ef48ca705ac7964469891237f21c9c16f1e510e4624a848b1b8a3cea1adc4971e8a3cd417786ab01b61ea496d435986963cda187c6ab06290b3e20a8f38854b0194064922f06063ccc7988f3500fa08cc75380d70e3e4b82117c4a9082502ae055862f16e206c679982e91e6902ae79a83af01720fec420878f015637cc6f782e922e23804799803104862dc4329864d02de3ca40d28b59036108b618284a90d3d083e79c83a921e507269298f34802701740018f2d03ea05ac24380dd0696004c11687b30f5e20b440b87cf1b5a0d641078333045e01ec0e44283875e0fea117c1d70f82160c4d18390845b000c79681f500ba053c00681c981760bb479a401380063cb406e816b03ea37b46f890dd0fa22054749820f06b20e1c93b40039e8a004c0e48f3b051e3cbc42d8f3f000608b2020c34b1e51000e009828f1e5e226c79c804103923cec1d48f4510b63cfc02e82cf1e6e150c0018f290316056c8ad815f01de040c795851100f611a47a185371ef61c8c41c8b710eda08c479940038696000a116c4271e81000e28b80031e69072679a80e71e8a004c0e4822d1e8e226c1678f370d5608bc7a28f470d560bb479c8483094e126c2508f431e7e1af479e847908b2081403f8973136108be009828f1e5e0b3c79b82ed01ce017c7bb8f3322b60afc1188f2b061e1fbc152422d860a47120e4c013059e3cdc7948201045a3d1c17d822f10260d2c0e4422f80260b3c79b8f451e6a0d2c1c98f4102e60d6a116c01301ce017c1828e6a8027238c7a08013083e3cea009c8e31e8208bc7a184251e7208b47988f4501ce017c31c83a909260fec41f8e6522ba21746d98f330602004c79490c30c86129479f8f3d1e6a037c357903a80273cc47a2863911c63d042128f39075208bc7a1849307f620fc8ae883d21ba0d3414180131d85238e1168f311e8a039c02f889b1e72238c79f849f137e3cec1d48de71e6648bc1808f3722de430c7a18f290926) (ReplayFast.packedGroup 6 0xa41cc835f1cb228dc4df84f1036607fc87585cd10b508be0a781531e620a2c01180cb01ba032424d8f3e843f041408389be84370bfc79a8f330f823b620a9c0ff1e520d340544151815203fc794835902a23bd4241802300ea03241838f47083a47ca0a8c0ff1e5205bc0a880ad1c01054605480ff1e52054479f821b02a5054624180ef016e03fc79487850f560544288841b1e823d1428a8f431e6a087c26785ca843f1e3440387851dae02b4241814f043e3cc432a876c843f053c31780a901fe3ca4011834f1b663cdc9178f32829f03fc79480ef005609fc2098511045e3cfc20d841d1dea05c410f80b7015a0544151814e843f00ac13f822f1e7e107477a84151e7200e420d80ff02e2104c2888f2901de087c7a182030f36054210fcf3504fe08bc79f841d1dea3d1407f8f2900461f0410f81f504023cb479b92351daa0a947a3422f805609fc20984ed01fe3ca40d88df31bde0a0c7a185210a5e08bc77a8171056e08040fd8f371e56041479a86fd22f617dc7998ef51e8203742578ded1be23d142198e010d5e0f143c68807113e0c4416082bf0fb22244395861f0ce10ade015827f08260a0c7a1852101fe08bc77a817101ba144479480ef0e3e0542117c02b04fe104c1418f430a423d0428880ff1e5203bc0018419045e3cb479c81f50bae05443da88611e6a12cc22c428381ba12bc015827f082613b428880ff1e5201640d880ef0b72080c244821f1dea000c20f822f1e5a3d147a0853b0bde1e845b788e50ba61c844d986691341087e015827f0826144407f8f29036203bc1418151043e1e82141c0ff072509fe05480ff1e5200a4063828d02a70d3479840a981fe3ca402c81b101de02a424184a70942126c2548f431e7a3cfc7a3820300fe03743d3800b10c214547a084171e723d14354903a815303fc05490dd0f16054c77a8f35044a05c420b91691e7108963e08e00829f106c20a814e843700a424586c11e8d054e05487b510c2000c20e8419083e3cb479f8f391e82175c22c83a91e69053e0b88816800b459c002827e815303fc794802b1be637bc1128f37029e02a405b820303ea07ec7a18f2d1e56000c08281071dea086c798815308260a0c325923504fb09f47a3415381fe3ca407785110a4205c40a942839e6a06c40158df31bde104c317864b050a3d1c3f586ad10c2394210dc0a90606086a0a7c0ff1e5203bc0a7822f0d3d089607f8f29036203bc0158201116e053c28884130c5e08bc77a817102d2105c20d8f2d1e723cfc7a28225007203741418f351e621abc32a8dfd0d7a258a141c46b132108be001841f102a3cb210fd0dd00023d9a10dc023019203fc79480ef005637cc6f7820303ea07ec7a18f2d1e56000c10f81051dea26fc20985110a4205c48de8e00808303fc02041ff894e12847a185811e7907a63df882d077903fe0d880ef005603fc795807b03d207fc1418f47060e0c041828f351e6e3ccc79887c106ca016c15b83671e7620147a1822f1e7a246c247821a86cf07a41418f47060a3cc41838f3706023ccc86281e905063d1c1828f3100b603fc79583071e6e0c0479983651e6a1f040ff80c700f606c4077802b0fc606bc7108e971ce90ade0f482831e8e0c1479883011e6608cc79a87c1060e3cdc06380ff1e56040c08081b11be637bc317864b1e763a9c3f4828085073cd41418f31056e3bd402b80ff1e5607a43e081ff00f606c41458e070f4a201c3e0830f1e890ade0f482831e620c0c001839c850707fc0f480ff1e5601ec0d882831e86125c72d87c11db23ccc17f93271e6d0a0e141848b072212547038f3f1e823cec3178415083a3ce477a8f450d5645a48a0878c8507016c3e081ff01fe3cac03d81b10f4a201c1418f37056e3bd40018f2d11ee0b663558f44856f07fc07f8f2b00f606c40f480c700560adc79d8645264d0ade29884130c5e1e72141c7c1056e3d120ffc1e9018e02fc07f8f2b0362008c05480b703fe07cc0fe8f431e5a3cdc76a800306063d1c77a8f3104fa409c79d427d854a3d120f4c02312e63cc40f480c906ce3d1c1418f3d07f63cb40758f3505b209f47a242d9804607a406483fb1e5a48d41b38f471e6a1ab424580cb0d463cdc4b98f3101fe3cac03d82d921c50fee1418f3d06ce3d1c6f380ff1e5607cc16c82831e7a008c0f480c9019625cc798805b00f606c4077802b005202ec3de8ed90fde3cca16cc3671e8e25cc72d8f3085070d9c7a38491004607a406480cb0d463cdc4b98f3100b603fc795807b020206c407782d91e760a0c87883991e860d7c0ff821b12350a0e1b38f47092210d401181e90192032c3518f3712e63cc407f8f2b020606c407782831f063d0a16cc3671e8e25cc798864505b10d9e0f486a31e6e040c08080ff005637cc6f78b070d4218bc3258f3b05b23cf441e845125ee163474542d9804607a406480cb12e63cc407f8f2b0362123485881f31e5a000c4738ef48507016c03d81ff01761ef41cc835f123507a64b98f3103d20a0c799848300b603fc795807b03620b6479d84a7094212a47a18f3d1e8e07fc2c091770ce61e9c3c2884b087d0b664b98f3103d20a0c79982330906016c07f8f2b00f606c40778ded1be20b647a384ab094a3d0c79e81ff017639d46e587bd1cca18fc323891b1eea0d8c1b3851885b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c1cc4041815a02dc05c8922804702dc24185cb0c7614442bf931f1191005618283071e624c2479b400b805602a479d80151e56002c2418493091a121c7a18f3d1e7e165c22484c32645002e0a7800b1e8601ac7a381510082008c07f8f29036203bc0828f2d03ea072a082c0a91e7604147988f3500063bd47c781578c723d12035c06b029f008c0828f3101523cec07f8f290362053c0ab81b31e8e19149468f3705fe3cd479989291b663cfc3f58841248a492c79e90bd1e7106ce01181051e6203fc79481b101de0c1c1808f371e6608041a78e5e829f008c0828f3100163d0c00a8f2b01fe3ca40d880ef0b2e3cf403f8157029e3d1c1838f37040239220a7c157002a3cac0058f430b2e3cf42bf8023020a3cc40548f3b01fe3ca40d88645251a395479b867305fe3cca011c15701523cec07f8f290a2e3d0428881051e62002c7a181b1004607d4796800302a63bd48138f46804703fc79481051e620d340548f3b01fe3ca428b8f410a22002c7a181b101de053c0118f4702a2054c3298e2c8047053c0828f3101523cec07f8f2900b206c432280231cea39940d782868047002c7a180151e56008c03f8f3d0946165c3af80c8829f002c7a180151e56031c0a7807f1e7a165c2e6414f820a3cc407f8f2900b206c473a81af029e3d1c1808b8e829f02a479d81b10c8a0a12082c00b1e86041417e8f33060a3d1c03e81b11e6a1f0407f8f2900b20c0c79b82010f4e212c0d980c701de053c79681cb0a2217320d9c0151e5602a479d857f0b2e238479e414f820a0bf4799807d03623cd43e080ff1e5201641818f3704021e9c42583051e8e031c0058f43002a3cac0548f3b0366144428b8f410bc6053c2e28f3d0afe23820d9c0031dea041479a87c101fe3ca41818f3704020bf4799807d060a3d1c05f800b1e86005479580a91e7606c407787a102c605c47409153036e430479f406b836601aa083c16f1c01041603580151e56041c08280291be637bc0d98f470c9a0a320d9c0a903923cea0a9c4ab248d053e25191b280d7002c7a18041002a3cac0548f3b01fe3ca402c81b100463cfc8b7849d1e5a03240fa80e91dea05a403585110a2e3d042f085c50b2e3cf403f888b0f0a226a035c0a91e7606c403540418046032c06e80c9093a3cfa005c157002a3cac0058029029e3cc4181828d1bde37cc08381050c9a45ec799807d1e8e18bc07f8f29040602a479d851b00b206c407780230f421e9c0e488411e7e237c79e816b1f0e3cb2008c37310f1002e0ab8f3701523cec07780ff1e52010476187b510821ebc0a78f310406146c02c81b10052002c6d680111e66100417e862f0519053e0a78f3482a30054795802b005201f403f8f3302a23cf20a7c0ff1e52080c0548f3b0a3606c407787c1029e3bd40018f2d03663d1c0a981cb82d61e820a9c02900fa3ccc0a98e1a83671f0407f8f29040602a479d851b0362191405d4153802a3cac0548f3b01fe3ca4077835f06e63cdc1a78ec310520e3a0a7c7c1029d054625282bb037611420a7c0ff1e5206c41018922817745e48558400802b02a479d80ff1e5201640d8807b03f63cd400a87c10c5e02ec3bf8f428177054479b8023002a02ec07f81a319f202a479d814f091a3cf4265865e829f054479b8f350396008c3e08153019203fc79481fb00f6068c02c81b101de00ac00e879f1c420e641af8e59036604242bf814e82a33cd405d8f3101fe3ca41a7815082a707fc7a380ff1e5207ec03d80a91e7601640d88483094a12ac3d38f3d1e8621041d7851b07f1005607f8f2901763cc41a68f35039602ec79880a91e7603fc794802302a6120c2438015019248d477a88c71e59054e79a81511e6e1f040ff8f4701fe3ca40fd807b01523cec0d880ef0046002c28d92691e8505460e587c101763cc401481e902a2054c6688f3283d302a479d80ff1e52008c241848701923cfc07492351dea4c2479641cb8f8207fc7a380bb1e6203fc0d18cf91e5207ec0548f3b01de031c18383011e6e3ccc1a7836503d205440d98493090e15fc7a18f3f0b9a18ec27681ca83ff02ec79880ff1e5207ec0548f3b0362191424a81ff1e6a1f0410f834f04363cda0ffc0a91e7602ec798864501fe3ca4117834d03fd08be07f8f2901763cc41a6821f81523cec24a80ff1e5207ec0d8807b00b21e9c42087a522ba02ec7988645050d07fe0548f3b01fe3ca40778023019603740648f3f093a12647a189271e7902ee0ab80bb03fe03fc794821f05fa0c0c7998f370696054210fc0bb232507fe0548f3b005212547a383050519053e276875e8177068c07f80a9029e07fc79f80bb0606055c07f8f2903f602a479d80ef0046127c32180c91e5a226c07487851dea1eac0b488e283ff3cd40ab80ff1e5207ec03d80a91e7601640d884870f4a201c7a286af0629055e3e08f3482a703fc794807b03f606c402c839482a303fc794807b03f606c402c8b5881773cdc0d180a91e7603fc011814f060a02ec2418487019248d46e48f2c817703fc05481a3029e0c147358f2903f601ec79d8059036203bc05d90dd00823b0c7a184ab02ad053e67c91fd0cb21bdc08440a98152053c0208f36829f03fc794805902a237bc6f9814f02a63cc410f8f2b03f606c403d822f0f3e388414586570c9e03bc015801d0046) (ReplayFast.packedGroup 6 0x3a2036c06b00463cec032849b01920c1c79b83011e66003c798820503fa07dc0368f431e563cb472b81a708d902a60fa8f2c80d73d1c0118f3b1e6a000c77a87c1083602b47a28803061d01860118f3b00ca3cd40078f3105d6000c77a87c109060184054806b02e23cdc9178f3302963cfc0aa8f47082a3ce401c8dd30f0a3d1476b86371b65052e0a58f431e6a003c79882eb0f82000c77a8061015201ac79b80231e7601942458ed51e8d05560a58f431e6a003c79882eb0f82000c77a8061015201ac79b80231e76019476a414b9e6a003c79882eb0f82000c77a8061015201ac79b80231e7601942448497091e3cfc7a38f3d060e3b8a054c0231e7602a47a184891b8902a60118f3b0a4237140018ef5016e008c79d8f35001e3cc42428f3d015242d2030c00b00c2056a074d169059d01860118f3b00ca000c77a8f35001e3cc43e0800b02c605842988f430912125c2478f3f1e8e3cf47718e011d920c043c28f3721b63cca011c00b01d202dc01180610a220582074c00f1e62055c79a82eb00063bd43e088e681bb002c0b1814b250902ee0c6815c80c3008c03080bb091a037479e40bb9e6a003c79882eb0f82055c05d40dd81ba3cfc7718f35001e3cc417580031dea1f048138f471e8a0c0431c8f331b661fac76b88410f0a0ff4003916680473cd40078f310006008a06ecf35001e3cc417580031dea1f04243815711cd01b600783491e61003e06e83051e8e3cd40368f3f0d5a122c17e8f3300fa0c0c79b82e700c61f040018ef500160554797823b03923cec0078f43020a18bc20681611e520804349400f80063bd402b800b040a11a4445803110b2003a036c0dd1e6a0c147a382d905ce0c147a382fd1e6601b43e080e902da1ffc86c416d90621a42074c3051e8e0bf479980031dea1f0424a8f3b082a03a2036c0031dea1f043398f3d08ca3ce401c806d0f1a201c16c90d882ab00dc15f8e4281d33ce48b4878d100e436206ec0dd01d23cea06ec0dd1e7e018c73740e981ba3cfc0318f451e6a1f040018ef50192127c7a389b11ca503760318f351e8a032407481551e76494406e828c81d33d14074840b1e7503a631780031dea3cd435787c124a23d1c2528f3d1bb620fc4039157062e3ccc15e90fc81674a24796405d8ba2433c9134013a4563ca2007c02f07620ee479c903b1e79000e79a800f1e7e10740078f3f01d21f040018f2d00be002c79d805d002602cc7a3849f01920c1418083071e623ccc79b807d046636cc0fb92e10fce123424987d11e7a3d0c10981c71d321f9479540b39e76003c79f8f450d5602cc211820e8167003c79f828f1cc63cc2009c00f1e7e3cec02e85cf002501760748f4500be18e431a8f311e8e0c1432040139e76004c794800f1e7e03a402f80b300ba01f403f89b31e663cf424c80c91eee0c0432e40b381d2017c0058483092a03247a3830506023cc47998077084636cc0ae8f390fd61444420934080bb000c79680b31e6e07dc176805d01d21f047a2805f1cba1ffc1878f47093e032418290b11e6102ce02e80e90f823d140018f2d00be3b147648f470d560bbc24a816d10021ffc421888b03f207cc7a18f2b217e1274991857f245e3cf44708f328027000c1ce80031e5a07d40078f3f01d21f047a2805f1d8a004c79889db0c720d3473189251321004e02f80e91d8a000c79683031cda03247a1849f06b63d1a007c0031e5a003c79880b31e5207d40b5818f00263cea0c7cf450d5e1f040018f2d031e08543e9880721b20c3c7998e8f1e8d063e0018f2d0bae4a6a009c00f1e62000c79680b31e5205ac0fa828f1e5e1f047a2805f24a2004c7a38f37031e17547a180751da9063e2438215097a49c2059c00b00ee056a007cf450d5e000c796800b05d6003c794818f01663cec0b6880910c223947a1853102c105b63e0831481670bac243863924e2217473281af1dd1003e17587c11e8a000c79681f5001e3cec243906e801f06cc94d800f00063cb40fa82eb00b63d1435787c100be38347a180750166122c2428f471e7a3b542598f372202217a059c2eb00b617aa007c0031e5a07d4175805b0f823d1403f80b3001e3cf41dc84a1083e3d040b6927110ba2dbc0d785111d6a0a020d9c0031e5a07d47a285cf0baa175c7a18f41036601fc03d80b31e7a3cac25185970b8a1444290930b1e7506ce0018f2d0bae3d040fa82eb00b63d1435787c1083e0c5479d8e610ffd06c63e08214831f000c796800b0baa175c0c78f4281bb3d1c2528f3d09563d0c1d7807f00ba0374241800b0476090c7978f3305d206c473a8e6524fe0fe20d8c0c703a5055679a86af0f8212a42508f471e7a0a3411d82431e5e18cc799410582aa129c03180571e6a06c420985311e5205c411281ab0366041406441b381ba0c0c17e83051e6e3ccc7a3820100fa0bea0d8c3b11e7200e41dc8f3d0fe61abc7a24155882e148479c90b500723cf47a28f350d5e1fca0a8cdd71005053e6ef8f32820b019c05f8b1a81ff002c288851702a902b63e0800b035638040b1815b02e102a625787c124ad01ae79482011c9d0106799923f1e55008e4908ef4802b3bd405680b7017200540318efc802b3cb479a8dc91e5a3bd40208f3109060054064909b00464c8c79e848d1e7619542688ebe804700549168f2b0046)) (q (ReplayFast.packedGroup 6 0x46ba0d8c0e3013b012404e41af8e1e2a0c3b786fc834f15a473c418f805a0ae20c6c55105e905fe8d3862882e312c4358416d8ad21d1207fc13501fd05a66b08bb3234e4aa476541578eca1a0436141558c521be41a1415387de4c620a8c6051259053e3a9848082971b3c3659254820f182c2078658808f013c023819c820b103497340ff84ea479a079c02b004204f2076cb9116ee12c45aa40bba63a02ec2aa855719ed018e03183050dfd03a68ce8a3c81bb128c06440cb8b763322001c0031f023da415f8f7881774c7405d8d40817b130c86440bba63a154c67f40b98ea20e7a05bc5bb1ab502ce07c81be815b02b45318a430a8a293a056c0ad088628e2056c551122902ae5148a2b0aa228ca054d0e10b95029e6fc8dfb1ad5023621b80f3225901fe7858f0680db157c8e7406b8712241a034c389121501861f0902480bb1bac37691ba80af151c2644041945e0e92018c959032d008e13182e2802f1a1c00d40158ea61d4423b847f0027039404d401181f223d2007c73b0e0a20ca006c68708f9002e342826d260100165f5817303063bfa001c003206a0b1c80d400385960b0c80b400180263ca4005835900223cc40098f2900063bd40068f2d02d2000405c800f01963cd407682ef05d200147a38f331e762dc4055862f1e7a4594417400b80223cc40098f2900063bd40068f2d02d2000400780cb00163cd417482ed1e663cdc1218e01002a1e1474d8f2a802b0dcc91f9223038a16ac0464011801a000400582f705e23cdc79980111e560dcc91f8df7038900460098f29001e000c77a800d1e5a05a406587b2801b000479a82e91e660bbc7a382eb1e6202e40098f29000a3cec00687852492144407f851b1e82054c7a1400d801e000c77a80131e52032c083400580020ba479982ef1e8e0bac7478f308003004c794800f0196000c77a8001016e00140089234800b000c796829900263ca40018ef502d23cd400080051e76003c06580151e5e08ec3608f451e8e0544006401580263ca40018ef502d23cd400780cb00d2053c3c688071e6a00040028f3b001e032c74787a880233bf40028f3b00063bd4244848b1e863d1c32a8104801b003c065830e800b004c794800f0006121c24a84931e7e48d47a380151e8500060098f2900063bd40b780131e520014054800f246a0014030878d100e004c79481fb1e56000479a80031dea002c0068f3322ae3d12006c21d247d001600080051e62003479a800f0196000c77a80571bd600c401c803700463ce2006c07d00f63ccc0088f2a800b000c77a80131e5205bc00080131e52003c06580031dea015c6f68df11e6a01843c2878b0f1a00143e888071e5a0c340fa80a711160e2403d9276800b3b5c3d580131e52003c005821d1efe3b3c02040019e6a003c06580031dea015c0098f291e6e08040008e75035e222c3c2800d1e620d3c002400d80263ca479b820100063bd402b800f019600044458785001a3ce400b8031006e008e797823b001e02fc05e80031dea002c146862f005e2e9c1d88f3d136a3cea00bc0131e523cdc10080031dea015c00780cb00024512006c0031dea00e401140019e6e004c794800f017a000c77a800b00fa01fc000800d1e663cf400b8f2f047a3e4c79c80230f0a1eac0b785f28047003c06580031dea002c0368dd3246a02ca00bcf3700063bd40098f2902de000c77a800d00263ca4100800f01960d2c3f8401382aa004c79d85311e86149c7a080031dea3cd405687cf10ba005c79f84890ba212e200bc15500263cec2988f430a4e3d0479a80031dea003c0758f2d02fe07e42e981b080273cd40098f3105d6055428880230f0a211c76b81570502005c1fe402380063bd400780cb0016385c0ad40138016056c79a8155001e032c05f80bd00063bd40058df31bde008c79d85270a5a14d42988f41048a3d0c14686c1081e3d1c0178f45092e00c4355805d0025008e0b1800f0196000c77a8eed108e055428880231e86000c00780bf00d618bc58d406b8926211c1ff402382aa144400780bf0006002c6f98def0a5614cc2928245246a0a342439240802748d40d0400f80063bd40058f3500463cec0358f3f01d2003c25384a91e863d1c0fc82031e5a3ca400980dd01763d042e88fcc81bb03a40118f3b001e129c7a1820302963ca2009c0e900463cec00784a71e86080c79480031dea002c0b1818302ba149c7a0400f81d201ac79f80231e7601940078f311e6a000c77a80131e5208041018f371e8648bc76a8f331e8e1ab40b680dd11d105b60118f3b001e3cc407480131e52080479b8065245e3ccc03087851dae3dfa009c01302ab002c0b0406180063bd41128f348027004c79b80e900c2008c79d806500063bd40a58f2904063d0c76a827c829701ac79f806100463cec79a80031dea149c2988f411e861744056885d0971004e07480231e760804102801281d3052c799806100463cec0328f35001e3cc417580031dea1f0402b80e91cea01fc79e84a101920c047a381550c5e11aa0aac00f1e62396c4d9414b80c23cd40078f3105d6000c77a87c100ae01f473a80e980063bd479a806b1e7e06ac0368f3900463cec20b80ac80db00e4913406b80c2008c79d80651e6a003c79882eb00063bd43e08057093601ac06483011e6601f40368e750356) (q (ReplayFast.packedGroup 6 0x26e211bc4e1101108060ff816f040208dc22a845b1df52056791816f1fdd140697585008a2f4bac28b45d5a5d61752101d2eb0405178697585e0834f4bac0d34391a5d60e42249d2eb0925105e975841688274bac2094157a5d6055a0bfd2eb02fd037697580dc836f4bac0db4813a5d621ca404d2eb121107de97581f6835f4bac0d74789a5d61e22403d2eb10e9201697588ce90034bac8d347ffa5d628da070d2eb01c11fce97590108fe34bac8c64377a5d60dda321d2eb0c851fbe975903282d34bac0b447eba5d632e210bd2eb042d1fa69758ba68fcf4bac42b47e5a5d629d23f1d2eb15051f4e975898482374bac08d47d1a5d639623e7d2eb1e1d1f2e97588208f874bac4a446c7a5d61b1a3e0d2eb25511efe975922e8f7b4bac8b747b5a5d624aa064d2eb01911ece975909a805f4bac01747afa5d642523d5c4d70a8e2f02174c2e910311ea610389448f4f1c5426b831f0dba23ba3d0c66b07961e843cf47a587960d7c3d0c6cd0d9e270c30d479f915a3772178c55505e10dae0d49205103a0daa3cec55f23e11e6e08f878ba5d6230a3bfc73b216511be975846f005e42543bbc3db04fd1db60d881e3027a050407e87328da74bac09a8a9a8403080477c46cb8d961b4c3c1474589ae0c0238fc87714a91bfe2d391e88dcf026434382e48dcb135c36ec97d12211b0609c8b4521991a8e2d691948d3f1a3435846938a8e4bca348c5f90cca186a347c5ad1cd119ee10e89f68ceb014451f46718e06343232bc90116420e24550465389c64262325ca8f070e2c9a323c38107062a422ebc5730266263490986fb0c8e175a236c2ff08d908be912822e8baf0c3481983d70bad191e19392128c8b1a0c1f685b3261d19061f3857122221d443a9920a8c7f1bac3768571237514063868a470a020e4231cc8b916d2151c5ad46358d521abc82a4633891643e22ffc085000101f6833845520fd01ee03e807b200117ce21b89ae8bd71c0c3828d1a8bc71a0447d451b8ada16b42874517a12a143205dc3cb255d02b605d80ac8a2b145c28d851520b1145e82d851720b9178620b850a801f0e0c00745dd9fa63f7c3398fd88bab1cfc2ea45d7a12a3ff22eac6fd040713c410141a7834e13ac6e7420389de00ba0ffcf4b03fe080c7a645d38ea60e92101c45b1fcd02f634380bc829305240fa8fc704063fe225bc48b0d5a12da2e8c2c31f3911d623a883a8b9b0e0c1bf8aa88b8b1cf465f45b1a12e36546ac85451a5916662cc8f170d5a3c7a2ccc6a90d563c520f9c59903e607ec7e145999fee3ed22c8c5911f9607cc7e0459183f607d47fd458d84d20d122c5c2471b1d161e2a389bc86e30dc4347405b88aa19d202cc05900b63f4202fc05f008a46122c0c1671fdd14ee0008fab05863eb229bc389168514d655b835513a514ce47f8d588a6314c42998a170a8e282a299c5490aaa3152298ca091876153c623452fa07e3e44161904e8a5b4214355904c8a5736dc6df86651b55149e69885531b31146659f8b2906a227ba1b6c3cb06da4a2a175c2eb07fa15cc22580f31225132e03b842a897b139c09e44b9a2c21bdc74344b38ae601820d9c20b0aa634da007c4d903521cf400792550ba606ca254c4b10d6912862a8926c892f2be42a88ae6892b06a426c858706d5124e12e826b005d12462709210891f123c8cd811302222f6a247ca4313b20464501448da0d2402c2ea90628913056497f447da4ce0cea239cc071c5e369a236c6ef0dce1bd437d881288d738bc60344698202058222cc6f90dde1bd437d924d10f2386c32d4457837a1682221c67b183110fe38e8c8a882f0484098802e85d7169c175441381d6209a0d3c723034d103e2229174880315b42d8408783fa021a186c573061907a602f81e8820f1c8c083422d8caa08b21e4c5b3079106260c48cde87ff156c8ef43fd8b4e46820d8c1e3036101e603c8f5687f7039423940c38e72030a17cc2f90eed029619280a487f31ce42c843bd8e0e1b72185c49506150ec62d786e48753038c41d439589c2434c78e81be8727038c98b4391809e44a2143c2f9050d0e3e26083678d2e1af21b2c5af0d06130c2ee435f879615448c0435b8b6a04b42b991da86b317e478286650b164a2a1a7c01b0d0e25aa128c5f90bfe0942141c7650cfa463a0abceeb0506055a1a1c7130cce0bd218ac0b923c10c3e2198eb708610c3609883e90a150c06382925485fb0f5c28342fb89561a8217bc26d22550bc63828d7485db103439184e10a6d0bae738846523410ba634392c285c71c2c97a42d9928e127c6ea42d387121f62167c3cb09ae044c95342cb8d0a23e2163c11909fd0afe1a98c7a856f36dc6df868d1b790a5e14b823905190a962f98dc121390a8e391853c850f12543228e10850b0e2404290a705a50a0e24f898f236203ac43a42819a021554528427f8b66141a13ec53d01ee264a13ac31d06fe0cea131c29104870c0c1464233923a1f0c81e4025886e009433a422f8086065a112c12b1105087e09581a084371c1c2a9811504361c1c08a90e884371b6c92a42158542268a109c4ab160d083e1c48383169d01960328ad8840b1c142cc42019e36115c78c41ff9e963f8a0fbc135024621ca0f4c0e7245d074e29f90bb0855072e027804b03dd0726150894e836f03f470441b38706) (ReplayFast.packedGroup 6 0xa2c8188d068823166c3768856871f02fc10e83991f310d9e3f186d306810a0e05f822a84a74b1450342298e4610343d18b19178e0a8c8aa853881b704cc7b04047808e46c44c7805b04be09bc14180db04521ebc870822b017e134403a825281b7263c8d880db105e1562141c76500ee44d414c828b0c9a0d9c064425387320a64192843c81b7263c26691a31a0e20bc1cc406b8dae187a02dc2931d1a209a023c05b008d01a61c48383162d016e33e838f0506233a02bc0770e46138420691d5061a05b43d18880808f104402b805b152a0d5406d89c900ee15cc023405b8822015c60c8917175a01a402d8c0a80d30d544ee80770ae64a5c023c299051209ec00e830d008e13840b0405b975a1ce411487010712236c42a88c111461f6444885fb0e560d545e6808504a648e4034806b00b6015421a8437180238fc2dc83fd17e9094e12782528d4f222c543891b0d8510461a98ac106a6015c48b841118ed08a6266868f1a0e1af411489b488232d045018c8504aa0e1c3808825112648e41e288db10aa1c9c1ab8c39010a01a40358055086e4cac63082858ae639c2035c68b0ce61f3202bc05717ba23cc02bc8b100d62a8448b8a99152a29fc60c8285267a15d444a838110d61b8c02b8a9d0eca2a541aa89c908220e7a142c24f01b70d5494b89c880d722c460c8739122e18bc353870100d61eb432b866d16422f1444e8285100601a406d85470aa215544ed40db8e020dd444286a705b643648d180df01b6177c5fb47ad8e5601ac48b88b10f5a30641c4838316ae2c5c3fc933d13c622544c7886b0822015c58e47ad983215d45e6406b922e22c460c87ad00d5276e5f08bf7202a27ea3d6c24f06aa094e94b8a0480d71ce43808b9917462c541e5838900d64ac412988db086a12bc5cf886b00ae2e74809914d13e62e8408987ac9163276c48b8353155e2adc55d88b11501276e1a9891713b61cac514ca030e0227da501c739190927de08c83870fb223e488484da93b7093c08c8357252e0a6c5038141258a18c400049d3a1aa48e2082c7230209272e4e58a94903b0e141c48a94863f0c7c40e49c38e7a1ce465749bf8e2a1c5c62749bd86aa299a4dcc3571421244e48982de92930d4c6204945928a2522071c0e305c126d634b80c8936723848f849b1934626be1a9897e93472ea4117c357142907c62da90d3025a08640f8822f03d526861a98c1c846f1c3411b406d8abe13842d98777082e01b24c2cd670b76352a10ac1a90429242659e8381184d23b674683451212237e39e8739196d192e325898507122a9a420c911040a135c08c8b9c88fb0e1c23e46e387120e1454b467f8e1e1d041928e8d23ca097c137811f10262102208cf710e460e5c3b283a5226a1f9c34b88df0822041c8f0888b0d7a1bdc37c86e30cfe23b43de8541163e456440d49918442006a111c7e7044646c21eec3dd23c524be49792e6931b291c09f497d81d219a4494497b87ce25f20aac27102a920fe41f897b0a0d261619783850c9525f62b6884d107e25ee27284e7124525ce3418645024a05a24b5c3e700ee15cc759860709ca43da233c68508cd25666e48bd69207135c2a38331122217dc48143318e020cc2398c42d216a1cc47d784790182026a4a4cb2307020e245db801b154525161c2837f070e2d2400d8a8a925b1ce46d8492b8e7236ea494d1991a1e155c52049279792306421b8bf0924b0e141bf864b00362d32491c27304c200ba485c7af1215248611381a0907f18a431686f7107d055631481550c0e182442c491f817e031c26948b9917218a248ed11909a5242e20b8d3a87e700741f9890b072333c438586250dee1bc437583909237104c1d2445f9272156c2d3845e8bc30f9c2b985e0922b344c2a58d008123024456e4913912e0b822f0ccf10c4a1bdc30485e0921718b431383f3100124260858204920f0fb490491608617400c839907b20564144820908b1f8e0c2a480d1d5005d23e61c381190601212e2b991f1109639c247bca5b0aa228ea3f2c3d70fc923d6877819691df0d5c53948e997120e0465a48e78ae62192472cf6d094623820cdc5730335238e89a80c891c3138c2d3845788ae03e42d048df8d2e104432c48cf8eca462406448c996062e0c0428ce2918f29241ab87ec8e9b1c3437e874d0a11230e386873f09c61bf232dc5730cb6197437b860d0c1610542f0404587d210cc022850e91730a3c216489b87ee247a326c4c109a2032221ec43d0d7902c60588d08887b10f48e1864c8d8f226c36348598276216245bc3ef0a12141c1ed841687df16cc27287af082e0fbc287408f811e0322327c6f70c9e150244dd1370a11222e3ac87530d750e461c8850c85030a042a3854f148922061eb802e90eb0d5c4eb48738cce36d242fc73d1c55217642e8d3f0a9e298242ec5570a96293242dc40910c92166093802e90af1bdc32d484b87ae105a421c077025a15cc8c848098e72369223ec4d7023211f427c41f7a3ca0c9419f825f04de46b43878741036e210440481f7024e047c4174841836e2cba41fc7590a0d20ce2758808906308a41d2482f864a0cfc13788d123ca03e409f482d89624ac2415c98f2362156645e822a892315642484829813216dc0f6482785160e62053c085014d20863819262903b0a844bd48178352)))) (q (q (ReplayFast.packedGroup 6 0x36043338d888d3b15cc8da4297852e28ec163429786a61a7414b8a3b0e02320439c87d9112207641ab8a150ae646d41e28add24711a7651d846a852f0a5c51d8c1c852f28ec235872b147624dc14b82c7870e24fa14bc7010fb20d4c4338c45157a0a5c30c82c68cb70d4c508460f960a199c57f44cf8d06241a1fdc66b0cd2471a1f9ca3b07ce0d4c4d185730bc21d6441f43a18aa2361a1c8c35318f10b4660c87390e024ac41e28ebd25690afe639866718f5076634e81d907c6478c30384c32256131c34184bb057e0b4477985b30c8a0e441f9809b1c160bae2e5912685a31a740ec912b049e28ec261846105a219a44968c1306a62ae43808c41119e27da168c24f1256307449f8353052f1c046348c450aa227da0ecc2bf0d3a076414b82eb152619a41688a3b0e02230443b83a106a6306449883fb12f61fb21fdcbcd17d244b45fa43a18cd228ec1d08aa318fd0e864bd8c8518ae31b461c928718c10bae51d869d03b20a5c16882bf095e1c0432583fb164e2f2455389270ff90a5e1f384e30b4e0bac42692031da1076615f8297099e12fc0ec860f0cb61d9c40e8a7f07021b8c3f383550742089c4e4481d8cb61d9c1c48383162e1f9c1aa83a1044e277232dc81d1629183e1c3860e83b3196c3348a3b0d3a2a740ec89319546304a0ecc701153a24c446d886b052e2fa45ee920d03b2042c2bc925c953b0d4c51d869d153a2a8c32d866918fd2a8e2de8105060a2a8254ec35315821c0450188db10d6315c624811924190a5e15f8297152723bc5958389155523be1c3838515250a5e14b8a3b123e2a8432d8669057e1a741a9893111de16f460948ef9da22f7447a88ef155523d62a8854717bd23be38088db10d621542578b2b18022f345f48ea9182638fc91892b11a8a48343f68207078a10d408588f5256a48943ac859e852f0afc5d68297070e207454042979476247c550865b0cd21a7451485bd1882233c55c8a030e02236c435866913ee0b1c12783c5047218a4477860900ee0a5a514ca0318922b0438088db10d60464420920d0aa2312a420c70111b621ac420811913ee0f14906824f0472313a47cca9d06a61ee661f8ab7155e23e4626469d83a2196e51d8c1d07f728ec3dc42bf87f60afc23d85ed057e28ec23d89b08bdb19ac16d43fd95be483457542bf857e0fee23383fb13590afe395869d07fa156c15f86690cd617b432d8c028bdb1a741fe82bf0cd619a47798a3b123e2a848e3855b14510afe51d869d07fa156c15f8c070bda196e391840d05da1e8c24e865b0b910afe34e83fd14763bcc48f855b154238bc33382bf14530bb451490bf0b4e0d9a1fec3fd0cd6302c1fe866b13010ff634e8a3b08d62a8c56485ed17520ff44bf4ac98cce28ec15f835307fa268a551ca3b0d3a12bc5518bfd17ca2b2476882ea95932fc44938e2295471a7451d84af1da20bac1a98c69186a32046298e0f18b91a76395869d15462b24334866b15ce300c56c82da95cf19ac33482db06a62b646374ac995461a7451d846b15ce17b45d48723159225fa573c66714760d4c63d89a315b31c8c5644aa383a228ec60e8a9d14760d4c5518abd11f2314a514c40d020e375497f815909264a5a34ec1d10d3923e626b88f883a319ac0e8469d9476247c5148a9b125201dc14d829904d6097434e81a702b22a84083849294532b6451d846b123e2a8451485ed17521034083835514024a5c0b68e7d092528a651d835315462af44d18a2915bb093c94b4ad9947611ac54e8c1d06a62a8c55e8c3507960e1c4204ac9881a05b43d183d507ca00bc0ac81a6955f30fc2a38c4c954b2a8c2a88c6893371c5438b8c4c926f1ce449b484b8e2a1c5c629419f834203dc0cf465b8b4e212c1b343fd897615cc25987330242139424983fc89331bb43d187ae87fb1bb420b828925be266c32d42eb8b4e0ff424c82ea954731143358c3e9543127c3504a9d947624ac33588089537425c33580b09533156c8ee4a8387ce3dba53ac3e10901293e1f4804f0a1d290e3d782fd027a00bc1eb851685fb15cc284857305fa105a520d26d241a34e251fd18b1f16032248ac54718950f3e48a8551079d1e5620e8794947b10c4219840707e928ee0ab8046947301d451bcb1b05311d2e2b48433033e06841f5815902891c4e36787170e262fbc51b8c3081631d2c05849698e2e25a251bc97518dd28be38989be936b28342aa8c3c808f26d40238765215247ec2608b07073d28ae3e089648e6346d403b85690e6126d602389b51102092c333835514e526662b4899893f705d4232842e93e734742aa8a6e93c70e245bd49db86a6302a4dacc770cce31fa3cbc3531d5115763cb855c92ab42d4552491b92362a2c1c18b4892370e241c08ac891ef1ce447585511b2523ce4aa8bd4919f31942a88c4091633c4447b488180ee0c5614d82990d3a0c14181831486e30dc40a3834090af16d486983668d8304e43608341104f0fa41eb87e28f9b2dd45a8464d8c9a0e041bf8b148c9b2cb41c28b9686cf1c8c206855b09c209f415840bb817609bc12f8366882319740ba8410808f011c459864c843f01dc10f47ad836e09f234cc6fb0652264a09acc6d0aa2312205dc33f068a04d43f14081879601dc91882050176081c085808111063352326c047003613464c783990d32) (ReplayFast.packedGroup 6 0x1c5c26b865b08a6094c92a8911075a045c0868613135209446cd465b89ae28ec022892b0c02192c37185510e2e1c9c3808cdd04a625d436c8da11c8e366a325c5250089094e38082528c1f01dc8da899907e9180623d83c68be321cc6d445e58af2089c2d4c0770555161e1a991b88aeb320400d8b3d0542309a129c4d704a61f622b2c9b7230e26aa292c271067e144e37c832706521f04621415587ce0552274c15d211e139c99c43f389c2156c1f944bf9a92199c6a644698b5a15b43b3870f258646b4746868904be09bc3d7873288670afc20dc35507f746fc53543f38e46103413e869906810f1e51d83c719110bb62ad82ec879b1c3c13491ad242e116416f43c7947613a21d8cc450aaa28521c8c57900ee28ec1a380770af2243c391840d20262b6473e84bf128e204c2b28af500a2179429243758f3647921a3c22705550a5e0228297064318140a88c43227a0f643f14297808a28ec14b82d1881a2b640b68e7d034f404c56c891f0e4610343d1812f034e204c5509320852f011409b866b14762a6c1908d171afe351c404812f00ee1c043ec82970f520b42190c13714762a6c3358d1d0cd6361438087390fb2011409780770cd60c842578d4b05a3219c3d592f30fc60f1416843218e021ce43ec80450cd648c41038d4b052f219c03b87ab2432042c0e8c469032d04de0228a3b0e0204dc57b8abd15fe2b8c58485510e2e17ec39c87d903a22b5456c8aed09ae094e3d58319055104de51d82532026425c6978a3b008a24ac51d901310961c043ec8297147618bc809884b026e356a168c4070859094e51d8d2f14760114129840d15b205b448f812f07ea2a8408342539476011484b8a3b125628ec42587010fb2094c14bcda11aa61b9418c87aa84a704bc51d884b095e18bc38081371a7e352471f923103a216e41038ccd0976094c085811f0602135449a85a90b3611143f1878a84a701dc1a081a10dde1be420d8946825f09bc09741d984d24a5a0e8c3cb0aea093c47641378e021f644338a3b09ae1eac9068319021a045c15486dd0c0618044d589a9014719b444f8778808b011405181d1026e19a44c14137808a28ec09b41d1808a28ec0518019237225ec0ec87d507d60742051c019014601144bd81511d5207462bc807705a1028e02280191476028c335847b05b5028e5d4847b12fd011651d8045070e028c0e882358c1e19a47d441d1814601141c283871476074433482971515074614b864a814701141c28387003228ec05181d1001617c2117c57923dd074633583871b99028e1c3847b10e90116022822f0cd619a4051801912f6471a022c22f0cd6028c00c856d03b216b402281d11cf615b438692010c0a44ec02e9112845f0d4c11781d1814600642b681d90b5a47ba051c0a303a219a44a4866906ae196c334801903b21f544bb8669078a0e4408c87390e560812117ca3b045d028e11a800b08c20544051832117a605041ab877106a6094c000432180ee00642bc823502a20b461138921033e05120a8c27302a108d60e8866b05b607440ec90130cd623e2116c767044e0ec20eac58719fa155452641d194760764395881c80d301a453f8381152d006600c81d903aa07441f3869d1d51006600c81d507ce0764393869d1c5100660ea80190cd6076411683e10d3a0b6a116c72b03aa00640ec83570cd628ec1a98c63185e283c258857311ce01dc296822d0531075600c866903aa08d4609429785ee24c211ac1d5155608d41c481d103aa002c595423580320754335823508c2302a11ac01903aa07443958aab1802002c5958bcd18321ce438084b117ae081c16841d183a200620eac0190cd619a411a8387052e07544a282f715f50a5e11a8387003219ac33481d5128a24c457d41d5846a0e141c380190cd607641a981d500162a0211ac0190cd2076411a829706a6310455c88cf18f20d5c08c87391422210410280770ad2144a14bc35303b20a5c14f9013058f26d42a8855714110a7e14f891518790a7e2a8854b18750a5e0ec8297078a0a7c55889cb1576404c39c8ac515650a7e14b83c503b20d5c1639013053d0b1e504883f14250a7e00c82350cd228a214bc235003219a40ec8239049e280c14f829713950a7e1ab870113ee282414bd013145108d600c83fb003219ac0ec835303ab31c439c82db20261ee200cc1d9052e00641f381d514761ff45d441d5852e0fcc00cc2970e16076451d82c7175200641f184610d0644ac8f182730de21be437582f70e6225fa00cca3b058e2ff414b80190c96002c4984019983228ec5e48ba917b2154439c8aa703b21c041ba87d91182236c3a3887110ce1f1c1aa8a0100ee0064607823517ca15a43a588650866081c1d48175078a48a44d684f7262a16e459384d517e2168c04281a303a908d638087390fb2219c26b86931c8e0f141a3889b0859006651d8ba90e2e306439c894d12a21844380862f0016404c3368b2717ca228426b869324320f141e683c7021a08e400c824f046a0c8414f86030ef90b1e51d82c7120d24c613689ad059624b68af9236920f28ec4838353124f31a42a88c44920f076451d881d86a620744838357078a46dc50a4907988a2af4640883f82321ce4102481d988a2af46408c5302321ce43a247fd86aa424c8da8a00852f28ec14b8c1c8dc7)) (q (ReplayFast.packedGroup 6 0x28ec05185f1014600fc00c8a3b00ae203410b8065021d028e051880d007d028e02286690cd6006451d80a303a208d40d38ca48147011401f80191476028c10bc2690ece016c1cf40a385a2019623481f70bca20ba01fca3b007e3224125803f814600fc03b8217057e019214fc0310b6e05fa032ca3b0032011411a838307120a7c3338064842f028c01f8077042e0afe10c8613146d085e51d801903a23294334866b008a08d40d3d1ad13c500fe0518217007e0afc51d81a71341094e00d8252857f011451d80190bae076415f8a9b021e0c9474691e506ea093c468810b0166094418c83210ff22c241c48b8a86432b541c48b5286332b8c1c48b60807f085c51d803f08d507ae09685b503d500fe10b8a3b0146006418c8ca9064a00fc90a8afe807f0e2401f4319870207645bf4217842e028c51d81a70cd6006417d91ad06320e2458143198cd62e0a17dc1d905a30b445638389168d0b461c0838315110afe2eb82d082532d741c48ade814728ec051812908350a7e1c18389196246b45c24129814604a20e8c6690cd60e041c1837f16f608d48dc826901760a4c0168b71048602e48e640a39476028c0e889ae84a724945dd8381164d07462f680a38e1e028c14b81d10cd6094c00c8a3b06aa27b41c08a24852f46b400d41d18e1e0744129c3cd0b1a485c3a88459074a078c94f41d180320d540b4c9e9070228820aac28b026f0bec577410f821e2b341c08a8e821f0e0c1c48b4c821b1a1c1e640a39476006409b835513ae0e0c1c48a25235a27b2032cca9007f46b45bf401984a601940518155007e19a412980190e020a5c02281d1188231945d2810d00ee1f64433810f137e313c48192190eb2042c018410f82aa00fc334801903a201dc14b804504a615a40878c310d0605a408e9190821f006401f866903a23194051870104a60a5c022810d119e05545eb8207021d074614b804504a60064005801b0632028c00c8a3b04a60a5c022815502da0a7c005801b00ee054423087010fb2219c62481d118ce110c90c810b02fd074638087d9221201dc0a8800b08c207440bf810b040a49541e286db1e0208e20e8c1d11741028e0aa825306b61784051804482ab0a5c022880d007e19a400c8297057e0a5c00c81550e721daa0aac03f0e0200640aa829704a6118419082c7066e4a4c2dc8bd7040e011419888c7138a036a198c297008a094c005801b0032118419b810505160cc219bcb9906ae281a198c70102aa006401f829706420b1c1cc8958864328341ab8ba0852f14941294155803200fc3348155052e0afa18cc73d0e72309215fc9b917490a5e129815507ce08e402281510b6a098428b81251246101c30287af078625cc14b84471d221d4451d891d1172197488b839e852f181461b844d1172129432e415582aa094a112c40d0e461e8c1124253803200fc125c66b18ed05962d68366803300641258165108601120b2c0190bae092a013c165004d04a6334866b137900c610c8030803304a400c803f042f19ac4ed4129842e04a412582971476069a128c60b080e0f542779122849700fc33580190495089634c833f068209bc3d642178252006401f8391026f19ac1254129807e0064334866b1b3d00660328129026e00641ad8796825304a439c8525114d04a63958a3b00ca04a409b801906a61e5c0b6822517b905b603b84610ad2404c082840d0b7a247c24f828902da085c0cf87c0844b0194094800b026e006400d83530e0230643cb8c0103a301dc46d886b02a2002c230821902fe042c08e9255243205a436d8bb1163a1d443d8836882ff086466a8197013e489489a87531eb904de1908128821b1cec39c89c3021a35a2094c03f0cd214941a98c12821f01dc2b4819f01b73af40b440a38ae604cc3ac91da80cb149402bc80d008900fe51d83c70c0201946408739007e31cc2fd805700322ea44218c730e02311455288db104a1d1c435889310221ca419b833109ea186426d40579476019401f8c73057e320439c8601078e015c90a8a5901761bbc37c8575080e47ac32c40579476019401f83c7057e320439c860118d21c0455e813701b6448402b88c118ba309c38f8c52807f180451d806519020f1c292801906b6249c1ad8c450a4a2ea4308873912c2258c38088db0e8e21ac4088729043204a427b84f9066200fc08783ad0c0617f4051412986b631142928ba900ee1b6c26b8c530ad2220c0cf810b0252081419d83c5049e05fa032c1d100ca020639c88a680cb01941e3884314760f1c300806504a207442c38701043211ac395835317fa2f6446d886b044a2f9456c9013179212bc040422597fa1c0490c87a71e0a042c5dd8bc92442006a0e8c25100ca18041e38a3b0256479446f8225034f4854194812b00ee08640d381d0844b485418c86c10e2e1c043718d210aa2086411284bf09ae1b746d442518a4a28ec4d0410d8b56006c0dc917d05ee3fa2032c601078e011432580650bae04da032c045078e175c51d86010c961b8c6908551008a0f1c03b8701025e24ac08684bf04a2094c03284af098e48c410380c90c270e74307c299072e0692032c56900ee46d4432899900ca15963f780290f15094e2b484bb10b509462b480770c1e045e48f8a36821b28ec32582350c021b8c022892b0e02230445185650aa2) (q (ReplayFast.packedGroup 6 0xdaa1f8d2190b76340a1b6c6650bf20db21f7c73901e9012e02591d281cb1d7c2f7404b87da16cc3418c331c16012c28b91d101360304072845121f50d8e27183630766168207ac0f505e90f9638a854b05e90f361e283cc87bb1c4c17a41f9896205c490e89790d6a176417781f922d50f362af84e104fd0f2647a8bcf0a962f421d6c12d0656105a1c8d1d107de45821c5c68307da458427983ee86eb1ce42fd861b07e21f5a1b7c3ed0dfd0cae19582af06d302cc1be436389c62bc47b6436193a2152c4e743478dae1e0a19bca5d096228b2006c7f70fd200320e8c00b03a10bee2d6920285d32cc49368b348447088c57e42d98dde1a6420287e282a71bec0a942c1864a0dd2152c7071ea90966375864e84a715443d2424b8b6e0ba2118c0df096d089638a843e843f1f0c0fac60707b9076638085ea82970dbc236412989ca0f22086c7410ffd03d6362814a80af03d415240458e7226ea01dc03b025e085c08680570a8600ec0228219043d011602b8543008a00ec2eb81d900ee0d1c31c8389012302442a8854b15b5015e01d812f042e015c086c67f09a2033e305825280af00ec09781d900ee015c05dc12b053d015e01d812f008a085c0ec85250bae00641d6805705f60c8402dcadd08b9015e00c872d119a1e4c01683251d1a479458c824f021602cc02b825108ba0cdc111920d07122d7a02bc12907fa48341c48b6a807700ec2a182250076016c022872700ae0da440686c10159015e01d805b064a3a3446880bb0496015a05dce8d23ca03e408d8543027202cc1eb8e7080770e4408680bb0076134416c403b87220f3440680bb021a016c01682b9008a0064393815d0afa0f941f990430076033c1609052819f17ec3a18701019e2ccc4ef8b2d0e2a135c6b983612605033e380871706aa1cb44f288cd0662232a01dd0431fde00ec138816906aa2ce41c08c228077071c1978345203a0b1411882590fbe0e2c1b19005228e077c8078f9702d607d401d80ce87e714741c08c2106aa286a1f2c6790702288c1aa8c24879b1b041c843c7878e0e0c29b43c795860e0454243ad8e2a1c5c5998389156505768478d5502b90e46022805b021a0da2190c32107120e04565436987220e241c0836887230e44596838315010e461c8838306aa27821c8c355138d0c865a583831519043602d8819008a0c9402d8e8d03ee093c89e80191d761cb4466888f021a0c841c48534821b006493a810d15760e2459d410d98b60e24586405b84d20f3402d80b8814b46b490b82690e1e043405240578e4e015a198c5fb06610da6556835513990cde3c98cfb115a49b466582511a650cc626b8f1308710c864f483551671088e00c8ad30f3e2b820c8d2170b1a46b41348e8510f211b414881910739011602282691d1a088a178c8e10896051c4724223808a09a438783cd0b1a0cfc086875108b24a7c0d883a4814b0a6c22c915f253d01162928045014a04bc8d8898f042e00b4268832523ca088c1cb8b1900231a5c008888b0d7a080c22387bd0b35029602291b1131e016c12f84d1064a0294468882f0ca6039c114c0651099039e870822b01ce03ac21e8298835f0f541f281ae80af006c2a182290159011602b847b00ae175c022801905e2212c84b892b05e90bc633f88df00322624697818d1b2d015e022805705e207544c4892b0633006417a42f180ae01144c4892b00320bc449482f480af01144c4892b00320fcc02b82f508d2217202bc3f3023a01144c4892b00320bd42a1885d00ae4842125c80d105d069e42c811b0689054e193885902a61f8a0b6d0431d5640b2022c045003205b440680bb0036317c16c8ebb034e3aec62f80190e4e092c17a42d9880e182c015872305b23754275894709562bba129c40d05b105b60228253105e07dc746824f1d7600640d3816d0e7223ac2a38d5684a7011400c8c5f04a604bc10b860b080e0b6475d81a685b31c8c16c90128603127c4a341a7825e085c203802b00ee02d43878701115e0bd445d8543085e10c41e281a70dde1c8c19f8347049e435c0584253808a094a178c56104490afe2fb86f917861872129cc5f003209342a182250501093617a86cf0e2e286462482f11581092e2a18225015905fe17a86cf0e2e05fa10bc7e30ac9069e25784150d621e8c345929723fa1e220bfc33f0682093c0859009060230fa022c6c10bae0fcc02283251d1a4794127825f11a23aec42c80b307ae39c42a1816d8032402440482f4808b04742eb83f300320114399854318be054675d82f4808b04742eb83f30032317c75d82f50a86054419f834104be21641eb804482a3209c19380450a15047637d84e709ca1e2a02bc3e907ae1f8c032860d04be0a2402b824c80cb0fa41eb88590f5e442a022c127027639c442c87af1026101c1e18c37085100fe206872309c209f48ee4019807e1494022806500ee036c406801881b709b414d401980ca00fc2928045043201dc00c8a3b04a619a44a2846102a205b40bf811d01b5019601f8525008a20340d38065007e149402280191476094c0e8c26d1f420b2a0d3c03f0a4a0114406866900ca00fc292801914762514136846705960f9c5b8897d052a1094211869b014718d42964065807e1494022880d007e14940058019008a006c3cb864c80af42b480c865c807f) (ReplayFast.packedGroup 6 0x1684893843503fe01d4318822b073a43fc126861918be076432380a5078a12042578149041e0adc9328dbe849b00ac52940a598be02940a4820f03e7435c6d5414992520b1c0748235111a0d5445192ad14ed029662f80a480f309c40ec82690cf20d24168824d18e901662c3813f01f211ac3b087530ea216640ff80750c62172411580c90a720e74173841d08323afc87f848121d601e402c81f31f8e05242c88fbd1f723efc7a58fbb1f6e1aac3398637075610ea02cc4d30c32016412c89a50c0614bc31985d1209109660518512846b22c43fa80e881df11ac3b0805f04e2097c3a986a7067a106c137813f0e9209a4127870f0a8603bc8938523131a0964224852b046a10cc8048612889309c40ec82690cf20b441268daa84b311ac3b0805f04be1d4c353826f027e1c3c1348271067a106c07791270b721d24291898d0bee148407c81b70b4216642a1802b03b2093c62f844b0076083c3ec88db1122222412c829905160e643e9839d085a081c1e285db0c3e361212cc7530ea218c42138425090103be0db859908d61d443a98761027e150c07c80ef00561d24288810b0b92096403a828f0c62109c20f8425045612042a0839d08921c8c75f86190a26047c35986010d5a164212cc1ff053209642ba46b38a26047c30086ad20ea40bc7fa9081069a20e2353c127034e0f5c49c44a58b8e29247f69041094a40aa34ccc7f0cca31da238c47107851a4e6b6926d1a4519fe1ea87d308590936126873d195919e6134824f057e19e444987430b6919e615f8d91112623344128a570b89184e33486128cdb1994329c66b1b6d16d6469882514ae083a289cc51021e09340d944ab895613dc332898489ef35bc2dd8d50895736343328d8483672c3c6968d77197629e40d98d94858b0e24589429389fe347211ac235021e0e0c65240a589b6083c10290d71a35017e746833f064e017c4c7829309a2090a02fc345067e3a3402f8293014a1b9c031887905bd08466cc8d7b0b763572052c293067e0c9c052858680c71d4427b405f8e1e0d1419f86f50dde1be4193829b00be01d437d8e8d0ca616d414982110b56018c1468243018e0e742e591470b39018e37d828b080e47f40648063095627f2108ce8d0526084432986c1067e1bbc94885b5015a15f414d8513068a042c1628e8d052608443878345067e1bd437786f9064e017c948840723fa1a5401d839d1b862fec5ca465b86aa30aa2dac33f0dde4a44289870f068a1bd437c83270536017c03983290df63a3420282d90a86109c21283c3052610d4108865b051a090c182839d150e16d40ad82071b8615042dc86190006110415b80ed210d196e37786fb051604dc8fe4653867e1bbc1a286f9064e0a6c03986fb1d1a166423590910ea6209c283841f0526251c2c342339626357465f8d7b04663662327c64b086e2dcc6b283f91ad9192e6948daf06da368a323cfef02da05ac80742c58c3202b42be869b18be4234821901d056e13cc162851c8c6b27ac1c08a228c33006429546078c0e36f21fdc3fb0cd219ac309ca6706aa31ba1fdc2350e02314408780b707f6327c371451d945e14743c184d70dbe2d9a308cd8b19662e1c1c0928e8883221c52b8e45119a22946c28d93048e254a0a1c0c90882111c0a144a19726365c69783810942326a174c2e9070230aa007c355184e31a462e8c45001e2af2306c4f3021e0c8477b891a8c0f01546d5460398be07644d285f1104a1e0430186b3056e0b1c07483550d1a29da301cd97125234bc2a98a788c03076430083c7021e0b4410787a10be22d5a300cc5f049a209446d82b70f0221ac3598d2f24da35da2f8c10f05a20c841fc891a8bdf07943ee411fa10e3fac8149079023e41c2010c0210df21bbc37d8ca10a824c8c2e485ab088a3d722f6cc2b1582318450c8d37189117ae3b286a6841f191c1078ace8bd3221c29ac53505e9178623b84790ea21a1c39b45b5873a02e4370848089b71c0426d8a568b334384758839c8b0f090c27a828c8287050c015844e89d741f427590428aeb2704419802e8acb3d3c7ea82c31fb5151e7468398825704ac8c84413874a104c1cf40b38e1e02cc58f45378ede28748a188968a6b0c8422e82d08a5b0c940598b188543403c0b58fee830720540c181731e1907fe14c846d146e090c3b384f4835307fc56b8c8d16aa334c15081a91f6d142e15a8ad1057113e64f78b73167e2d3c5bb8b6d102e2a4227bc0b9074a06c40a582dc89eb0a0c1ce42f98b6611fa08fc34d05f1046e2f48e408023263c14c83032362097c3b29135067a485c027811f09a2046c064801111a10d2627a834d06923f8227acfcf204113ce51782f489db38e417a44eb8ce6423226dc8cd0f261f8427f83c70fb112fe38783250ba905b67f7902d069a05b225bc60b0cba38641e1435d9c7a49d201ac35d24b600d2252c34d1d5511b614c8243073d11ae1d28559073d00d67be90a3006a00021edc5991e4d09fe3b3883082a716cc08e827f0a120f6c09381530f15028e051908d20a61ab484144698d1a354205bc0b71b2d1166343931a888729f46cc820b162510fe0ec8ae51a36324c6238d050bf61c7435b910e816f02dc6bc443d9d62172a21cc0eb09a5106e19f8341009e432a1f9c40d0e461a6429e833f068213b47e2436b8706))))) (q (q (q (ReplayFast.packedGroup 6 0x97c007813900b200f4052811f0e6a1a6c15b82b905ce2a7c822411f8b561cfc137826904be06dc09c86d3067a042c138870f0a86159c6df82b7024e49644fe81df228e148c1d283b50ea22e5423f811f1b5614ac0614127856e1a6c6df85430e7e042c96c84450766148c093920f228e0e741cc8b95123e123408f8dab07f233a208fc64b19dd02960078123007a056c02f826f04d2097c369840502720164138824f0e1e047c5928539014a05261638355148a154453240a5803216e4443840514ae233446a888f1112054c65083c507aa18840a480a482a716e42d5873f086a11142cb868902a60e643ee80bf04f1054e00c839d040e110208fc5ab0e7e09bc134825f036e04e4369833d04e2093c38785430032047c92c89fd03be451c2dc8523074a17541da875108fe07fa08fc5430032295c4698781119a317c4438445014a03a408f81a702a613b20d3c68d1b3d054e653838116f9047e3588ce309623612074c88f0032117467288ad1a55029600c8d971a5e36a41af845d19d900f602f826904be003c36984050272016401e8735014a03a41ce81e305ce03a434d82b705724154822811f180a2cfa074ceaf1d6203a208fc39d20be061c1a58ff081d3172429c40a5807a1cd4007813900be09c40ec826904be1b4c2028b2518a2016412780a5134a24a407482c7116208d4446889106aa228c08f843519420f1468683f90c69047e95686350fb1029600c84050216295c466888f0f2622940528ca1078a188427f8da9191e2d7468a81c91a2d0296085843502a500f602f826f04d2097c0db800f0da6101409c8059067a09c4127870f014a00f41218eaf1d62047c2e485410dd6069a08fc567036500f62b38543036e10140e3810b049e0e7c05c8a87073a1d2410381e3030e00f43758dbf036632841ea811e83670adc21a8dab0a560d746de411f824e33d490e8885111e1e4c08f41279a2233646c1836d1b15047e349811f0fea29b208fc6930fea35946c1926f1a3500f610381d918a214441da92d90a8211fc2dc85c90c7643046df82b70c22031c1469023007a193c66e403d823e41ac7ce9075007a45ca052c54300be09a412f800f0da6101409c8059021609c4127801914ae233444781270dd602941218153086a069e6508169884a0a620a9c01914ae23343c9888f110e314417a84a1049a23a477b8da4814b150c00c8a5711aa22244668793111e1014085824f01722a1c1ce820703c6029465083c507aa188427f8da91b0a487466040a58032295c46a888911a61e044668793110e31441d982f50942029424084af0bbe1ac41238d92814b0064052412780be097c02c888704de06dc00786d3080a0cf413881271d5e3ac42e48540824f0064387839f073a1d2410381870dfa150415f85b9020f39146c240a598a2295c46688d507ba223c3c98889014a0ba40838355066e486c0b441078bbe0d5450f8a5b10be279a052c259243636d202cc05f001e09a400d805f04de097c00781230f6a101c02c80a50b5613bc12880c503b60e7421e869507320c0c20840c593ea1672052c00f0d824a8c02f826f04be048c3da840700b202b42be82690b8e00ec5f68211153e410202cc1b70fe61c8c0aa8106801f017c19e825f04e209bc3878059014a04fc07c812702a61c9400791070ba9003e02f825f04d214b40074079802a1f4c39b8478801f01642e380a5024e017c19e826f027e03e40a9872504e20764056857d04be161c0ae810b04d21c3c2358749131a003c10890511fda40ac062834d0cf231d2007c0ad0afa017c12f858702ba09c4134832f001e156487f83fb0c8d003e02f827103b202b42be825f0b0e0574134832f073a0d2414182b3094a003c34c807882a7017c12f87610eea0e7c235846d21c207a41be412780be09bc052813f01f2016419e8269024e23442cc846b0ea60baa093c0a500b24a8c056857d00be0574085825f04e209a42e3803b042241448448fed0a5a03162e3857d015a084477281d9041e06cc35782331c7e05ac53140b38852194405140a7869217b2052c05900be0cf412f8269023a049c0d383d7014a029c39a85071ce21c943a980b308d5029e052812700be097c0d383d7023a016419e810b04d209bc2a185710a061c940a982b511860f042cd80a9018a3b4404d85e1014d0ad6392833d0e1e02cc10885c70e4a11ac27c87490dfa0f0400a869b056e2fb44829057208e0b0c7cd415380b202942b887250a06150c093805f04be069c1eb811d067a09c4134824f02a6230c1e080190b3616e476885e103fd054e0598c51003217a2052c12700be097c0d3811d021609c4134826f0e1e4a8c409840702a6140c01d82b50e8202941a382510d1224143ee80a6868f017c12f82690a590ad61eb83c3041e10d46d58dbd153e24ea0a9c40707ae04740a9842f08520a3c48f84b6814b0e748c582830569016602f826900b2029441742e78a4e29f212ccd1924da358a126c7f50c3a0d1c69240ef911e03ba0ffc271049e295c46688d5111e222415f80ef029336144bc8ce2814f2e54589844319ea0e2405340ef9b6a486c6d440a580be097c09381a707ae156c35384051ce21d4c1d290e10b923d6202cc05f04de097c0db833d021609c4134824f065e11ac3a887530ec21a9c09f841b01f203bc1f9858700b2) (ReplayFast.packedGroup 6 0xa3c137813f01fa03e40158737049e1c3c3ca865d108a107c01d80a923da20f42dc8a7d015a02cc2988d5d1a6223fc58940ad9a5a321c2998b0e815343ac53e8479015602a44cb40ab82160292054cd5d19ea36ac69882cf1625029e80281731f7d027e023800504be015c134882f008e09bc002825f00ae04fc07c82690ece0cf41cf90ff0c1e4ca2047c9f30e5e01962f889f080bf083c62882051a61015e2d68065023a4722023c0050e1e0cfc37d86f50dde1be41938229101a2634039829a806b2c4c1b58cbe80433144306400f8ac20b62002c32f00be097c134826f001e0d048f286ef0fc60ca49488005122e46c44c7882b043a43fc75886c102b6134404f8807062a090c35e8423084e107401080ad006a011c5ca8a7d008314ec0b38f511fba0b0c7eb403582da16047d84005801e0d0437792910652017c134826f0fc61be437a86fb23ca097c3878035000a43fc758843d00ae090c75f808f0d8215f4056829900ea010420e83b9014627f46df80b700324222020c04113fa0ecc22284d3085101060e381c500820e6c05385b703ce2474226811f014602da053c1c51eba26743ee83d508e1023e0078341000a47942ac805f04d209bc3f1825f21fe015c121803502ba1bbc94886fb04e20cbc2358753011e142405686190c8d023e2be81690a2d015e75886f90dde101c4a34005801e00d40ae83410dde4a44194805f04d209bc3f186fb23ca09c412f80a7038e1b042be80ad0152023c1dc840305721a6c1ce8a87043a03242e583090b360a3c0e28005149241748208fed00ae400a047c57d073a2a1c10e82b90d36023c0638309051e0c3c21783d5123d023e34d8c5f015a15f414680c9011e0d2404f899d088e166c76880a318f631cc4848343190d02a637c86ef080e47f40688947093e0a3c21840a7801e00d40ae83410dde4a44194805f04de1f8c37d91e504be13d405580cb051a0e745438207037a02a4284859d015a029a065c6f90dde101c2cc89468157003c01a83410dde4a4437d857d104e2a1c2864035801e0d04194805f04d209bc3f191e504e2097c16c8405015600d475881a502b605a4010403580be097c134827104de003c1a091e50fc60ca416c80ab0dde4a442a184050df21bec127832f01960ae434d80e7017e031c0ad839d061200842a08207051e0f140d784210ef616e430c869b020e36fc15b83db1f6605e401a4107910e295c466888f0c42041a073c0cb051a10141ce8169043a050c65040cb880a197c0aa8dd481571bbc94884050df21bec05580cb034a034430c40cba522101427a81370032375429540ab8dde4a442a184050df21bec12780cb034a02ac068c6f90dde197a065d2910a86101412784f5026e375414680ab8156083c15b8169194210d430340ab98be17a2052cdbd19ea34c43fc8daa811f0f543e98429216a100c0478478810f084415b908a80ff0adc1088a9f208d0166628853480872474216403d8ab60f5c202842e801f017c19e826904be1c3c00789172362263c0d88043007a071c369813900360e3c0f281db21fe3ac41cc84d1087a201c37983150d7a109c39a80ad0e4a0b545f9811f0422011c82990431f2e13ac31e403d801e46c402f833d04de097c387882b007a1d0437686f70f5e2632021c00f131e46c40c38207122e017c134833d04de09c412f824f036e2f8c01e86d3024604e400d838f080a3ac42688807062a1af42578427132614e438885b900860b9c4f98135008e0d540558a4506be2992021c7110086177c442888f00b236f467a8d31267a36aa02cc0471c89010e3888d9919b6344c6c280470f3d00f6115828301ce28e2007c05f04d2003c00d803d00be097c00786d300b20cf4137870f00861cfc2d58203018a451c1ce8775087a1c9416a89fc808700f40ae800f0272048c02f826904be1b4c0e38059067a042c138870f065e171c0528735015a1c94065804307aa063c03f82431d6207142528ebf00120eec16a808703c6034408fd05120f63e5484590ed2081034610884ab14ae23343c9835514823122043c5c7061612ac323407f873e03443a482d480871c3c02f825f04e20cf4007805904d21b4c09c803d02ba02940658735015a048c1978087048643fc75881c5094a3afc00486890bde0e9403f8753008607b2043c725027202b42e3815d0da6071c19e810b0e1e0e743b781db03c60eec34d82b9010e3f8428a904b206e3e1482f84690c79021e05685c718a2021c1088a49095614740bf83810cb5021e82090512006021c7ca40cb8e6a1c9405685c7074e02dc8288fed1dce0eec1da907301960b5406882431d6240ac75f834d050e422a068c5b701720e740f1847e819741948398a3102d605bc8068f21043a076c0f1828f20063e548448429205607ec06884d30906446a052c03d02ba003c09c805f04d2097c3698059021609c412785430afa1d84948877508da0e7c37686eb0e22081c212841f1d620f0c75f8435014a049c0658c5102a6176c08f8e3a82a713dc3fa888d112a228c43592ad07e2355a093cc511b0a1c0c6a18ca31b26344c6368b7909ae17ec18f40a58b8e314405b8b93014a049c94783811979049e6348a610b1634fc0a68ff28197352c6b380cb14dd047e44288e9111e1fd2052c7030e0a346201ec05f04d2003c00d805f04d2)) (q (ReplayFast.packedGroup 6 0xac19288d1037e005447e921f0bae0104746824f23ca2fe415b8035008e02aa020c03b000a003c47e91ad052e0b0474685d7049e01dc95184070082150c21783c50086011e16280d480872fe40f940418076001400788fd235a04bc14b82c11d1a4794015832511a206fc00a85d70216093c052403b8042001400788fd235a04bc14b82c11d1a00ac19288d1037e175c01687010e4e00ec39284bf00820244058863911ee3d6c15f4041800a175c0078297235a23f4746812f05824794015832511a206fc010803b110e1c9c0168725097e042c39688cd111e1e4c15f880907fa13cc1c48b828043001400788fd00ee44740fb83150c32001488e8077001e07dc18a88fd235a04bc14b82c11d1a4794015832511a206fc00a85d7049e00845fc82b7006a01045ca83891616030c580404197220e24587403583b220944498781006a017c6c1817119c100d66dc872f1b4d005622283d5008e00545684021800a447400781f7110e175c47e82c1080a15a48d6829700ee008447b803501aa0e2424b4035800a01dc2eb800f052e46b447e81f70ad20b04202911d03b2221c01083251d1a23440d191e50216093c412874711261f2402f84971192075a010d1e502163a3412780410e5a0f1446688d3085603bc3c084af0d6203a440481a705ea088c1c48b7c801f003c1348062801f016400280350a4a04bc10b8077001e04ac010840f0bae1cd462f8063049e010c1078dbf056e14ac02b406380c60164002812f042e00b4010820300ee003c095802b0522090c03c4063800a04bc10b8059006a01dc007812b0042103c08b899880af076441288931182228c932805f01da32ac6ce81c91b45010e62f8019110e14d4021805680bf1cbc86b8ce524360f2c68f40578032317c6d4810f00ae1cbc86b83cb1a4d0166002812f042e01dc007812b0042103c01682030a4a00d42eb8065019e28f41a08ed113f6168c8a382aa8043001401a800f0e6a175c29281d900ee04ac097821718be0084127826900be018c00c88870a6a0164021c04303b2317c46088251146224c03d8d7d01aa36940e48cac80f700643978d2b24360e82031c20f1b7e36f46d5866d0e5d017e62f8407007610bc1078dbd1b560f144e94021801e00140978217005a00d403b833f00ca098c19f8345000a00840c8806305ca06c41ce4021800a01dc01a812f042e003c19f80650df21bbc37d834502161cd42eb85250256058c02f86190b8e00b415c869b0056070c0ec8c5f004216c41e7820f04220adc03d901f0c0e49948239061200e3c9424282f303fa00dc06c8e668043171c34d81d918be16d40108899010e0f1462f8ebb0c1a14d4279872d086a0b441e3891b021e0c8446688cb0786185c19884690c91019637c86ef080e0194180843080bf101429e81870739010e2f880d4801f00140978217005a00d403b8569001e080c02f826900fa103c03f843d06e23ac42d1859d07720ecc3a9804280ff001402f82690ad201f40978217001e00b4101802b00f32a1c0de80c4801f00142bd85d70a4a15a42a1805f049e09a403e800f00f20e341078211019501f609780770175003e00280350a4a017c134812f042e00b415c824f0ad2171c2bd8543001e1a6c03f807998be006475d8534801f00142eb80350a4a017c13485690af607642a1812f042e317c03b84070c1600ec10782111b7a236c435800f06821bbc0688065128e0a2c345849f0cfe181c216893d078a4bcc21f400f801e001202fc005006a04bc10b802d00ee0cfc02f8eb1222e098c032c40723f9017e002800f0689016669785511b2d015e66b85511989011e1ea807880831cb4466888f0f261884149403580ee134418a402198a2136c02f400f83260e72002c00f131e001426686bd060e151c12f85e311660e6402b882e801f001413f87670e1e011c8ec858d068a0d048f2825f04de1bd4377800f00ae1f8c406929102ba026c285805900820f5420784c308f210d41dc84291d06150c1c6802114fa35ec64580351a61008600c802080831a6c406824f0ece1a243ad85a500ca3a0c758844d011e0adc6de8b9514fa36fc1d28041020e05cc03e408f98be006475d82810a6901963b385e70749016637c86ef080e196434a839e808f00144068005008e097c02b8269105e0014023825f00ae09c404f85770ece0e7c1d2838d051e09bc09f80fd005609a439b833d0836093c13f870f065e43fc7588399100e1bcc02c83c5084a0fd4211841911b248f432e91d708ae16e4032820f172a0adc6de80b7014601f40b98a7c80fb17747fa86af0ac9019600c807d14ee05b453d89f300ca275203ec019073e0e3407380ac80b300143b38047073e0e941cc86f304fe3ac4403826904be43fc02b82710aee09bc09f80f900561cdc19e841b049e1c3c0549107148e1c4439285610b7e1144083847900b22e5415b8dbd035201f40b98a7913b228cc04280cc80fb028c842807d19e5016600c80b314ee023c02c410789861a2408d40b380320e9410380b301cf028c2aa83c71a561cbc4f940b381660d541d840cb9af6322c6988b13092a32fa05bcd2d190e2c3c6bb8495197502ce65e8b111af234dc69740ad821e32f45888d791a5e125464440a9800a1d9c023809f073e0e941cc86f304fe3ac4403826904be015c1388577040e) (q (ReplayFast.packedGroup 6 0x19c8988184805700141aa83510aee2f9c0a68db7101a044c386856d0b5a25ec08e84e9181205a47268e4b0bf23fbc0c1802b02f601d40398fa5027a034c07e80f91ea60f1405381cf1041044e089835106aa00145544113957e0d5c0028a948223044c0888b9a83170ab41cb837a8137382c04d8f49007505a68dc816881af035c1538037076d040e0c58e8902be040c5dc41e586e645220a2c3c90289005600a8d0b14d90056333801481fb050409e80fd0a0d046e3ac81e50235034e8af84590c61022606984b5011107ce71a8e310eb501b63b0806d252107b60fa8923043d025634387d3012a00320f5c351188d07a651a8a7b096229920b4c1691811079e00f911483c7227c33741df990e016c63941db8afe171a0ecc7b308121584218417982f22ca20bfc17f1f3e2aa20ebc27704ca00ba0d7c1af058e311c2a98c6a8293052417340c181822caa0eacab5010a2cda0a7c751029d072611e800504f500962fd909f004a21ec43e889110a6186c35487fa838b09540028baa8387095485741b78ada01820d9c4c314e906c6206872304f906be1638a16835309b437341a791ae174a0d2c029003a09ea0d0c6850c12099431540e381c6244a0cdc26d013d066614e894e832b16b42b7890b0f5e0f7c283419188c206420c9c631120a0a6a0c8c4c306ca1a0c1f189552191063e00d8a9280831cb44698781008106066058a6f06ae36aa0bfcf9f182d05e65b18119152105ce21a877e82e30e1c64f416f8b1e1fd2022c2b7008905560aa869081ab137c06a416d8bf2011a0b4cc1b0cca30420aac1551129059e2e68bbd070e2b3a0aec15d16520e045de415d870a0dfc5a7400f84aa003a0adc4d711561d120aac86b09f505165ff896d17b504ae67a83cb1a6100ee2d9803b05f1047e01e8416808b01146de40f584aa0312070c04f04f5031638180f481870f5c24940a98fca0382052c2df10f20a42051c733097a0182050c7af05f902562db80950f2102761448298812f001402dc0190022203404b80110432016c09690d3015207aa02dc09d0142004410c809d2362058c051835300b62624622879f1869016e1a98bb500b61e8461e405b8022071c12980c512ba016c396409d814a004410c85b7013207b404e839c814b025c008880d002202940f880a50146030a07ac7d9192a003a051c0a30141030e05280c301420e1408f40a9a44a066a052c097045a00440528219012d029604b839d0022006c1cc8303226502768bd92aa80db1ba48cf405b91aa22244698781119a213c8c181f880230014008866b0152016c1a989171839016e008866b028a3222008c00500b600441a9806d01520554095809c80db016c00883530152025c5ee8551045a027202dc01106a61c5c04b805b18310046054815501ea02940548011106e025c5d68ac119120e1c804815b049e1a1c16f8a03055e0bd40368eba80232eb45608c49070e0042052c1550152029407acc6d026a152c7798c56814b03d404b80a502aa02a45d68c6d18561cf44b783e505ea224c62b86cd079a186a07ac0a5175a2b046158c490e7a046407a415b975a1f148828b4082ab025c11680a882a716cc2b988b6828b245c0544143898616bc1f086a30ada213428d85f50b261b8423c412b8a963bcc5f440a5814a04aa054c005028602a45da4143979a02a600c814301520d4c1c3809f049e1cbc64240a982a605141c1809f132a256c4ab8c0101422a4c04b8bbf04d609743d78157183a02a42a1854b00ee0bf45f48753150e475489a83a50fce124c20483d70f3210ac24e8f5881530e2439688d311aa1e044448171095248742ec82ef0151054e04f824f0e5e30620a2c47b012d050e4868aaa827f089c2b785a8826f0f2c27e412f886e3e32095cb9707062a52093c75905c9048e0028c0a80230464008411f9ffe095406140a198022f741298bcc8003000413f80a0823b23c43b188fb042602e208bc00518390336066898a821f0d541ab854f1739041e1aa83570aaa2e6a077c5a706c503b6272877681d318fc32040e789c2117a06ac73b21e90346024846e819f01243b640cd870e0dfc56340cba2f6453a062c7171891015e02b854b0aae292a048c09105c9030e5bc8b5704a62d92060caab010a2f3205dc4d7054902de0a281a0816726cc8f88e7107660bc2034c8ef00d102c617283a9074902b61f583d90fd502ae1f38238815308341049150814b0e1c1bf8aac81470d4c09a409f800a4a5c04b40818102280a04ec56b1801025e3938e291d51024616f809d017e0aea047ccc7010a2d8a03dc3b500f5018e0318c90810f19f447d407fa2be0e4c0cc407da1322c6203dc241227101e61b085570a9e2ba2032c06518aa1c6463e40658e361c746a7404b86de012a031c0630aae152c4f2406393ce153c5b4405f900228aa02cc2830745015e69e854f14bd011e3818e9e8087187c91c85f91b5d004e70580490026026c23b80c112cd010634f81951ded00ee0098476806b07544d3402b854205cc0c08fc880431bb437583c2802b199453c40118d9603d2007c703012d0016002847b000a175c00788fd243e0a5c8d6812f05823a348f2802b064a23440df80150216093c0108011006a00646ae8d991a621514052401180ee004418a40358076003c14b8005235a04bc1608e8d23ca) (ReplayFast.packedGroup 6 0x3f9487289128143059c71b816a80ff008400884e10ab6095c09283d70926043202cc01107ce008400281ad030101166b882e4807f452402c82ba802324e454c803f009e250401084e10922156c73880091de61c3439a8467000a03cc42480f70082174c08780cf0236074c53e8201002100fe49c875912823bcc010803f05be24b41724021808a24e4779855b15320a1403f81210ea613847fe830d21a64a5c1d2849319ce1014010853c80ff30dc29f84ca808b434c270830d016601fc1f38109013e156c39a85d702ce02840148009131e429414e8249046e01146d540a181421d6405f82de80ff156c8698ef3016604241eb84e1061a1f3c1bb880510360abc1d680a100fe049a05fc75905ca0aec05f8474816704241eb84e1061a02cc1bb823d150e0282059c00907ae1384186855b0e1a02cc120802f082e0564097819c8167434c2ad80b30186056409081c119f105ae0b68daa829700bc3e8917e8213434c779816f02123ac40b5410987ae04240b7814b0266156c1eb84e1061a434c20b82af06560b7c3a8817119ce0e920b8c5390b8644d43f3414b89c20c34158875905be45ec0a582ff07320abc64e802e82df04241eb816f02e2458c0ac849282e31e7493c855b0b921274432416f87ae04842494109821210641eb825d09c20c3448041099de6434c204816b07ae138418687d102de028420b802f0eb2056408481e505bd05be77984e1061a0f5c3e8841902ea00243868029055e0df41ca8529052905ae45e883b0f7e0b72004cef30012434c29b92968013156c3a0876f1d621ba427086f50de21d340d88b07001104be20c84251f4d043e8b685d2821b027c00287350cc5032e1128d5c815306fc11f407985ca032c16e406380520074883810c80af09540b7402780ae17940134057879e001401380630a96015a025c5b301da012c1f68683026239c404d4063804e150c031809f07ce09844b582730f5e181487b4063812e0014191405798020d4c097402780320a0404b805700020014013873912be043c2a1809f0e4e0e141c3806300f2099413b80a8821f257c1a984dd021e0f94505405780ae025c0b5897b050105ae6a3854f14d1005600a8a710ca6299a0afc381250104be097921f18d504be2b9809718c60d6c75183e70032027c62c838b00ee09b40c9869d185a319c4fd81d5025d05562a58e24829f15340f0400f8bf2003a0a6c3ed009612e402780fc8167138c39980b281fb03f4287407d8df601f20a0c7590bd5039e24880e6807f156c01f411d925e08e208ac5fd24e5044e165826d1f4504461ec92b4820f0154932845510410416383899e81cb0f8477984c3109a15b40a1814f09c6452c37080e4806700cc01c8f8881d309d461440c781d22cfa015c02b0ae215cc53e402b8ada15c42b980c70ae6001450283530055040e271859d0dfe1afc6fa408f811e02148d240e9838a31d206dc2ad0129034e0028c1e818f298c26e800513f1029e3b092a3000201ce1d2828322da28da036c001005631b2033c005008100ae002802b00cd010604b82da805700140158a190e1231dc5d6870325464a443b0873518fe1c4439085f918ae010464486650ae2312408a92e309ae0d64434886310ce0a9461c889318561fd41258333028238cc3ec40418e6a1d840ab8b4104aa150c2b891cb189230e408a87f9190900ae0028a190056010403392910e6a03a488f86eb0a8610844b286290c4a01cc3ac8685040e082c89f8cc31581019e05380671431010650c804100ce029c020c76123f21cd42a1911f01d200ac50c804100e605f40b5817700da3c0c8478f0880e730e45d68c491912315c90e912524d5010639a854325221bac074802b000210943128a030d0a3af403a82070456006c3268041246201b661c84b1191101063828c48805701042d9806d0d06286400083e32256189412786eb2522044c0d7811105ee00ac1ab801917362c5460c838907dd010603689170d06286400083e308c244ac312824f0dd64a4408981ed05ee01cc0d7802b06ae00644d88969183201045d2402b80562eac6418f9f0e72086a039c20b0d060f8c312846103ea19142678ef301f2004c2a18f6d0b72031c641873900e5031e51780191c8901ce5d5870702e101b603985b70d0601b4053cea9175501ce50c86830b6e01b4033c35719150006000857700cb0014995402b83d62f6a008c933179500060008563000a2034089856100ce00441ab835505b625ec043802b0282044408389b100ca3ec433481051749019e0008563000a13140008563191501962b0827f0ece0e941cf8303019210242e085390206465a015c27f0ece00ac064860f073d00ae06381d8800300142bb8001098a00042bb8c8a800300044068577022600441ab8355005600145d181410222002c04f8461162a2e6448285fe805700141aa8357101a00444bd8ba2800320340008005005600441ab8ba300ca25ec5cd4065800a00040158357173a2e9440680111746043c2bb8113252a21ac46a8e25010e26c2015c577191600062bb835500ca0d444068113000a2f9c0a6802b17b6123c0a084d7252a1524431886d10de1edc28f83f700ce0c540028db7101a306c053851900e62f2c0428000814f001406d815f02d23e92039cbe709ae130c0c8842d18120f140aa40678ece)))) (q (q (ReplayFast.packedGroup 6 0x6842b9850709aa12cc0998017000e013402c873b1de600a404b8ebb004e006405d4029930e016439d80cb02ce36f46d585fb0552307c18e8cbe803f00b4014801e805b1d4434381428053130c2d9822e803f06dc2d981b3009215b400b80050145005e3608017002200a200bc97302720f8460680138082198a003c04d000e004c00f83e1002e16cc0948042803f001c009801f000e004c026802d024a006c04a80171f160b82016c3e1002e16cc01680439c16007e04c801a80271004003c04d07c2004c2b681b7000e21340768687017a0cac273805b01a1004e02680590e763bcc00986830d0e007c04b8027003205440028656803f004c3438683009a3bcc02c8211009629f46d5870300a6010c2a1801f00c1014e002817e80871cec45788851b3244bc589401f80261a0c025804d07c21a1c2d985070df601f41b4801f03ce010c746404b809a3bcc00986870d06016439d83e10b6615cc25981330a0e261c0bf84d50fb236ac60f8d5d1b7a322c2fd83bc8027004c0268ef300960844002898700a6198a02dc13b0b662164195809a80a716cc1f0804d00b215cc259813102a6141c19584d502fe05cc01d4013809a3bcc02585c7007e004c1f08466802711842d98ef312d6004c322404b9de63aec04b8701009a016439d802700321cb43f0804b000a019c25981530656195c3ec404b80960014029404b8ae6012a029c5b3014e0532026c0a9240d012e1c8804a806f1cb446a88891eca177a01ac11915ba0cea019c3cb00d604da003c0e5036d000e07c8003000e1d3c3aa80fb0d75001e8e180038532000c3a7829b047611b2001c0351bd203248d58003057a01c401a8edd00663bc432a8ec7085a18bc38780111c021e143c388470ee644344628ed3074e001c02680531c3900ce38782ef0d5a0c4440181ab00223802001c28900e200d406487570e161d3c384870d0eaa1c3c06180030caa3b7477882ef09161ab401b8e73207202bc07080331d72387424081f308e641dc22d808900b6023a01bcdc7006e1c2438786ad183a0bbc385870d20ee459c16482550f1e369c68c88611312063411840038192030c8d5828900e200d4317870b0e1e3b747638083085a121c34583c520721654739803722ce1e143c388470fb64434769804d21fa3a5400180d723fe096a061c0351bd1022e02d882280e33ab401ac74f051600d4077840b11c500d606480351bb23a942168e9d090e0364317870f0022380c70083a7000e0ebc3c38ea10ee6013470280538e161c343878289053640e402982bd08a6022a01ac62f01921c2c386870f006a46ac06186ab0d5e3b8432a8ec1085a0a2414d903900220af403887850f0e211c3b9910d1d9a0ecc0268053117e384a061c0350c5e1c2c384870f002211cc038805b03c61e3201ac7090e1e03246f086af0c5e1c2c01a80c301c611ca061cde50192378406f86af0e1219bc643889d10061c243878c1d06361c34696870b0e9e03bc2b482cd062e356415e80c2806b03243ab87090e1a150c3b48035045e16c2064c29b0e9e0e941cf80eb01f60a6411d8303051a020c24d80c881f71d3c20940f980ee03ba079c49d094e2192077c70f00221c2c384804114f9038e387805a81a717ec08340cf80160b2c0cc8db6819b062c33d80c88187369c587882308f902fe00a8a7c816f067c05b40bb819a0bd205cc99b05e902ce4918077033d02c6008806481530014053c011005502863ae90c70cfa1d7436184211295024638c80ba80ff33c420b86090c4a1404313407b8ff6470408a4075831e1f32036c723250610343d1903880c715a43dd840d0912204a010c0110041016602c8d7b0e6a00145fa8c6100b235ec2bd881e80b3202c0028bf480870b5c0e4403f865e034a014c02b00c1004e1f686830c5a478c4b981f50206004a010c7350af6281200ac0050023058c008835106aa034c00a85cf00421d7446e86c9062a157421386c30d7a02e40148eb1100d00a60ab801b22da46c2010c01106a20d5406987350042074494886ed0dd61c8491980290ae200441a88be9007e005425885cf00220d445958bdd0e0a135c0a787ed00862214444879302be4a545df89ff1555010e00a801106a20d5406987350a861d84898921c807f00441a88bcc805300441a88116804300441a8811700220d44605801106a20d540698163014e00441a88c19002a0d5406992a30ec21cd4384911f252215c43748c1317ba2fa41fc8359165642dc5e6401580220d441aa80d30aee3002008c16300d90026004885705da00840b2855b09c206c48f885c921c2174c1b3400980120ac4002802100220fa403f813d01f203ec0d68059012e0f9c1e28ef30e1a03bc01483690cc20a7415b803f012e36dc44692fd0d2200540b4835103bd00fe451807a8053079c6db81670052093c0488681007e186497e403f82ce2fe44c390d480532fe40b68db6801301fc0d68059012e36dc00883e7000a0fa41eb83c50b4e38dc014824f001200bc054816702d500a63a9875900fe004477980b080131c342708ef30ab60024010801107ce0f5c00281ad00b2025c03f87590ea616b42d3850500521bbc12783c5007e069c021888d1146157403a82b700c60a7403dc6771b79018e071837d178e250c53e403f849e02846db40298052018c03d803f0202) (ReplayFast.packedGroup 6 0x2c00c87030e76014c2fd843700d6001401c831b004a002403480a709b222d43fd88511122219c19c933c804b039402280b301a9008e06b81a3001a01d4016807d001600640298023004a0024072804504ce0232012c07500d2029c0124023886e00b40328023001201a40a485f2804701bc07280450a9a1622006c0430b6e0264001882903de003410c839b000e0de419686e680171d0400580d70196008c17180510946036c37d80d1019e0de40eb814b0736024c03c40518196035c0664041886e01d2005c80d0082076c00481a90b72055c029800b015202542fe80750b0a136403440418082002c054404188ce055c317809500a606a41e2804100f601d2020c1a907b203840ab862f0d361a14257826d1a6a333c05687e704864064256402d80fa12c403740238196035c011802d00b21bdc1df86850296075c33a862a8047035c06580de801b1a1c2db809901fe3054011800d0976131c51f87bf255500ee01c811900c1007e06c801e802f005c017c47b0001005e21080eb082a01441f483d70076138417687230546038c06380c9239e03dc409802f002e1eea01dc41507d203ac24c80450842108c07583c50172032476880410076027436340b9895e014c0038075011a16ec0374051806e014421180b880a303ac24d849f0cba01442828133025a0484076c289148502e621080eb0936127405c80ed244a00ec39d910307ce00641e28f63000a00e402985fb252e093c023838700c103b6210819c80830324020408780a617ec39d809f008e209404388530ff503ae67580eb07ce1862075cceb015212bc0754089811201aa075c0050072055c02683c5000e0f9c03a80190386225442a846300c202fe00280be81d3009c064850881cb01bc2dd8044804b136401240e38afe1722070c57f089d01662ce805881bf167c02c40db8b42016206cc1bb00b1035e0dc805881a313bc02c40cf89e20162065c5ab00b103262d38058818f1cfc02c40b7822602da062c707066902ee26080ba8187172c92c85c881831c1c0ad40bf9ee202c2033c31d0636019a044c35100c9021e0438255011102f6440801281771a5c35c40b989c2157c5dc4019803236aa05bc019019d00fe00c803e8167006406540af803205e2054c0191b6d029e00c812a814700640ae409f803205fa04dc01902cd025e00c85c4812b006415b408f80322fe2044c01916a9021e00c8bca810700645b1408180322dda03ec0191b7d01d600c8cf480e3006465f406f80323662035c019191501a600c8d3080cf006461440638032321a030c0191625016e00c8b6c80a700646de404d80322e52024c0191bfd011600c8d5c8073006460f4037803202fa016c9c500b1009e2718058803b01dc10c9191032e15a414f801d02c10066002805300920d4c04b812300920d4c02281c7013e00445028019180215e4113807704e6179417d80b6803301241a98045038e1c5c00c8c13004e2a4c0408318804f173c2a18605008a071c04f801100920d4c502872700ee09cc0138145016e00b48098f730516190a013c3e72506009a00cc04906a600dc60e87170cd2006439681550aa2027c008804906a628145ee8be900ee098408f83fe803301241a98037183a19a40228019038e027c48287010fc22cac0608e1f05a500660248353006e30740088a05012e114c1168c0100ee013423083e31826006434d8c190d1a41ac793803900de1e1c41a83d107a60eac2a88ef680a701241a980970336048a01bc01100920d4c5028045038e027c02680370ad201dc44091fb215209cc3688052806f01241a9804d010e30040088a050e2e22048fd86d1095e0f2400c8036809b01241a980970245012604b8c770e4e02c403b805b0092001c1f385730d3a10bc24d804d05f61792026c077123e10e43508a370b7a0aaa024cbad1406016c02281c70e4e02c403b809f04e6098402683870091016e39380b100ee027c1398045038e22048fd90a9175e1b4421080538fe202da025c7f101650116022804b158101361138579032a02da025c045012e31dc393819b0162203400d864d140620344218f7100ee012609a87010fb21f8400c815114ae2a8c7134045812e1c5c1a98045024600445028843101a30040cd808117ba006403a818c808b0d4c5554043836a026434392ab008a036a020c59b00b100ee7b68058805b28144798063079100a619780128007000c1a7401f80061f2a00bc0030489001e6758005000e029c00b4007803e001c033401f807e007a00bc683000e005c1f085b30a0e018407e86f725a1007e3318007803e005c003804d00b20f842d98ef30ae612cc09985070216135401486830d0e01a40168069130e1cec46d88c10e8e1f6443f8583102200ec021804100920cec18d80e88093031c12a8615077a2db2020c0c501ea0104063871d16d9010e6008aa9177a29545f340418fb2224446080c501ea031c5c6831b06e900ee6d18c09160232ac10a8b80805b016439d8097004e006405c40298052010404b802d130100a602084b30266007c02680170e020f840988029007610d400380690b6615cc28384d500b23bcc3f6877e808312cc0998c1f009a005c1f084b3026200a401d8435000e04cc03485b30ae6141c26a80590e0e1dfc00f804d1de60842016c573099d00a62d983e102a6)) (q (ReplayFast.packedGroup 5 0x3e01f800f00722204044400f806e014c39c803f012a004c0118019130e003c03e80750c32034a007c03f003a008c007803180720e1c02b402380be002a00ec00b0012004c4b580950016014c01f80191086013c04d804100a9004e003800a8003002409f8000801f002c03e8619007200640548043009a003c03c873b0216005402c400b80460074038800b070e015c009400b8e0e023c3a38811003e002c197803b00530cec12780468027023c014802f00161c1c197809f010200d48fa80128053023c0058061005204144358069005e046490c806e80530af40148035008900a6038801d806e002c383837f0e7a1d1c408832f252e093c01d82748027002c1978083015e486402d400b803a002c0388707003a002c04b837f12de22a4019874710220cbc014824f04ea042c009821900ee220c2e9803080530074005896f115200cc014821900ee3af40524033806602dc029401d901a0cbc0588add0e0e0cbc00680a3012e1d1c408808900ce25c400e403380fa00f4002815700da0064031809f0046093c035831b122e01d4019806880db01f4025c01500ca00f485491fb093e19f403b8299060a1a945d781110842012a031c0bf00f9013e01380c90ae603a428383d7028e013a02fc00912d501760858059805603a202bc00b00c1013e06d8a5300b1011e746803900d60d4494b8064806b206401a403da52e00da019c32f00760f2c19d80f1101e21ac0194035811e008c383832f013e1f64884800900d201840358011063600d4032403b807601a200fc31b00d500262ad804700120f9c1ff8f5f15060174304804f01ce03dc02f4009808e156c02b82ed001249e48e787590ea6032405d80e28013001402b82ed09c2156c93d8047081a1c8c42b81ad00321c0c0038009036203dc0c38189061a1a3c3b4803d085e12bc2608465078a141404380c3003e06f202bc1ad000a02f4023c55b00ae1c8c206804707ce0472023c0470ab6138402b81b10266215c93d8189001201b414d4057808e156c0d6800500ae480c89d875900ba01fc0584057800a06b40048043130e006405480470216015c3ec910900f2022c60e891900c501e605480190086015c336804d001e00e2021c0a30086027a02bc6d5009a01f402b8038808f06b4004855b09c20ffc8ee8257239e00641e280c90e76001404f8079015217e40238671011501e62ad91cf019249e4176807901e6038a03cc1ad000a0ffc0094051802a07c40324043901a0032011c0050071003600d800b901a055c00580cb0046003406880cf0296072c189829a801b032c0c5867b01b6037402c400b801a01d4016807d00de) (q (ReplayFast.packedGroup 4 0x86400a8a648027003c10c800b000a004453d400d8002001c0078219001a1cd42a1800525224a8c38887210022289c39e837f14a229cc52280c10bfa29da007c7750001002e00088dd0aee447c90f800b02ae003c00a8a51002e00640098a728033001c52240178002028453740138002003439a8543099217e443180910036289a007c0151469003600080050041002e00080b51cfd00263b08072800f33ac000c00b0002002c0038013001a003c01f8053002e00e47b580190bf6019c38380530016002403a84370049005e029800b0012039404b80a300721c1c460807510ee10dc64b80448027002c013801303ba00da009c00d0016001c0278036801b002c003803f0072014c0478013007e00c400640138e0e230443b800b0012011403a8049003e004c072912c80271c1c3a3881100160174014400d8016001c01f801d130e00640068013007e002c01c806f00fa01d40268049005a018412a8065002e1a74004802b00ee10bc155849b0871005e042800b078a4a9441691a9002e385200ec00f00163a44006801d04c209cc127803f013e1d64311808f001600e4026806b0a2e031418d810b0399007600780ab0015004e00580070026003c025800b02ae00fc01c804900ca00ac94b8077053205040d28a4f01d9004e005815700a1) (ReplayFast.packedGroup 2 0x2487c017800500060022002d2a30001000e0018001001e086488f800500222942001c0010026005c9518761001e08840068003000e0864103800b0e6a150c00a8a4503d228d453985df06b22214537879325e64a441e286eb21a2264200bc00f0442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35670 : (runProg 6 (evenMask 217) (s35670,get4 s35670 0) p35670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h88 h91 h94 h96 h100 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7340,(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4796,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5402 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u57 Z2524 57),Z6052,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z247,Z3756,(R Z7842 u116 116),Z247⟩,⟨(R Z940 u20 20),(R Z4922 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1976,(R (R Z5503 u91 91) u117 117),Z1976,Z1976⟩,⟨(R u126 Z2813 126),Z6436,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4055,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5045,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R (R Z5760 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6733,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4575 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1509 62),Z5301,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,Z5840,Z2310,Z2310⟩,⟨Z3335,(R (R Z6990 u88 88) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3595,Z7601,(R u65 Z23 65)⟩,⟨(R u96 Z800 96),Z4820,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1855 100),(R Z5421 u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2586 u54 54),Z6100,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R Z297 u69 69),Z3800,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1032,Z4946,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5568 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6510 u88 88),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z470,Z4219,Z470,Z470⟩,⟨(R u57 Z1250 57),Z5202,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,Z5780,Z2220,Z2220⟩,⟨(R u121 Z3047 121),Z6878,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4667,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5320 u91 91),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2346,(R Z5857 u117 117),Z2346,Z2346⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7682,(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4865,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z5468 u91 91),Z1898,Z1898⟩,⟨Z2630,(R Z6192 u88 88),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R (R (R Z4965 u63 63) u91 91) u127 127),Z1078,Z1078⟩,⟨(R u100 Z2062 100),Z5711,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2929 u88 88) u116 116),Z6634,(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨Z489,Z4286,Z489,Z489⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5221 u63 63) u91 91) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2241,Z5800,Z2241,Z2241⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6897,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4723,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z5364,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2432,Z5902,Z2432,Z2432⟩,⟨Z3451,Z7187,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,Z7795,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),Z4886,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5487 u63 63) u91 91) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2664 u116 116),Z6292,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3876,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5017 u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2112 121),Z5741,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2950 121),Z6686,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4357 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1452,Z5274,Z1452,Z1452⟩,⟨(R u100 Z2273 100),(R (R Z5822 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6934,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z685,Z4770,Z685,Z685⟩,⟨(R u100 Z1749 100),Z5384,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2485,Z6010,Z2485,Z2485⟩,⟨Z3498,Z7261,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3551,Z7428,(R u1 Z10 1)⟩,⟨Z762,(R Z4803 u91 91),Z762,Z762⟩,⟨(R u100 Z1796 100),Z5406,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2542 121),Z6066,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3762,(R Z7849 u116 116),Z269⟩,⟨(R u84 Z947 84),Z4931,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u117 117),(R Z6452 u88 88),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z436,Z4067,Z436,Z436⟩,⟨(R Z1177 u88 88),(R Z5051 u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6759,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,(R (R Z4587 u63 63) u127 127),Z574,Z574⟩,⟨(R u62 Z1520 62),(R (R Z5306 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2319 u46 46),Z5844,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,(R Z7014 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z7625 u116 116),(R u65 Z31 65)⟩,⟨(R u96 Z804 96),Z4849,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5429 u91 91),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2610 u116 116),Z6142,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,Z4950,Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z5574,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,(R Z6520 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z477,Z4227,Z477,Z477⟩,⟨(R u121 Z1271 121),Z5206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R Z5784 u117 117),Z2226,Z2226⟩,⟨(R u28 Z3080 28),Z6884,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z609,Z4681,Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z5324 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2382 126),(R (R Z5861 u63 63) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z7112,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7687 u116 116),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z4870,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u69 69),(R (R (R Z5472 u63 63) u91 91) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2634,Z6224,Z2634,Z2634⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3854,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1087,Z4974,Z1087,Z1087⟩,⟨Z2071,(R (R Z5716 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u57 Z2936 57),(R Z6648 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z493,(R Z4298 u117 117),Z493,Z493⟩,⟨(R u28 Z1346 28),Z5230,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2246,Z5804,Z2246,Z2246⟩,⟨(R u126 Z3195 126),Z6905,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z653,Z4735,Z653,Z653⟩,⟨Z1720,Z5370,Z1720,Z1720⟩,⟨(R (R Z2451 u79 79) u127 127),Z5954,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3458,(R Z7200 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,Z7816,(R Z162 u20 20)⟩,⟨(R u84 Z901 84),(R Z4890 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1954,(R Z5491 u91 91),Z1954,Z1954⟩,⟨Z2671,(R Z6344 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z5022,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5745,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),(R Z6696 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z551,(R Z4407 u117 117),Z551,Z551⟩,⟨Z1469,Z5278,Z1469,Z1469⟩,⟨(R u100 Z2277 100),(R Z5828 u117 117),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3317,(R Z6957 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),Z4778,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1753 100),(R (R Z5389 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2495,(R Z6022 u116 116),Z2495,Z2495⟩,⟨Z3505,Z7284,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,Z7498,(R u1 Z14 1)⟩,⟨Z780,(R Z4808 u91 91),Z780,Z780⟩,⟨Z1808,Z5410,Z1808,Z1808⟩,⟨Z2560,Z6080,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3778,Z289,Z289⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4935,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u7 Z1993 7),(R Z5547 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u63 63),Z6480,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z452,(R Z4107 u117 117),Z452,Z452⟩,⟨(R Z1205 u20 20),(R (R Z5055 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨Z3018,Z6789,Z3018,Z3018⟩⟩,⟨⟨Z583,(R Z4633 u117 117),Z583,Z583⟩,⟨(R (R Z1576 u32 32) u63 63),Z5310,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2330,(R Z5848 u117 117),Z2330,Z2330⟩,⟨Z3372,(R Z7029 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7638 u88 88),Z35⟩,⟨(R u1 Z817 1),Z4856,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5459 u91 91),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2614,(R Z6162 u116 116),Z2614,Z2614⟩⟩,⟨⟨(R u7 Z309 7),Z3821,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1060,(R Z4956 u91 91),Z1060,Z1060⟩,⟨Z2044,Z5578,Z2044,Z2044⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6532 u88 88),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z481,Z4247,Z481,Z481⟩,⟨(R u28 Z1291 28),(R Z5212 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2233,(R (R Z5788 u63 63) u127 127),Z2233,Z2233⟩,⟨(R (R Z3119 u92 92) u116 116),Z6888,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z624,(R (R Z4706 u63 63) u127 127),Z624,Z624⟩,⟨(R u65 Z1689 65),Z5331,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2390 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z7168 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R Z7727 u88 88),(R u65 Z70 65)⟩,⟨Z869,(R (R Z4875 u63 63) u127 127),Z869,Z869⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z5477 u91 91) u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2656,Z6244,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1101 u54 54),(R (R Z4978 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2075 100),(R (R Z5724 u63 63) u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2942 57),Z6664,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z515,Z4303,Z515,Z515⟩,⟨(R u28 Z1397 28),(R (R Z5234 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2254,(R (R Z5810 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3201 126),Z6913,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z669,Z4744,Z669,Z669⟩,⟨(R Z1735 u36 36),Z5375,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2459,Z5968,Z2459,Z2459⟩,⟨Z3472,(R Z7225 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3718,(R Z7825 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z905 84),Z4895,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,(R (R Z5495 u91 91) u117 117),Z1960,Z1960⟩,⟨(R (R Z2692 u20 20) u36 36),Z6392,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3939,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),(R Z6710 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,(R Z4539 u117 117),Z555,Z555⟩,⟨Z1485,(R Z5288 u117 117),Z1485,Z1485⟩,⟨(R u100 Z2282 100),(R Z5832 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4783 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,Z5394,Z1757,Z1757⟩,⟨Z2504,Z6031,Z2504,Z2504⟩,⟨Z3521,Z7289,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7518 u88 88),(R u1 Z18 1)⟩,⟨(R u96 Z796 96),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1848 100),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2576,Z6090,Z2576,Z2576⟩⟩,⟨⟨Z293,Z3789,Z293,Z293⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z4941,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z5558 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2858,Z6492,Z2858,Z2858⟩⟩,⟨⟨Z459,(R (R Z4119 u63 63) u127 127),Z459,Z459⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨Z2200,Z5776,Z2200,Z2200⟩,⟨(R u57 Z3032 57),Z6857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z594,(R (R Z4647 u63 63) u127 127),Z594,Z594⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5316 u91 91),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2339,(R (R Z5852 u63 63) u127 127),Z2339,Z2339⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7673,(R u1 Z39 1)⟩,⟨Z833,Z4861,Z833,Z833⟩,⟨Z1893,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1893,Z1893⟩,⟨Z2623,Z6172,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3826,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z4961 u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2056 u36 36),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2925 u116 116),(R Z6622 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z485,Z4259,Z485,Z485⟩,⟨Z1305,(R Z5216 u91 91),Z1305,Z1305⟩,⟨Z2237,(R (R Z5795 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6893,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z635,(R Z4714 u117 117),Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5336 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R Z5869 u117 117),Z2401,Z2401⟩,⟨Z3443,(R Z7177 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,Z7778,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z886 u20 20),(R (R Z4882 u63 63) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1931,(R Z5481 u91 91),Z1931,Z1931⟩,⟨(R Z2660 u116 116),Z6272,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1112,(R (R Z5011 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z6676,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z523,(R (R Z4310 u63 63) u127 127),Z523,Z523⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5268,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2269,Z5814,Z2269,Z2269⟩,⟨(R u126 Z3207 126),Z6925,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4749,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1741 100),Z5379,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5986 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3486,(R Z7242 u88 88),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,(R Z7835 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,Z4901,Z910,Z910⟩,⟨Z1972,(R (R Z5499 u91 91) u117 117),Z1972,Z1972⟩,⟨(R Z2743 u54 54),(R Z6408 u88 88),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u65 Z418 65),Z3986,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u46 46),Z5755,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4551 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1496 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2286 100),(R (R Z5836 u63 63) u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3325,(R Z6980 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),Z4792,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u36 36),Z5398,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2509 57),Z6041,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7304,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7392,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4797,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1792 100),Z5403,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2525 57),Z6056,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z265,Z3758,(R Z7844 u116 116),Z265⟩,⟨(R Z941 u20 20),Z4926,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,(R (R Z5504 u91 91) u117 117),Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6440,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4058,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,(R Z5764 u117 117),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6743,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4579,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1510 62),(R (R Z5302 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,Z5841,Z2313,Z2313⟩,⟨Z3337,(R Z6991 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,Z7612,(R u65 Z25 65)⟩,⟨(R u96 Z801 96),(R Z4822 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1857 100),(R Z5425 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2605,Z6118,Z2605,Z2605⟩⟩,⟨⟨(R Z298 u69 69),Z3801,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R (R Z5571 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u127 127),(R Z6512 u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z472,Z4221,Z472,Z472⟩,⟨(R u57 Z1251 57),Z5203,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,Z5781,Z2221,Z2221⟩,⟨(R u121 Z3058 121),(R Z6879 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,(R (R Z4670 u63 63) u127 127),Z599,Z599⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5321 u91 91),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2347,(R Z5858 u117 117),Z2347,Z2347⟩,⟨Z3386,Z7050,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z7683 u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4866,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R Z5469 u91 91) u117 117),Z1899,Z1899⟩,⟨Z2631,Z6208,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z328 71),Z3835,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z4969,Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R Z5713 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2930 u88 88) u116 116),Z6636,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨Z490,Z4290,Z490,Z490⟩,⟨(R Z1339 u94 94),Z5225,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R (R Z5801 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u62 Z3183 62),Z6898,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4727 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,Z5366,Z1706,Z1706⟩,⟨Z2438,Z5926,Z2438,Z2438⟩,⟨Z3452,Z7189,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,Z7811,(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4887,Z895,Z895⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5488 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2665,Z6304,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),Z3877,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),Z5018,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),Z6688,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z546,(R Z4359 u91 91),Z546,Z546⟩,⟨Z1455,Z5275,Z1455,Z1455⟩,⟨Z2274,Z5825,Z2274,Z2274⟩,⟨(R u126 Z3304 126),Z6947,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z689,Z4774,Z689,Z689⟩,⟨(R u100 Z1750 100),(R Z5386 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2487,Z6012,Z2487,Z2487⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z7467,(R u1 Z11 1)⟩,⟨Z771,(R Z4804 u91 91),Z771,Z771⟩,⟨(R u100 Z1797 100),(R (R Z5407 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2547 121),Z6074,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3763,Z7850,Z270⟩,⟨(R u84 Z950 84),Z4932,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z6468,Z2825,Z2825⟩⟩,⟨⟨Z440,Z4082,Z440,Z440⟩,⟨Z1198,(R Z5052 u117 117),Z1198,Z1198⟩,⟨Z2186,Z5769,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6760,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z577,(R Z4607 u117 117),Z577,Z577⟩,⟨(R Z1521 u32 32),(R Z5307 u117 117),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2320 u46 46),Z5845,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z7627,(R u65 Z32 65)⟩,⟨(R Z806 u79 79),Z4852,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1866 100),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2611,Z6148,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z3808,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1050,(R (R Z4951 u63 63) u127 127),Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z5575,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R Z6524 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z478,Z4231,Z478,Z478⟩,⟨(R u121 Z1279 121),(R (R Z5207 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2228,Z2228⟩,⟨(R u28 Z3091 28),Z6885,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z615,Z4683,Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5325 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,Z7114,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z7701 u88 88),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z4872 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5474 u91 91),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2651,(R Z6227 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨Z1088,(R Z4975 u117 117),Z1088,Z1088⟩,⟨Z2072,(R Z5721 u117 117),Z2072,Z2072⟩,⟨(R u57 Z2938 57),Z6652,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z499,(R Z4299 u117 117),Z499,Z499⟩,⟨(R u28 Z1347 28),(R Z5231 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,(R (R Z5806 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u126 Z3197 126),Z6909,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,(R Z4736 u91 91),Z654,Z654⟩,⟨Z1729,Z5371,Z1729,Z1729⟩,⟨(R (R Z2452 u79 79) u127 127),Z5956,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3469,Z7201,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3713,(R Z7817 u116 116),(R Z163 u36 36)⟩,⟨(R u84 Z902 84),Z4891,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1955,(R Z5492 u91 91),Z1955,Z1955⟩,⟨Z2677,Z6348,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z369 71),Z3899,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5023,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),Z6700,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4411,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1470,Z5279,Z1470,Z1470⟩,⟨Z2278,Z5829,Z2278,Z2278⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R Z701 u94 94),(R Z4780 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1754 100),Z5390,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2500,Z6028,Z2500,Z2500⟩,⟨Z3506,(R Z7285 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,Z7506,(R u1 Z15 1)⟩,⟨(R Z782 u32 32),(R (R Z4809 u91 91) u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1817,(R (R Z5411 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2563,Z6082,Z2563,Z2563⟩⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R Z4936 u63 63) u127 127),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z5549,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u63 63),Z6484,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z453,Z4111,Z453,Z453⟩,⟨(R Z1206 u32 32),(R (R Z5056 u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2194,(R (R Z5773 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z3020 57),Z6823,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z585,(R Z4635 u117 117),Z585,Z585⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5311 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2332,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2332,Z2332⟩,⟨Z3373,Z7030,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7639 u88 88),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4857,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5460 u91 91) u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2618,(R Z6163 u116 116),Z2618,Z2618⟩⟩,⟨⟨(R u7 Z310 7),Z3823,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1070 u69 69),(R Z4957 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2052 u36 36),Z5579,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6612,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z482,(R (R Z4249 u63 63) u127 127),Z482,Z482⟩,⟨(R u28 Z1299 28),(R Z5213 u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2234,(R Z5792 u117 117),Z2234,Z2234⟩,⟨(R Z3120 u92 92),Z6889,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z625,(R (R Z4707 u63 63) u127 127),Z625,Z625⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z5866,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,(R Z7172 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R Z7728 u88 88) u116 116),(R u65 Z71 65)⟩,⟨Z873,(R Z4879 u117 117),Z873,Z873⟩,⟨Z1924,(R Z5478 u91 91),Z1924,Z1924⟩,⟨Z2657,Z6248,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1102 u54 54),(R Z5008 u117 117),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2080,Z5730,Z2080,Z2080⟩,⟨(R u57 Z2943 57),(R Z6666 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z517,Z4306,Z517,Z517⟩,⟨(R u28 Z1398 28),Z5265,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2255,(R Z5811 u117 117),Z2255,Z2255⟩,⟨(R u126 Z3202 126),(R Z6915 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z675 u46 46),Z4745,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1738 u36 36),Z5376,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2461,Z5972,Z2461,Z2461⟩,⟨Z3473,(R Z7227 u88 88),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3719,Z7827,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z906 84),(R (R Z4897 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1963,(R Z5496 u91 91),Z1963,Z1963⟩,⟨Z2735,(R Z6394 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z3947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5031,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z5750,Z2131,Z2131⟩,⟨(R u121 Z2959 121),(R Z6712 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4541,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,Z5290,Z1487,Z1487⟩,⟨(R u100 Z2283 100),(R Z5833 u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3322,Z6977,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R Z4784 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5395,Z1758,Z1758⟩,⟨Z2505,Z6032,Z2505,Z2505⟩,⟨Z3524,Z7291,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z7520 u88 88) u116 116),(R u65 Z19 65)⟩,⟨Z797,Z4816,Z797,Z797⟩,⟨(R u100 Z1849 100),Z5415,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2581 u54 54),Z6092,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R Z294 u69 69),Z3793,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z4942,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2010 71),Z5563,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6504 u88 88),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z461,Z4199,Z461,Z461⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5777,Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z6858,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4651,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1642 96),(R Z5317 u91 91),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3380,Z7035,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7675,(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4862,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z5464 u91 91),Z1894,Z1894⟩,⟨Z2625,Z6180,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z317 7),Z3827,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z4962 u91 91) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2057 100),Z5584,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6624 u116 116),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z486,Z4274,Z486,Z486⟩,⟨Z1313,(R (R Z5218 u91 91) u117 117),Z1313,Z1313⟩,⟨Z2238,Z5796,Z2238,Z2238⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6894,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z644,(R Z4715 u117 117),Z644,Z644⟩,⟨(R u65 Z1700 65),Z5337,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2402,Z2402⟩,⟨Z3445,Z7180,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,Z7779,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),Z4883,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1937,(R (R Z5484 u91 91) u117 117),Z1937,Z1937⟩,⟨(R Z2661 u116 116),Z6276,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,Z5012,Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),Z6680,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4311 u63 63) u127 127),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5270,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2270 100),(R (R Z5815 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6926,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z679,(R (R Z4750 u63 63) u127 127),Z679,Z679⟩,⟨Z1743,Z5380,Z1743,Z1743⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5988 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3489,(R Z7243 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,Z7837,(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,(R (R Z4902 u63 63) u127 127),Z915,Z915⟩,⟨Z1973,(R Z5500 u91 91),Z1973,Z1973⟩,⟨(R Z2744 u54 54),Z6424,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u65 Z421 65),Z4007,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5042,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2160,(R Z5757 u117 117),Z2160,Z2160⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4562,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1497 u94 94),Z5298,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2288 100),(R (R Z5837 u63 63) u127 127),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3326,(R Z6986 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4793,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u36 36),(R Z5399 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2512 57),Z6043,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3533,Z7306,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R Z7393 u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R (R Z4798 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1793 100),(R Z5404 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2535 121),(R Z6058 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3759,Z7845,Z267⟩,⟨(R Z942 u20 20),Z4927,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),(R Z6444 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4059,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5048,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z5766,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6744,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z568,Z4582,Z568,Z568⟩,⟨(R u62 Z1518 62),Z5304,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2316 u46 46),(R (R Z5842 u63 63) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3602,(R Z7621 u116 116),(R u65 Z26 65)⟩,⟨Z802,Z4823,Z802,Z802⟩,⟨(R u100 Z1859 100),(R (R Z5427 u91 91) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2607 u116 116),Z6134,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3803,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,(R Z4948 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5572,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6514 u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z473,Z4222,Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5204 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R (R Z5782 u63 63) u127 127),Z2222,Z2222⟩,⟨(R (R Z3069 u91 91) u127 127),Z6882,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z602,(R (R Z4671 u63 63) u127 127),Z602,Z602⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R Z5322 u91 91),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,⟨(R u126 Z2377 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7051 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7684,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z4867 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5470 u91 91),Z1902,Z1902⟩,⟨Z2632,Z6212,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3837,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1081,Z4972,Z1081,Z1081⟩,⟨(R u100 Z2068 100),Z5714,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2933 57),Z6640,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z491,Z4291,Z491,Z491⟩,⟨(R (R Z1340 u92 92) u94 94),Z5227,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨(R u62 Z3190 62),(R Z6899 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4730 u63 63) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨(R Z2449 u79 79),Z5942,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3454,Z7198,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,Z7812,(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R (R Z4888 u63 63) u127 127),Z897,Z897⟩,⟨Z1951,(R Z5489 u91 91),Z1951,Z1951⟩,⟨Z2667,(R Z6308 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z364 71),Z3878,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5019,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),(R Z5743 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z6691,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z548,(R (R (R Z4365 u63 63) u91 91) u127 127),Z548,Z548⟩,⟨Z1461,(R (R Z5276 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2275,Z5826,Z2275,Z2275⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6953,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z691,Z4775,Z691,Z691⟩,⟨(R u100 Z1751 100),Z5387,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2489,Z6014,Z2489,Z2489⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z7483,(R u1 Z12 1)⟩,⟨Z773,(R Z4806 u91 91),Z773,Z773⟩,⟨(R u100 Z1799 100),(R Z5408 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2548 121),Z6076,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z3775,(R Z7851 u116 116),Z287⟩,⟨(R Z969 u91 91),(R Z4933 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1990 7),Z5540,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z6472,Z2826,Z2826⟩⟩,⟨⟨Z447,Z4083,Z447,Z447⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2187,(R Z5770 u117 117),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z579,(R (R Z4618 u63 63) u127 127),Z579,Z579⟩,⟨Z1553,(R Z5308 u117 117),Z1553,Z1553⟩,⟨Z2323,(R (R Z5846 u63 63) u127 127),Z2323,Z2323⟩,⟨Z3357,(R Z7025 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7628 u116 116),(R u65 Z33 65)⟩,⟨Z811,Z4854,Z811,Z811⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5457 u91 91),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2612 u116 116),Z6150,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3809,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R Z4952 u91 91),Z1051,Z1051⟩,⟨Z2024,(R (R Z5576 u63 63) u127 127),Z2024,Z2024⟩,⟨Z2888,(R (R Z6526 u88 88) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z479,(R Z4239 u117 117),Z479,Z479⟩,⟨(R u121 Z1280 121),(R Z5208 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z5786,Z2230,Z2230⟩,⟨(R Z3092 u64 64),Z6886,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z620,(R (R Z4690 u63 63) u127 127),Z620,Z620⟩,⟨(R u1 Z1669 1),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2386 126),(R Z5863 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z7124 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R Z7723 u88 88),(R u65 Z68 65)⟩,⟨Z859,Z4873,Z859,Z859⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5475 u91 91),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2652,(R Z6228 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1093,Z4976,Z1093,Z1093⟩,⟨(R u100 Z2073 100),Z5722,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2939 57),Z6654,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,Z4301,Z503,Z503⟩,⟨(R u28 Z1349 28),Z5232,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,Z5808,Z2249,Z2249⟩,⟨(R u126 Z3198 126),Z6911,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z658,Z4737,Z658,Z658⟩,⟨Z1730,(R (R Z5372 u63 63) u127 127),Z1730,Z1730⟩,⟨(R (R Z2453 u79 79) u127 127),Z5958,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3470,Z7212,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3715,(R Z7821 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z903 84),Z4892,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1956,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1956,Z1956⟩,⟨(R (R Z2689 u20 20) u36 36),Z6380,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z386 u88 88),Z3911,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u7 Z1137 7),Z5026,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5747 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z6704 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z553,Z4515,Z553,Z553⟩,⟨Z1472,Z5283,Z1472,Z1472⟩,⟨(R u100 Z2279 100),Z5830,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩,⟨⟨(R Z702 u94 94),Z4781,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,Z5391,Z1755,Z1755⟩,⟨Z2501,Z6029,Z2501,Z2501⟩,⟨Z3517,Z7287,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,Z7508,(R u1 Z16 1)⟩,⟨(R Z783 u32 32),(R Z4810 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1845 100),(R Z5412 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2564,Z6083,Z2564,Z2564⟩⟩,⟨⟨Z291,Z3782,Z291,Z291⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z4937 u91 91),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u63 63),(R Z6486 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5193 u91 91),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2196,Z5774,Z2196,Z2196⟩,⟨(R u57 Z3021 57),(R Z6834 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z590,Z4639,Z590,Z590⟩,⟨(R Z1579 u63 63),(R (R Z5312 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,Z5850,Z2334,Z2334⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R (R Z7641 u88 88) u116 116),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R Z4858 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5461 u91 91),Z1871,Z1871⟩,⟨Z2619,(R Z6164 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z4959 u91 91),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2053 u36 36),(R (R Z5580 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6616,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4250 u63 63) u127 127),Z483,Z483⟩,⟨(R u28 Z1300 28),(R Z5214 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2235,Z5793,Z2235,Z2235⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6890 u88 88),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z631,(R Z4709 u117 117),Z631,Z631⟩,⟨(R u65 Z1694 65),Z5334,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),(R (R Z5867 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,Z7175,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7729 u88 88),Z88⟩,⟨Z882,Z4880,Z882,Z882⟩,⟨Z1925,(R Z5479 u91 91),Z1925,Z1925⟩,⟨Z2658,(R Z6252 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z5009,Z1108,Z1108⟩,⟨Z2083,(R (R Z5731 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2944 57),(R Z6668 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z518,Z4307,Z518,Z518⟩,⟨(R u28 Z1404 28),Z5266,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2258,(R Z5812 u117 117),Z2258,Z2258⟩,⟨(R u126 Z3204 126),Z6919,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4747 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1739 100),Z5377,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2463,Z5978,Z2463,Z2463⟩,⟨Z3475,Z7233,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3722,(R Z7832 u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨Z907,(R Z4898 u117 117),Z907,Z907⟩,⟨Z1968,(R Z5497 u91 91),Z1968,Z1968⟩,⟨(R Z2740 u54 54),Z6400,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3959 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R Z5035 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R (R Z5752 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u121 Z2960 121),Z6713,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z557,Z4543,Z557,Z557⟩,⟨Z1490,(R (R Z5291 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2284,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2284,Z2284⟩,⟨Z3323,Z6978,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),Z4790,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R (R Z5396 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2506,Z6034,Z2506,Z2506⟩,⟨Z3527,(R Z7292 u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7562 u116 116),(R u65 Z21 65)⟩,⟨(R u96 Z798 96),Z4818,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1851 100),(R (R Z5416 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2582 u54 54),(R Z6094 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R Z295 u69 69),Z3795,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1023,Z4943,Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R (R Z5565 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6506 u88 88),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z467,Z4211,Z467,Z467⟩,⟨(R u57 Z1242 57),Z5199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R (R Z5778 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z6869,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4658 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R Z5318 u91 91),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3382,(R Z7036 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R Z7676 u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4863,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z5466 u91 91),Z1895,Z1895⟩,⟨Z2626,Z6184,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z3829,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z4963 u91 91),Z1076,Z1076⟩,⟨Z2059,(R (R Z5585 u63 63) u127 127),Z2059,Z2059⟩,⟨(R (R Z2927 u88 88) u116 116),Z6628,(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨Z487,Z4275,Z487,Z487⟩,⟨Z1322,(R Z5219 u91 91),Z1322,Z1322⟩,⟨Z2239,(R Z5798 u117 117),Z2239,Z2239⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6895,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z5338,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2405,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2405,Z2405⟩,⟨Z3446,Z7182,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,Z7791,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),Z4884,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5485 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),Z6284,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3874,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5014,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2093 57),Z5738,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),(R Z6682 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4329 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5271,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2271,(R (R Z5816 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u126 Z3301 126),Z6931,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z680,Z4768,Z680,Z680⟩,⟨Z1744,(R (R Z5381 u63 63) u127 127),Z1744,Z1744⟩,⟨(R (R Z2478 u46 46) u64 64),Z5994,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,(R Z7244 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3738,(R Z7838 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R (R Z4903 u63 63) u127 127),Z917,Z917⟩,⟨Z1974,(R Z5501 u91 91),Z1974,Z1974⟩,⟨(R u126 Z2809 126),Z6428,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4035 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5043 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z5758,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2964 121),Z6726,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4566,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1498 u94 94),(R Z5299 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2291,Z5838,Z2291,Z2291⟩,⟨Z3327,(R Z6987 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z4794,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1789 u36 36),Z5400,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7336,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7396,(R u1 Z7 1)⟩,⟨Z758,(R Z4802 u91 91),Z758,Z758⟩,⟨(R u100 Z1794 100),Z5405,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2541 121),(R Z6060 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3760,(R Z7848 u116 116),Z268⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z5506 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6448,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4062 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,(R (R Z5767 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6749,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z573,(R (R Z4586 u63 63) u127 127),Z573,Z573⟩,⟨(R u62 Z1519 62),Z5305,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2318 u46 46),(R Z5843 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,Z7622,(R u65 Z27 65)⟩,⟨(R u96 Z803 96),(R (R Z4825 u63 63) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1862 100),(R Z5428 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2608 u116 116),Z6138,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3805,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1046,Z4949,Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z5573 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z6516 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z476,Z4223,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5205,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z5783 u117 117),Z2224,Z2224⟩,⟨Z3071,(R Z6883 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z603,(R Z4679 u117 117),Z603,Z603⟩,⟨Z1659,(R (R Z5323 u91 91) u117 117),Z1659,Z1659⟩,⟨(R u126 Z2380 126),Z5860,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7065,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7686,(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4869,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,(R Z5471 u91 91),Z1908,Z1908⟩,⟨Z2633,Z6216,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z332 71),Z3840,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z4973,Z1082,Z1082⟩,⟨(R u100 Z2069 100),Z5715,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2935 57),(R Z6646 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z492,Z4294,Z492,Z492⟩,⟨(R u28 Z1344 28),Z5229,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2245,(R Z5803 u117 117),Z2245,Z2245⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6900,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z652,Z4734,Z652,Z652⟩,⟨Z1717,(R Z5369 u117 117),Z1717,Z1717⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5947 u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3456,Z7199,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7814,Z141⟩,⟨Z899,Z4889,Z899,Z899⟩,⟨Z1952,(R (R Z5490 u91 91) u117 117),Z1952,Z1952⟩,⟨Z2668,Z6328,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R (R Z5020 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5744,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),Z6692,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4399,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1464,Z5277,Z1464,Z1464⟩,⟨(R u100 Z2276 100),(R (R Z5827 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6955,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z693,Z4777,Z693,Z693⟩,⟨(R u100 Z1752 100),Z5388,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2493,Z6020,Z2493,Z2493⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R Z7484 u116 116),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R Z4807 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,Z5409,Z1805,Z1805⟩,⟨(R Z2556 u117 117),Z6079,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z288,Z3776,Z288,Z288⟩,⟨(R u84 Z999 84),Z4934,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),Z5545,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6476,Z2848,Z2848⟩⟩,⟨⟨Z450,Z4094,Z450,Z450⟩,⟨(R (R Z1204 u20 20) u32 32),Z5054,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2188,Z5771,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6767,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z581,Z4627,Z581,Z581⟩,⟨(R Z1574 u32 32),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2326,(R Z5847 u117 117),Z2326,Z2326⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R Z7632 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z4855 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5458 u91 91),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2613,Z6158,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3818,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,(R Z4955 u91 91),Z1054,Z1054⟩,⟨Z2030,(R Z5577 u117 117),Z2030,Z2030⟩,⟨Z2897,(R (R Z6528 u88 88) u116 116),Z2897,Z2897⟩⟩,⟨⟨Z480,Z4243,Z480,Z480⟩,⟨Z1288,(R Z5211 u91 91),Z1288,Z1288⟩,⟨Z2232,(R (R Z5787 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z3118 u116 116),Z6887,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z621,(R (R Z4691 u63 63) u127 127),Z621,Z621⟩,⟨(R u1 Z1672 1),Z5330,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),(R Z5864 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R (R Z7725 u88 88) u116 116),(R u65 Z69 65)⟩,⟨Z864,Z4874,Z864,Z864⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5476 u91 91),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2655,Z6232,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1100 u54 54),Z4977,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u100 Z2074 100),Z5723,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2940 57),Z6656,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z514,Z4302,Z514,Z514⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z2252,Z5809,Z2252,Z2252⟩,⟨(R u126 Z3200 126),Z6912,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z660,Z4742,Z660,Z660⟩,⟨Z1732,Z5373,Z1732,Z1732⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3471,Z7223,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3716,Z7822,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z904 84),(R (R Z4893 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,(R Z5494 u91 91),Z1957,Z1957⟩,⟨(R (R Z2691 u20 20) u36 36),Z6388,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z3935,Z387,Z387⟩,⟨(R u7 Z1139 7),Z5027,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z5748 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z6708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4519,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1484,(R (R Z5284 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2281,(R (R Z5831 u63 63) u127 127),Z2281,Z2281⟩,⟨Z3320,Z6975,Z3320,Z3320⟩⟩,⟨⟨(R Z703 u94 94),Z4782,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z5393 u117 117),Z1756,Z1756⟩,⟨Z2502,Z6030,Z2502,Z2502⟩,⟨Z3519,(R Z7288 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,(R Z7510 u116 116),(R u1 Z17 1)⟩,⟨Z795,(R Z4811 u91 91),Z795,Z795⟩,⟨(R u100 Z1846 100),(R Z5413 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2570,Z6084,Z2570,Z2570⟩⟩,⟨⟨Z292,Z3783,Z292,Z292⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4938,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z5557,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,(R Z6488 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z458,(R (R Z4118 u63 63) u127 127),Z458,Z458⟩,⟨(R (R Z1208 u20 20) u32 32),Z5194,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2198,(R Z5775 u117 117),Z2198,Z2198⟩,⟨(R u57 Z3022 57),(R (R Z6837 u88 88) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4646 u63 63) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1581 96),(R Z5313 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2336,(R (R Z5851 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3376,(R Z7032 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7656,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4859,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R Z5462 u91 91),Z1879,Z1879⟩,⟨Z2620,Z6168,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3825,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z4960 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2055 u36 36),(R Z5581 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2907,Z6620,Z2907,Z2907⟩⟩,⟨⟨Z484,(R (R Z4251 u63 63) u127 127),Z484,Z484⟩,⟨(R u28 Z1302 28),(R Z5215 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z5794,Z2236,Z2236⟩,⟨Z3124,Z6892,Z3124,Z3124⟩⟩,⟨⟨Z632,(R Z4711 u117 117),Z632,Z632⟩,⟨(R u65 Z1695 65),Z5335,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3439,Z7176,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3679,(R Z7731 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),Z4881,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1928,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1928,Z1928⟩,⟨Z2659,Z6268,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1109,Z5010,Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z5735,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,(R (R Z4309 u63 63) u127 127),Z519,Z519⟩,⟨(R u28 Z1410 28),(R (R Z5267 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2261,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2261,Z2261⟩,⟨(R u126 Z3205 126),Z6920,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4748,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1740 100),(R Z5378 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2472,Z5984,Z2472,Z2472⟩,⟨Z3481,Z7234,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3733,Z7833,(R u100 (R u84 Z187 84) 100)⟩,⟨Z909,(R (R (R Z4900 u63 63) u117 117) u127 127),Z909,Z909⟩,⟨Z1971,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1971,Z1971⟩,⟨(R Z2741 u54 54),Z6404,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u65 Z415 65),Z3983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5039,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u46 46),Z5754,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4547,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1495 u94 94),Z5296,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2285 100),Z5835,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3324,Z6979,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z713 7),Z4791,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3530,Z7294,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7565,(R u65 Z22 65)⟩,⟨Z799,Z4819,Z799,Z799⟩,⟨(R u100 Z1853 100),(R (R Z5417 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2585 u54 54),(R Z6095 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3799,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1030,Z4945,Z1030,Z1030⟩,⟨(R u71 Z2013 71),Z5566,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u117 117),(R Z6508 u88 88),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z469,Z4215,Z469,Z469⟩,⟨(R u57 Z1248 57),Z5201,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,(R Z5779 u117 117),Z2213,Z2213⟩,⟨(R u121 Z3046 121),(R Z6876 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4659 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R Z5319 u91 91),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨Z2345,(R (R Z5856 u63 63) u127 127),Z2345,Z2345⟩,⟨Z3384,Z7038,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7680 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z4864 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z5467 u91 91),Z1897,Z1897⟩,⟨Z2629,Z6188,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z4964 u91 91),Z1077,Z1077⟩,⟨(R u100 Z2061 100),(R (R Z5586 u63 63) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2928 u88 88),Z6632,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨Z488,Z4278,Z488,Z488⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5220 u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2240,Z5799,Z2240,Z2240⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6896,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5339 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,(R (R Z5872 u63 63) u127 127),Z2428,Z2428⟩,⟨Z3447,(R Z7186 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3694,Z7793,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R Z4885 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5486 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),(R Z6288 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5015,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u57 Z2095 57),Z5740,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),(R Z6684 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4330 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1447,(R Z5273 u117 117),Z1447,Z1447⟩,⟨Z2272,Z5818,Z2272,Z2272⟩,⟨(R u126 Z3302 126),Z6932,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,(R Z4769 u91 91),Z683,Z683⟩,⟨Z1746,Z5383,Z1746,Z1746⟩,⟨(R (R Z2480 u46 46) u64 64),Z6008,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3493,(R Z7247 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3739,Z7839,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),Z4921,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1975,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1975,Z1975⟩,⟨(R u126 Z2812 126),Z6432,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4039,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5044,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u46 46),Z5759,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2965,Z6731,Z2965,Z2965⟩⟩,⟨⟨Z564,(R Z4574 u117 117),Z564,Z564⟩,⟨(R u62 Z1507 62),Z5300,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2295,(R Z5839 u117 117),Z2295,Z2295⟩,⟨Z3328,(R Z6988 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R Z4795 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),Z5401,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2522 57),Z6050,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3545,Z7337,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35670 ok35670)
