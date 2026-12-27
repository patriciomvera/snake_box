import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s34822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260783) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 918820090991247388) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 14227783764) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 8560036929110215540756) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6346382602072256233604) (lf 105562176487464) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 426024) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449987498068) (lf 9150612004428334268512) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9445854497302812360920) (lf 8560262110191096102934) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 1117009265149542484) (lf 85771907383428) (lf 85771907383428)) (node (lf 1432179870104141854) (lf 1116987273641639980) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 12986944728738600517664) (lf 1103486373316771876) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244303) (lf 1044936279626416164) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732825) (lf 1144008871808172056) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276964814980) (lf 1144039658134208564) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 9076870068535266394310) (lf 8191020978444014092300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506497) (lf 8191327260602071187536) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 8412634117704157593628) (lf 15772000427) (lf 15772000427)) (node (lf 14027448525) (lf 8634112170965712289876) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 8191246162823429537812) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 139646432772107) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 123151745466408) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060489244874) (lf 128658296356966) (lf 122060489244874) (lf 122060489244874)) (node (lf 2007229) (lf 127555697704986) (lf 2007229) (lf 2007229))) (node (node (lf 48929945346069) (lf 1026940568519524363) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325151) (lf 126455380754476) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 1103509463195516966) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 936849888703545382) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454621) (lf 1144026463994478616) (lf 123708011454621) (lf 123708011454621)) (node (lf 1777873) (lf 8412724209487914467392) (lf 1777873) (lf 1777873)) (node (lf 16712016101) (lf 7969714092754625363980) (lf 16712016101) (lf 16712016101)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 139647037456395) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1008892084881113116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 1035951066443415638) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 6493974572352735019030) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 5771788299) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 918828887084269612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 1103492968776024076) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153061708850118846) (lf 891813892027105312) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15944730714125) (lf 15704342539) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557105825) (lf 1053954470104891444) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134604257418583777378) (lf 118759604838488) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1053962166686400536) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 981896874993303628) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 8560181039900245147660) (lf 129207851638955) (lf 129207851638955)) (lf 3440987))) (node (node (node (lf 221195) (lf 139646432641035) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 8634112140179386712092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 47834326425623) (lf 8486511200076538052698) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040055) (lf 8191102048734865047574) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 112159514869836) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 8265060173910305767468) (lf 16644571321) (lf 16644571321)) (node (lf 140202699612319) (lf 134702523662358) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 6494019616045590200356) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 10469212184) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 126450683002932) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1103509466550960216) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211569) (lf 972888582535184458) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284114751620) (lf 918820090991149084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906513101) (lf 9150593979034708475980) (lf 15906513101) (lf 15906513101)) (node (lf 15906676941) (lf 6051252713483388846100) (lf 15906676941) (lf 15906676941)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 1008892084880834588) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893198023) (lf 8486484175180238897236) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 7969786154746709934100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253969) (lf 9060401192) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 12885426216) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 128657893703776) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445854496202495295672) (lf 101165807435802) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 954848892909928580) (lf 123154362794070) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575599) (lf 8634058105779951190060) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179297) (lf 1103500666968145956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 8560262117887677497380) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 125351036878872) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468229558850871362) (lf 1144042956669141044) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9076870068535266164902) (lf 6124994649384040972300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 9150503880653881835548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432081) (lf 9371999948313946046548) (lf 14027432081) (lf 14027432081)) (node (lf 1007667) (lf 7969930269934786052116) (lf 1007667) (lf 1007667))) (node (node (lf 1695883) (lf 94563771711499) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 14630469672) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 136355146301546) (lf 6510321755) (lf 6510321755)) (node (lf 69826438225983) (lf 828752502127362080) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214797333) (lf 14630871130) (lf 2214797333) (lf 2214797333)) (node (lf 175926223028256) (lf 136350985551916) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 134702523875376) (lf 15504023779) (lf 15504023779)) (node (lf 3440925) (lf 1071957877524906022) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079196) (lf 14227767320) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127557846040774) (lf 128655746220096) (lf 127557846040774) (lf 127557846040774)) (node (lf 109412288176133265261609034) (lf 8560027917512914272268) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375445))) (node (node (node (lf 1220741) (lf 9060122648) (lf 1220741) (lf 1220741)) (node (lf 130304007577771) (lf 10469687324) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308438262711230546) (lf 1053967664244621398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2040053) (lf 7969714098252183502870) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 1138740) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1008900880973856812) (lf 16577454265) (lf 16577454265)) (node (lf 69825364451415) (lf 1103469879568367636) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067233) (lf 999900283084193824) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164980977407000588) (lf 16644137080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933595545776) (lf 116554004594740) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604257418583777316) (lf 1103509464806129726) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3162411) (lf 1071957878195994672) (lf 3162411) (lf 3162411))) (node (node (lf 1017906985415508131) (lf 15033171992) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8634058123378647646346) (lf 13690912844) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1062978719843958954) (lf 5903633724897170210836) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3211615))) (node (node (node (lf 1400971) (lf 918820090991050763) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 8634103167064992415834) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 7969786155846221561878) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 12752224426) (lf 9150503889449974857772) (lf 12752224426) (lf 12752224426)) (node (lf 9371954918371161129118) (lf 1103472079396962336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211529) (lf 7010555471708161441828) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 3489988632) (lf 4228112411) (lf 4228112411)) (node (lf 1745091) (lf 1026940568519524404) (lf 1745091) (lf 1745091)) (node (lf 131407277777095) (lf 666609712409772044) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 972891881070067792) (lf 3391797) (lf 3391797))) (node (node (lf 56628003282983) (lf 10469310492) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062963875027697804) (lf 9150611993433217990732) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 1116978477548339228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 9371927890719907987540) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 891813891221798932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385035) (lf 126452897726504) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1117004865827602472) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 139653010145376) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 101166210138138) (lf 1007725) (lf 1007725))) (node (node (lf 47830836387863) (lf 128649974693899) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117039) (lf 8634085127377715462188) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709622460577) (lf 1103478676869480486) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919820304) (lf 1026926274868150296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843527) (lf 112163071557696) (lf 15503843527) (lf 15503843527)) (node (lf 57731273498665) (lf 747674506507796492) (lf 57731273498665) (lf 57731273498665)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8265096193911231774748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1008926169741606998) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 747680004065935382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433759) (lf 1026915279751708683) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 1117015860944044072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 666609718516678668) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 828753601639006240) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330573015638421454868) (lf 15033491552) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389105) (lf 981890277923356724) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 1103496269726875696) (lf 15772475619) (lf 15772475619)) (node (lf 3178785) (lf 7969786166841337839658) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 125351037157400) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 954875276960628812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176132714901618730) (lf 8560054939110678544396) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3490133))) (node (node (node (lf 1630343) (lf 119855827861528) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 8634058096983858167836) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262711230484) (lf 15435874390) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523817079) (lf 6125057705276382412822) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 105562176667712) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 1144008871808237612) (lf 12819161239) (lf 12819161239)) (node (lf 105785658228184424664121374) (lf 1103478675661520916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17248821441) (lf 8560262115688654241824) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 1144050653854679160) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1035944469373550644) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1103509465343000646) (lf 15638241445) (lf 15638241445)) (node (lf 3309867) (lf 936853188446388286) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 1144039658134208536) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140365) (lf 8486484170782192386124) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742797) (lf 828744804740546580) (lf 7315742797) (lf 7315742797)) (lf 3342687))) (node (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 981879282806915112) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 128657491050586) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988130267224) (lf 999900282413105174) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46731190542357) (lf 116557292945492) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548461) (lf 8412670155297269645356) (lf 1548461) (lf 1548461)) (node (lf 53332690051161) (lf 1103490771094913056) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 327704) (lf 6375858207) (lf 6375858207)) (node (lf 1876173) (lf 1144034160575987764) (lf 1876173) (lf 1876173)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 1044953873154637912) (lf 3522869) (lf 3522869))) (node (node (lf 1324114368627277863) (lf 7822194192156302082076) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 6376005711) (lf 136353133035596) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 6125057704176870785044) (lf 69826438291503) (lf 69826438291503)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 7822338307344378200092) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502292496) (lf 9150593983432754987092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974965) (lf 999900282278887444) (lf 974965) (lf 974965))) (node (node (lf 9961593105864873607178) (lf 327691) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 35737416622121) (lf 1053958868151468072) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357895706) (lf 9150639028225121796196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105589) (lf 104465953177626) (lf 2105589) (lf 2105589))) (node (node (lf 1252047977422446610) (lf 136348770959446) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 2089151) (lf 125355869110316) (lf 2089151) (lf 2089151)) (node (lf 1013431976446263456) (lf 1103490771497566246) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162395) (lf 8781442903887011250214) (lf 3162395) (lf 3162395))) (node (node (lf 123705863954589) (lf 112155958018072) (lf 123705863954589) (lf 123705863954589)) (node (lf 1908935) (lf 116561118134336) (lf 1908935) (lf 1908935)) (node (lf 1621361843598311464) (lf 909804095509053452) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3342667))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 14630469718) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 972859988789903382) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 105562176487476) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 15435874344) (lf 3557187603) (lf 3557187603)) (node (lf 6241820701) (lf 1103478675124649996) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388927) (lf 8560036935707285307424) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033136959498) (lf 15301927012) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744817) (lf 112155958018100) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442787) (lf 1103512762401538096) (lf 15772442787) (lf 15772442787)) (node (lf 3326241) (lf 1044936280029069354) (lf 3326241) (lf 3326241))) (node (node (lf 3422871587) (lf 136347495612440) (lf 3422871587) (lf 3422871587)) (node (lf 129206509478091) (lf 8634031101774372962380) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307900137643) (lf 891813890684928012) (lf 130307900137643) (lf 130307900137643)) (lf 3178841))) (node (node (node (lf 145138219417604) (lf 196619) (lf 145138219417604) (lf 145138219417604)) (node (lf 103915460010125) (lf 9150593952646429409308) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070630109332) (lf 1144042956669141078) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800663) (lf 7969732112650693017622) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 1144019867529101376) (lf 14027202705) (lf 14027202705)) (node (lf 135252682408086) (lf 105564659515436) (lf 135252682408086) (lf 135252682408086)) (node (lf 123710025195679) (lf 1103509461987557396) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 103364630315148) (lf 85767678558232) (lf 103364630315148) (lf 103364630315148)) (node (lf 1728707) (lf 1144030862041055284) (lf 1728707) (lf 1728707)) (node (lf 61029942616103) (lf 1103509465611436106) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457325) (lf 972886383511928902) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 16643981336) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 9371927886321861476428) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 8191029990041315360788) (lf 7315497005) (lf 7315497005)) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 94560953106443) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1144008871808172072) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 139652607492186) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 7969903249436533407766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83417800140907063963435012) (lf 1053958868151468043) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992669) (lf 981879282807259180) (lf 12684992669) (lf 12684992669)) (node (lf 53332555800657) (lf 1103473179177041956) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260685) (lf 891813892295540772) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 954857684640038936) (lf 12819095703) (lf 12819095703)) (node (lf 1876101) (lf 1117015860944044084) (lf 1876101) (lf 1876101)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 1071984267011932264) (lf 3350935) (lf 3350935))) (node (node (lf 15503581351) (lf 8486276978811053899804) (lf 15503581351) (lf 15503581351)) (node (lf 7449731147) (lf 1008922871206690900) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538449985582) (lf 7969732111551181389844) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3506539))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 954848888547082268) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448519) (lf 1117009263874195540) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 6494019607249497178132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7526974222789667537028) (lf 112155286634507) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 136347495333928) (lf 12819243183) (lf 12819243183)) (node (lf 12691792317210438565912) (lf 9371972933313251541088) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445854497302812360888) (lf 8781623039076013375510) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 1144030862645379156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719620923834398) (lf 1144008871808516140) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12986944728738332016672) (lf 1103490771363348516) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260687) (lf 1071957877390688292) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 112155286732824) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 15435874356) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 8560262142076933308496) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 8486421093999130017820) (lf 11745452195) (lf 11745452195)) (node (lf 123709085573325) (lf 126458065109076) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 8560181044298291658772) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 94561490010123) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 128649974693928) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14899962066) (lf 136354877866086) (lf 14899962066) (lf 14899962066)) (node (lf 1941693) (lf 999917870841004058) (lf 1941693) (lf 1941693))) (node (node (lf 2214797335) (lf 1053962166686400523) (lf 2214797335) (lf 2214797335)) (node (lf 1581121) (lf 128654404042796) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1103512761730449446) (lf 6913040483) (lf 6913040483)) (node (lf 3326235) (lf 972878685722574886) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454609) (lf 981901273039798296) (lf 123708011454609) (lf 123708011454609)) (node (lf 1908945) (lf 123158187999296) (lf 1908945) (lf 1908945)) (node (lf 136355080093924) (lf 6125057699778824273932) (lf 136355080093924) (lf 136355080093924)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 85770966892568) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 1026906483659030556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981901281160872082) (lf 1053965465221333078) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958565) (lf 828750302432985110) (lf 958565) (lf 958565))) (node (node (lf 270353) (lf 123154362794036) (lf 270353) (lf 270353)) (node (lf 1387172460461588500) (lf 954857684640104492) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701911) (lf 1103500665357533196) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708849987774) (lf 909828290536620064) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 18143888187405) (lf 1117021359777448042) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 13690830900) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 134705745166440) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 972878686393663536) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 14630469656) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 1008918473160179788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458690250) (lf 8191327223218675843084) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473755))) (node (node (node (lf 352267) (lf 774704906874748956) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 126454307012636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 8634085152666482901082) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 6494019608349008805910) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 12819341483) (lf 8412634126500250615852) (lf 12819341483) (lf 12819341483)) (node (lf 1144037465621479630) (lf 1103490770423824406) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3514795) (lf 7969759141945038684196) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 1116978477548142616) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 704564) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1103509466953613406) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244337) (lf 999910180299456586) (lf 3244337) (lf 3244337))) (node (node (lf 125355399856260) (lf 954848888546983964) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027432077) (lf 9371954907919625748556) (lf 14027432077) (lf 14027432077)) (node (lf 15906676909) (lf 6125039689778361270292) (lf 15906676909) (lf 15906676909)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 1026906483658752028) (lf 7046766629) (lf 7046766629)) (node (lf 14966972619) (lf 8634058127770183745620) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 8191147083631627206676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385041) (lf 123154362794024) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 954875276826345512) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 9150639026026098540640) (lf 16711885013) (lf 16711885013)) (node (lf 1040507) (lf 972865486348091418) (lf 1040507) (lf 1040507))) (node (node (lf 116558702747780) (lf 125353386082390) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114341567) (lf 119858310889516) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 1103503965503078436) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 8781623046772594769956) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 426008) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468229559387799623) (lf 16643981364) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9076870067985174806694) (lf 6272568601973985820684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 9371864809538799108124) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 136353669906516) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 8560226080294565445652) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 94567328825388) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1026943867054456872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869909) (lf 139653681234026) (lf 6241869909) (lf 6241869909)) (node (lf 14093884496544902529118) (lf 7969732118148251156512) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233365) (lf 1144034161180262490) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187619047604256) (lf 139649520484396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 1103486374122078256) (lf 15772459235) (lf 15772459235)) (node (lf 3473693) (lf 8191246172719034187814) (lf 3473693) (lf 3473693))) (node (node (lf 8265006124671624773776) (lf 1117009263874179096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 828753600296828940) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391829))) (node (node (node (lf 1351813) (lf 116557292929048) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 1116978477548617756) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 15301640278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007269) (lf 8191075027137100775446) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 136348502523956) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 1053936877918650412) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 720657312494387220) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067201) (lf 8191246169420499304480) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164982626875768844) (lf 17046757502) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602264933595545760) (lf 981901273039798324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241507) (lf 1103492972668338246) (lf 15638241507) (lf 15638241507)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 1117015860944044056) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1117004865827684428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 6051207677487115059220) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3244383))) (node (node (node (lf 1663115) (lf 954848891969896476) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 139648446742556) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 125358956118106) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 8191147084731138834454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 115458788458643) (lf 13690830859) (lf 115458788458643) (lf 115458788458643)) (node (lf 1540266) (lf 9371864818334892130348) (lf 1540266) (lf 1540266)) (node (lf 1144037465621381278) (lf 738678308073668640) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227913) (lf 7305703376888051138596) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 112155286634520) (lf 6375596059) (lf 6375596059)) (node (lf 1876163) (lf 1053962166686400564) (lf 1876163) (lf 1876163)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 999913478834339920) (lf 3424565) (lf 3424565))) (node (node (lf 1324083581899038754) (lf 1116978477548240924) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1695823) (lf 126457528238156) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 7969714097152671875092) (lf 69826438324327) (lf 69826438324327)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1144000075715215388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 909828289731313684) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 385055) (lf 126453166161960) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 116554004594728) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 9372063005305799114848) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007709) (lf 909818389160312858) (lf 1007709) (lf 1007709))) (node (node (lf 1252017190694215698) (lf 1106006) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 140200686117023) (lf 123156845821996) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345441441) (lf 101166210785318) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293463) (lf 7453277330577507614758) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919787536) (lf 12885426200) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177349128326) (lf 9371864829330008408128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 765688905285713932) (lf 66527500754985) (lf 66527500754985)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1026940568519524438) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 792716001010728982) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 11543830572) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 15301640232) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321741) (lf 1103463281961631756) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887647) (lf 7674593220167616217120) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10404098780955983101962) (lf 15033171979) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 12885426228) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1103500667773452336) (lf 15504007363) (lf 15504007363)) (node (lf 3211553) (lf 8560081977201117233194) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 126450683002904) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 8043735291414593568844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245323) (lf 7969786150348663422988) (lf 131407546245323) (lf 131407546245323)) (lf 3539285))) (node (node (node (lf 1188972293469110276) (lf 123154362794008) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 97318390243469) (lf 119857237147676) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 1144040757645852758) (lf 14564368595) (lf 14564368595)) (node (lf 8121147495) (lf 6272631657866327261206) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (node (lf 16577257623) (lf 7527136367765052981292) (lf 16577257623) (lf 16577257623)) (node (lf 105785658228184424395685918) (lf 792714906532446228) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1157564758855778496) (lf 8781623044573571514400) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 87971467526284) (lf 85764591550488) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 1053958868151468084) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 1103512763877933126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 972881985465417790) (lf 3375405) (lf 3375405))) (node (node (lf 55528894308389) (lf 15435874328) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162573) (lf 8634058123372137234508) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 7453160227091591118868) (lf 7315742765) (lf 7315742765)) (lf 3375457))) (node (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 9150639022727563657306) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956300009) (lf 1044936278686892054) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46732801155093) (lf 981901273039798283) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548445) (lf 8634031084182186917932) (lf 1548445) (lf 1548445)) (node (lf 53332690018385) (lf 1103492970118201376) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 8191147092427720228900) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 139646432772120) (lf 10805829783) (lf 10805829783)) (node (lf 1679493) (lf 1026943867054456884) (lf 1679493) (lf 1679493)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244351) (lf 1071975470918910040) (lf 3244351) (lf 3244351))) (node (node (lf 1324114368627269666) (lf 8043555121041219354652) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449747535) (lf 139651667968076) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 6272631656766815633428) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 918820091662532636) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513254010252525584) (lf 125358553464916) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 958563) (lf 1044936278552674324) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 1138728) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 14227767336) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 9371999957110039068772) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105581) (lf 111063023042586) (lf 2105581) (lf 2105581))) (node (node (lf 86871553228934) (lf 139647037456470) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325167) (lf 9150611975841031946284) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564909216) (lf 1103492970520854566) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195163) (lf 855785095410728998) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454623) (lf 1008918473160097816) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564335815) (lf 9371900858127027437632) (lf 14564335815) (lf 14564335815)) (node (lf 136904835916005) (lf 972854491231764492) (lf 136904835916005) (lf 136904835916005)) (lf 3391821))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 11068262641749675245580) (lf 9150539909450900865052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 1117012562409111638) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1044917583901573142) (lf 2023635) (lf 2023635))) (node (node (lf 139277) (lf 116557292929076) (lf 139277) (lf 139277)) (node (lf 29140480991253) (lf 15704342568) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241755165) (lf 792710508485935116) (lf 6241755165) (lf 6241755165)) (node (lf 140204310257855) (lf 828759099197227040) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 15301640203) (lf 1286173) (lf 1286173)) (node (lf 141300197744801) (lf 981896874993221684) (lf 141300197744801) (lf 141300197744801)) (node (lf 8634112179769926238370) (lf 134703463465030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309861) (lf 855785096081817648) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 139646433148952) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 116561923440716) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 936849886958714892) (lf 131407411962059) (lf 131407411962059)) (lf 3277145))) (node (node (node (lf 145138219417616) (lf 1138712) (lf 145138219417616) (lf 145138219417616)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 16643981398) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 6494001593950499291158) (lf 7986798679) (lf 7986798679))) (node (node (lf 936845490254913676) (lf 1144019866924613643) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135252279607446) (lf 7822338316140471222316) (lf 135252279607446) (lf 135252279607446)) (node (lf 140202833862863) (lf 1103472078725873686) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413179532) (lf 1008892084880637976) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1859779) (lf 119852807929908) (lf 1859779) (lf 1859779)) (node (lf 57731273252903) (lf 1071967769841221706) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 999907981276201030) (lf 3506477) (lf 3506477))) (node (node (lf 125905692565637) (lf 17046683672) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480331) (lf 8412724216084984234060) (lf 15906480331) (lf 15906480331)) (node (lf 15906726117) (lf 8559964871516177481748) (lf 15906726117) (lf 15906726117)) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 94567328481320) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 112155286732840) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 9372063002007264231514) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185273) (lf 7969930271034297679894) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980732527781374738436) (lf 14227767307) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 1026915279752052780) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1103478676735262756) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326221) (lf 936849888569327652) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 94563771711512) (lf 14966579351) (lf 14966579351)) (node (lf 15369674957) (lf 1144037459110920244) (lf 15369674957) (lf 15369674957)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375425) (lf 8191291226307494019142) (lf 3375425) (lf 3375425))) (node (node (lf 1035923583015338118) (lf 8633850931400998748188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1026937269984608340) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 6494001592850987663380) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539307))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 7046766631) (lf 85767678754844) (lf 7046766631) (lf 7046766631)) (node (lf 14966989007) (lf 1144030862041071700) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485263) (lf 828755799856988180) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046280383705464964) (lf 116557292929064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 139646432870440) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498008) (lf 8634112177562782056544) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9445854497302812229816) (lf 8781650060673777647638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558702747794) (lf 1144030862041055243) (lf 116558702747794) (lf 116558702747794)) (node (lf 1432213954964602910) (lf 8265123224305089069100) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025179345) (lf 1103492970386636836) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 7969849213937586257956) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732817) (lf 5771788312) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687883331) (lf 15704342580) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 8781316788803793485836) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 8781650092559614853200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 8633995046589074866204) (lf 15772016811) (lf 15772016811)) (node (lf 15101206735) (lf 128657088397396) (lf 15101206735) (lf 15101206735)) (node (lf 1007715) (lf 7969903248337021779988) (lf 1007715) (lf 1007715))) (node (node (lf 1302667) (lf 918828887084204043) (lf 1302667) (lf 1302667)) (node (lf 11215908654132547092496) (lf 704552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14899962058) (lf 139653412798566) (lf 14899962058) (lf 14899962058)) (node (lf 140753864851644) (lf 6125057710773940551712) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 48930482233367) (lf 14630838362) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356162593) (lf 9150638997438796218412) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1103490771766001706) (lf 7181475939) (lf 7181475939)) (node (lf 3375389) (lf 999900283486847014) (lf 3375389) (lf 3375389))) (node (node (lf 864779649745649808) (lf 1026937269984591896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1908953) (lf 125357211287616) (lf 1908953) (lf 1908953)) (node (lf 1925227) (lf 6493992581253686394892) (lf 1925227) (lf 1925227)) (lf 3293521))) (node (node (node (lf 1155205) (lf 9060024344) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 1035913683047989276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 15033172054) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 7010483406417541988374) (lf 958549) (lf 958549))) (node (node (lf 401425) (lf 1105972) (lf 401425) (lf 401425)) (node (lf 12819308711) (lf 94563771777068) (lf 12819308711) (lf 12819308711)) (node (lf 53332690001951) (lf 1103509461450686476) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148553160883421374) (lf 936849888300892192) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 51129505521677) (lf 16644104312) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695665) (lf 1117004865827602484) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604255219359170596) (lf 134706147819630) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309863) (lf 999900284157935664) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 1144034160575987736) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 1035940071327055948) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458690218) (lf 8781650055176219508748) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3490139))) (node (node (node (lf 614411) (lf 774704900767711243) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 128653330300956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 123159932829786) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 828759098526138390) (lf 2089207) (lf 2089207))) (node (node (lf 10134659219) (lf 981896878281670732) (lf 10134659219) (lf 10134659219)) (node (lf 12752224426) (lf 8633995055385167888428) (lf 12752224426) (lf 12752224426)) (node (lf 1008928926708908190) (lf 1103509462121775126) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3383707) (lf 8560054952304818077732) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1144000075715018776) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 136347495612468) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1103512766159634536) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309873) (lf 1044946176573243466) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 85767678656540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 8634103159368411021388) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 6493974571253223391252) (lf 15906480301) (lf 15906480301)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1035913683047710748) (lf 7046832169) (lf 7046832169)) (node (lf 16040714443) (lf 119860995244116) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712696983758) (lf 8560081965106489327636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647185) (lf 123151745089547) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1008918473160097832) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 9371999954911015813216) (lf 16711950553) (lf 16711950553)) (node (lf 1007723) (lf 792723697592205338) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 125351037157387) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 9150566939844758159404) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 1103509463061299236) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543))) (node (node (lf 87045020344130017658339344) (lf 136347495333912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736550504854511682) (lf 17046683700) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 6493929530858903093260) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 954848888681562140) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 139652204838996) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 8191327227616722354196) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 981879282806915083) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 1035951066443415592) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869901) (lf 9372063010803357253738) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544902529086) (lf 8560027928508030550048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 1144034160575987723) (lf 5972893717) (lf 5972893717)) (node (lf 175926222913568) (lf 9372062976718496792620) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 1103490772168654896) (lf 15369789635) (lf 15369789635)) (node (lf 3490077) (lf 8191327237512327004198) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453079184) (lf 119852807929880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979623499) (lf 139650862661696) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 8560036924712169029644) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424597))) (node (node (node (lf 1237127) (lf 9060401176) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 1144000075715493916) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308436063486623764) (lf 1117018059967332438) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007253) (lf 8560009908611962896406) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 139647037456436) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 11543150636) (lf 16577405095) (lf 16577405095)) (node (lf 69825364418591) (lf 1103472078591655956) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249018081) (lf 8560226086891635212320) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 17046683659) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595480224) (lf 1008922871206674484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676963) (lf 1103500669249847366) (lf 15906676963) (lf 15906676963)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331))) (node (node (lf 29139809902627) (lf 1144037459110920216) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 1144026463994560588) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6124994653782087483412) (lf 1941613) (lf 1941613)) (lf 3277151))) (node (node (node (lf 1155085) (lf 954848888546885643) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 9371972930014716657754) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583272) (lf 936849887629803542) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 13691347020) (lf 1220629) (lf 1220629)) (node (lf 1556650) (lf 954857684774584364) (lf 1556650) (lf 1556650)) (node (lf 1144036915530023070) (lf 1103478676466827296) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260681) (lf 7453277329477995986980) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 116553870016536) (lf 4228112407) (lf 4228112407)) (node (lf 15369674947) (lf 14630469684) (lf 15369674947) (lf 15369674947)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 1044949475108126800) (lf 3473717) (lf 3473717))) (node (node (lf 10847144907794660253730) (lf 774704901304713244) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5436465227) (lf 128656551526476) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 8191075026037589147668) (lf 69826438324303) (lf 69826438324303)) (lf 3309929)))) (node (node (node (node (lf 9518817198302440800260) (lf 3424633) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 10994736874783114616842) (lf 8412580074508629049372) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092566125297862) (lf 8486511196778003169364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712428351662) (lf 936849887495585812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 647199) (lf 128652189450280) (lf 647199) (lf 647199)) (node (lf 26941189365801) (lf 981901273039798312) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961290) (lf 126459138850916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 893021) (lf 909820588183601178) (lf 893021) (lf 893021))) (node (node (lf 10256777031044749778962) (lf 1138774) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1564847) (lf 9371954890327439704108) (lf 1564847) (lf 1564847)) (node (lf 141302345375905) (lf 134702523793446) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326231) (lf 7969786164642314584102) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972785569808) (lf 1144019866924613656) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1712327) (lf 954868679890862144) (lf 1712327) (lf 1712327)) (node (lf 66527500738601) (lf 101164465209356) (lf 66527500738601) (lf 66527500738601)) (lf 3195211))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 8486457122796149047324) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107603027) (lf 1035947767908483158) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 101165136298006) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 1117018059967332392) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321693) (lf 666609718919331852) (lf 6510321693) (lf 6510321693)) (node (lf 141304358756543) (lf 7969741125347505913888) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85232590831888008332066826) (lf 15033524320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 1144019866924613684) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 1103503966308384816) (lf 15504007331) (lf 15504007331)) (node (lf 3244321) (lf 972878685991010346) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 128649974693912) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 8265096220299510841420) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407546245291) (lf 8191147079233580695564) (lf 131407546245291) (lf 131407546245291)) (lf 3359063))) (node (node (node (lf 145137145610244) (lf 125353386082328) (lf 145137145610244) (lf 145137145610244)) (node (lf 130304007577765) (lf 8412724189696705167388) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916693) (lf 15704342614) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 6493992586751244533782) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 12885426187) (lf 11879587985) (lf 11879587985)) (node (lf 104465954029718) (lf 8412580083304722071596) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025195727) (lf 134702523645972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162371) (lf 6494001601647080685604) (lf 3162371) (lf 3162371))) (node (node (lf 103364831715476) (lf 774704900767711256) (lf 103364831715476) (lf 103364831715476)) (node (lf 1630403) (lf 14227767348) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1103496271471706186) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 999903583229689918) (lf 3391789) (lf 3391789))) (node (node (lf 55528894341157) (lf 15704342552) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285601153036) (lf 119860458373196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315693645) (lf 7674521155976508391444) (lf 7315693645) (lf 7315693645)) (lf 3408225))) (node (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 11543085096) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 9371999951612480929882) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956299961) (lf 1071957876451164182) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 29139004465157) (lf 1008922873824018516) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559213) (lf 116559775957036) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 972865488697360416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 8560081973902582349860) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 94561490010136) (lf 12819112095) (lf 12819112095)) (node (lf 1876181) (lf 1053965465221333044) (lf 1876181) (lf 1876181)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277119) (lf 1044957171689521246) (lf 3277119) (lf 3277119))) (node (node (lf 11745419427) (lf 8264916049926136627228) (lf 11745419427) (lf 11745419427)) (node (lf 5302214727) (lf 9372062994310682837068) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538450182190) (lf 6493992585651732906004) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 8043699236229295472668) (lf 11611234467) (lf 11611234467)) (node (lf 1513262256791076880) (lf 9150611997831264501844) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007735) (lf 1071957876316946452) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 1117009263874179112) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825607806998102042) (lf 136354743648356) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105533) (lf 114361557975066) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 139646433148939) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325151) (lf 9371972904725949218860) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564843680) (lf 1103496269055787046) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244315) (lf 891813892429758502) (lf 3244315) (lf 3244315))) (node (node (lf 106113677893777) (lf 1053954470104891416) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638077639) (lf 12885606464) (lf 15638077639) (lf 15638077639)) (node (lf 15638257893) (lf 1071933684510310412) (lf 15638257893) (lf 15638257893)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 9371900838335818137628) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 1144034160575987798) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 6051252714582900473878) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 116553870114827) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703204) (lf 16643981352) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 134702523580428) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 7969786161343779700768) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236565) (lf 15435874315) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171377) (lf 1008918473160097844) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 134704134553680) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 891813893100847152) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 1008926169741606936) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 9150539935839179931724) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 999900281742016524) (lf 131407411962027) (lf 131407411962027)) (lf 3359067))) (node (node (node (lf 1138699) (lf 136348502523928) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9150611967044938924060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775720983) (lf 17046683734) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 828753600967917590) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 954875276826345483) (lf 1204243) (lf 1204243)) (node (lf 135252682260630) (lf 918828887755554860) (lf 135252682260630) (lf 135252682260630)) (node (lf 140202833862815) (lf 1103473178237517846) (lf 140202833862815) (lf 140202833862815)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1026906483658555416) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 123151745466420) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1103512764146368586) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522861) (lf 1044943977549987910) (lf 3522861) (lf 3522861))) (node (node (lf 94569074278532) (lf 1144050653250650136) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980237) (lf 8634085144969901506636) (lf 13758980237) (lf 13758980237)) (node (lf 15906726093) (lf 101165002080276) (lf 15906726093) (lf 15906726093)) (lf 3539297))) (node (node (node (lf 95118293049477) (lf 9060122664) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 5771788328) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 8486529217773582450784) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956054201) (lf 8191291199919214952470) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670547) (lf 14228217940) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956079) (lf 1053936877918928940) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287299617) (lf 792723702625468452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 972878685588357156) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1026915279751708696) (lf 14966841503) (lf 14966841503)) (node (lf 15369609349) (lf 15301640244) (lf 15369609349) (lf 15369609349)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 8191327255104513048646) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 94568469331996) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1035944469373567060) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 828753600833699860) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 981870486713958428) (lf 3288670245) (lf 3288670245)) (node (lf 16040730831) (lf 8265123246295321624660) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 828759098391920660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980775231620) (lf 116553870016523) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 954868679756480552) (lf 11745452199) (lf 11745452199)) (node (lf 15101272277) (lf 126458870415456) (lf 15101272277) (lf 15101272277)) (node (lf 9187586568371679461560) (lf 747685501624123418) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 116558232961156) (lf 119855827861590) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581247) (lf 8412697176895033917484) (lf 1581247) (lf 1581247)) (node (lf 141302345490649) (lf 1103496268921569316) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326223) (lf 8191327236412815376420) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777233) (lf 119852807651352) (lf 53328528777233) (lf 53328528777233)) (node (lf 1468220762757849154) (lf 1117021358502264884) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9076843046387410583718) (lf 6051207673089068548108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 8560289168072744091736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 15771984035) (lf 112160655638556) (lf 15771984035) (lf 15771984035)) (node (lf 15101206733) (lf 9150639019429028773972) (lf 15101206733) (lf 15101206733)) (node (lf 1007699) (lf 8560199058696801173524) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 954857684640038923) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 136347495612456) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698561738) (lf 9372063008604333998182) (lf 14698561738) (lf 14698561738)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 14630469643) (lf 5972893719) (lf 5972893719)) (node (lf 175926223028272) (lf 9371999926323713490988) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1103509463463952426) (lf 7181492323) (lf 7181492323)) (node (lf 3391773) (lf 1044936279760633894) (lf 3391773) (lf 3391773))) (node (node (lf 1008894837821505680) (lf 1053958868151468056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638143185) (lf 126456722931776) (lf 15638143185) (lf 15638143185)) (node (lf 61030076604459) (lf 7969732107153134878732) (lf 61030076604459) (lf 61030076604459)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 2684551179) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1053928081825906716) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076821) (lf 1117015860944044118) (lf 51133264076821) (lf 51133264076821)) (node (lf 958517) (lf 7305631311597431685142) (lf 958517) (lf 958517))) (node (node (lf 663569) (lf 425995) (lf 663569) (lf 663569)) (node (lf 12819308695) (lf 981879282806980652) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701855) (lf 1103464382010146836) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067257) (lf 972878685319921696) (lf 17249067257) (lf 17249067257))) (node (node (lf 10478164982626875817996) (lf 16643981323) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197630113) (lf 1144026463994478644) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134604257418382426148) (lf 1103490773108179006) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326247) (lf 1044936280431722544) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 1026943867054456856) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 1053954470104973388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458493610) (lf 675621309711040532) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3162463))) (node (node (node (lf 1155211) (lf 85770967089180) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 9371999917527620468764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 9150593986731289870426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023655) (lf 7305703369191469744150) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 14161191059) (lf 14161191059)) (node (lf 1556668) (lf 112161729380396) (lf 1556668) (lf 1556668)) (node (lf 1144037465621479582) (lf 134705744511002) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 94560953106456) (lf 2080595991) (lf 2080595991)) (node (lf 1679555) (lf 139646433148980) (lf 1679555) (lf 1679555)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326257) (lf 1071967774337515594) (lf 3326257) (lf 3326257))) (node (node (lf 125355869642884) (lf 1008892084880736284) (lf 125355869642884) (lf 125355869642884)) (node (lf 15906480269) (lf 125358016593996) (lf 15906480269) (lf 15906480269)) (node (lf 1067481769849749676) (lf 828750302298767380) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 10469408796) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 9150566961834990714964) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983726) (lf 855785094202769428) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253963) (lf 125351036780555) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 13690830888) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 136354475212896) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007707) (lf 909817289648668698) (lf 1007707) (lf 1007707))) (node (node (lf 47830433718291) (lf 126452897726550) (lf 47830433718291) (lf 47830433718291)) (node (lf 17114341567) (lf 8412724198492798189612) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490593) (lf 1103512761596231716) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 87046200935750735069642768) (lf 139646432870424) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 1144050653250650164) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 8559964867118130970636) (lf 66527500755045) (lf 66527500755045)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8043735265026314502172) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 9372062998708729348180) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 8781650059574266019860) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 1026915282100977708) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 15033172008) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869853) (lf 139654620758136) (lf 6241869853) (lf 6241869853)) (node (lf 14093884496544902398014) (lf 6494001599448057430048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959257) (lf 1026943869403299936) (lf 5972959257) (lf 5972959257)) (node (lf 106115691421881) (lf 918839882200645684) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 1103492971191943216) (lf 15369789603) (lf 15369789603)) (node (lf 3522845) (lf 8560262118987189125158) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453062800) (lf 123151745466392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99739700883462732043010058) (lf 9372062987713613070400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 7969759128750899150860) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473749))) (node (node (node (lf 1368199) (lf 9328836632) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 8412697168098940895260) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308438262509879316) (lf 1144039658134208598) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 8781370837496880168982) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 954868683179196480) (lf 10805715085) (lf 10805715085)) (node (lf 16577405079) (lf 1116987273641361452) (lf 16577405079) (lf 16577405079)) (node (lf 105784551419033653416149022) (lf 1103473178103300116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249018049) (lf 8191327234213792120864) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638229) (lf 17046790270) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602263833815416992) (lf 1026937269984591924) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789605) (lf 1103503967784779846) (lf 15369789605) (lf 15369789605)) (node (lf 3260715) (lf 891817192172601406) (lf 3260715) (lf 3260715))) (node (node (lf 29140078370853) (lf 15301640216) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 8265123241897275113548) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 6493929535256949604372) (lf 7315742821) (lf 7315742821)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 1026906486007955484) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 94563771711528) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 126458467762266) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 972878684648833046) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004497941) (lf 1117004867103031372) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581245) (lf 8043735273822407524396) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 134702523744288) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 7674638258362913259556) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 119852807553048) (lf 6375596055) (lf 6375596055)) (node (lf 1745101) (lf 1117012562409111604) (lf 1745101) (lf 1745101)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506485) (lf 999917876880851032) (lf 3506485) (lf 3506485))) (node (node (lf 1324114368224616482) (lf 7527046286976412385308) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5436465223) (lf 9150639015030982262860) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291535) (lf 8560009907512451268628) (lf 69826438291535) (lf 69826438291535)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 105563585773596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 972878684514615316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 647215) (lf 1105960) (lf 647215) (lf 647215)) (node (lf 35737416622125) (lf 1008922871206674472) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961242) (lf 128658162139236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1711434936395595868) (lf 909823886718533658) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1252047977422454807) (lf 136348502523990) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564831) (lf 8634103141776224976940) (lf 1564831) (lf 1564831)) (node (lf 1153045214564909264) (lf 101166210834470) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490073) (lf 8560081975002093977638) (lf 3490073) (lf 3490073))) (node (node (lf 106113677910173) (lf 954875276826345496) (lf 106113677910173) (lf 106113677910173)) (node (lf 1777863) (lf 8634031095177303195712) (lf 1777863) (lf 1777863)) (node (lf 1621353597059760168) (lf 891789696731136012) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260747))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 59926672416781) (lf 8634031075386093895708) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 1053962166686400598) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 855766396733440022) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 1144039658134208552) (lf 3557187619) (lf 3557187619)) (node (lf 6241820749) (lf 1103472078054785036) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388959) (lf 8191102054232423186464) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404368998033204142090) (lf 1144037459715145824) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115691323553) (lf 954875276826345524) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 1103509463866605616) (lf 15772442819) (lf 15772442819)) (node (lf 3277089) (lf 999900283755282474) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 704536) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 8486457149184428113996) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307900334283) (lf 8560081960708442816524) (lf 130307900334283) (lf 130307900334283)) (lf 3490135))) (node (node (node (lf 145138219352068) (lf 1105944) (lf 145138219352068) (lf 145138219352068)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368533) (lf 1117021358502264918) (lf 14564368533) (lf 14564368533)) (node (lf 8523800679) (lf 828752501456273430) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 1116998269764829248) (lf 14027071633) (lf 14027071633)) (node (lf 135252682408102) (lf 8633941012189639344172) (lf 135252682408102) (lf 135252682408102)) (node (lf 140202833862875) (lf 1103490770289606676) (lf 140202833862875) (lf 140202833862875)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))) (node (node (lf 103364831715468) (lf 954848888546885656) (lf 103364831715468) (lf 103364831715468)) (node (lf 1663171) (lf 1117009263874179124) (lf 1663171) (lf 1663171)) (node (lf 61029942616135) (lf 1103500669518282826) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440941) (lf 909835988728627270) (lf 3440941) (lf 3440941))) (node (node (lf 88255274378863047984037892) (lf 1144042956669141016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027432139) (lf 9150566957436944203852) (lf 14027432139) (lf 14027432139)) (node (lf 7315693613) (lf 7969669061156398088212) (lf 7315693613) (lf 7315693613)) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 1144000075715018763) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 136354072559706) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 7969849206241004863510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801187861) (lf 1026937269984591883) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 9150539918246993887276) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 1103509462792863776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 8781442902787499622436) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 864785690750451736) (lf 14966595743) (lf 14966595743)) (node (lf 1745029) (lf 15033172020) (lf 1745029) (lf 1745029)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 1071978769453793374) (lf 3309887) (lf 3309887))) (node (node (lf 15503515811) (lf 8412490002516081475612) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 981901273039814740) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 828752501322055700) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 8265060165114212745244) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256791060496) (lf 9371972926716181774420) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 974947) (lf 8560145015501272629268) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 139647037456424) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1144030862041055272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066955) (lf 139653278580836) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 122058139484186) (lf 2007277) (lf 2007277))) (node (node (lf 1677910037) (lf 1008926172627337306) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 8634112148975479734316) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214162190496) (lf 1103500667102363686) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277083) (lf 909828290939273254) (lf 3277083) (lf 3277083))) (node (node (lf 123705863938193) (lf 13690830872) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143175) (lf 119859653066816) (lf 15638143175) (lf 15638143175)) (node (lf 16712016103) (lf 828750301761896460) (lf 16712016103) (lf 16712016103)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 9060024331) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 981870486714236956) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 1026943867054456918) (lf 14698569923) (lf 14698569923)) (node (lf 135256306630866) (lf 6125039690877872898070) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 3288473613) (lf 9060401204) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 17046683688) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061708850118878) (lf 8781442900588476366880) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143888236557) (lf 1144040758250029158) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171361) (lf 1035940071326974004) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 134704671424600) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211559) (lf 909828291610361904) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 1026940568519524376) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 9371900864724097204300) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 1044936278015803404) (lf 131407411765419) (lf 131407411765419)) (lf 3391835))) (node (node (node (lf 106507) (lf 139647037456408) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 9371972895929856196636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 1144050653250650198) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7969741119849947774998) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 112159246434380) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 8043699245025388494892) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612367) (lf 1103478675795738646) (lf 140202699612367) (lf 140202699612367)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 1053928081825431576) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 125351037157428) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1103509466014089296) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 1071965575314260038) (lf 3178801) (lf 3178801))) (node (node (lf 125355869642914) (lf 85765396955164) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871693) (lf 123158993305676) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726061) (lf 972858889278275604) (lf 15906726061) (lf 15906726061)) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 3489988619) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 123151745187880) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 125359358771296) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904835801273) (lf 8191327228716233981974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 11543429164) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 134702523777060) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 999900283352629284) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 11543085080) (lf 1318945) (lf 1318945)) (node (lf 15369674885) (lf 1117018059967332404) (lf 15369674885) (lf 15369674885)) (node (lf 135805189808295) (lf 7969660049559096819724) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 8781650089261079969866) (lf 3440961) (lf 3440961))) (node (node (lf 2751782949) (lf 9150359765465805717532) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 1053958868151484500) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 7969741118750436147220) (lf 140203773485287) (lf 140203773485287)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p34822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2382c0990e0a1f3c40285faa20b028c15950f3818a0fd48794fe984020a8c7f49038a2070fb41a983888e031c0404c4025804a02da880c2910c2543fe14586128e031c0487ec6eb00ad1c1e3838098a1f7048c08a50f9813e02c415750f78b4e0eca87ac6eb0f4543ce106878a8eeb026438188030eea0c02853c123214d43c637e8098a1df079c0f650ed8162184a406c827101a18c2875c2fb05b943a60ff803b00a5439e3758762a1cb048c061820104da4112871c3250545438627b841ca1bf057404f80b10d520c0c19182b2a08b41943e7874503d6003c0029044a0cb1bbc3899064a1bb1aa418150db90061dd286cc0b10565435e11582aaa1ab1c3c38e50d385060b5a823c0150132411c36c47518f9e1d42868c0e521993ee627b83f11f71433e3cf841ca19b01340bd811aa1970ccc17050c5809a039486250c9837e098a863c04d218b05cc08d47918ef21e42861c331056543063e78720a17f010c12590bd837e077237fc6ff0131412604c904902653ee604c841d1f721bf285dd095065942e606882aaa16f0cc416e50b5858a0d32858c0bb216142ce33482e0a16301c402a90af8dd61bda856c0e3022542ae2548437097e125a851c0b1214508460318210a11b190484650a985360cb2853c0c302c2063408990a58e1e1cd23a7c8030e9d428e04f82b2a14315440f1509381a2424a84fc67f05c1427606a82b2a1371e9c3bc86faa133035484bc28105651cf603380d104a61cf284ac8150efd424e12982aea12319b4847c6971026209c412466f8c8210d423e84ab0cdd1b8e37187b08faf1f5c280508d8ca219b23dfc8270f7d205640b8814a1171c1404c50898f6e1f6c41d47ab904e1eaa357c65909861aba818c0cf206120c64198831203d421e071907aa10b101c05b44e9882613a2841c0a30c251d2e04c90470e951d2640f8748a10301ac1ab83caa0ff06dc2ae81f28e83203c3a0507d8e6a1bae40786eaa0f7026482f8118a0f3035c28881aca0ef191c15e901d0cd91d863a5876105411bd641086f4a06b40d415050758dca1aba82dc6410dca407a39ec04301011b7604c87010dba1d040f846e190421d2a36fc79101321b8438346d78e7a1d1436b86df0dce1e3c82d50738e0202623c5c0990dfa1c0436b86dd0dce1e2c82dd05b00ad41c6407878aa0df1d143e7878ea0db06dc0f6506b829a06921c6c35308c60e32834c9d313b617ac4ea506781c64172832c0530006044a831c071053e1bd43b0c8210ec141860358401016d417682e80988e1f203c387505f8e1e203c380505d8e063f6408947658dbe1d9282dc007071140c6033814d20611c2e40f870aa0b3074c56650578076030c091905580a640ce04c90330dcd414e401871ea0a3026438086dd0e8207aa820d0410e79413e0b38112a09b207c39e471b90421c6a3c3c81f0f0d412e09a809920931c6c823c8210dfd1cc6398818e8e231c444018742a08b044c02990438e16410640f86e68e1320843844fcf80d63f3a81fc6df0e8940f641a87f3904e1fca81dc0d1055d079e3a280990dbe1c120efc1df003a079a81cc1b703d540de14f903581321d7c819c81f0df940c60208080a05f3e54335502d803e00c40ee502b8d5a1b9641886e51047208c34b5029881e13b27cbc6511f2d409e0e2863ea04b1924245859f0d0119be22587b10cde1b8e371881aa04719343525021896a060c280501f8ca23f4a80ec8130ed3209c3b4501b8dae40663cf841aa02f02d427550158cc2192436782df0d09404e7e88032a02306fc02181e0a01f062c194500d89fe402e3d588270fa93f4e34586ae8ed70afc34b8fd30ed54026320866e8f5b205c3d647bd8f7a20cc39250078cba1b02802c0d7069d1c5e3718716a00720cc3de50018342147a232c4650f521ed641987b49fff205c3b54ffd805a00bc29d4ffb80f2067c0ab4ff9838e0a2c1144ff7850e08a23ebc815102e1f5a7fac6c70d053fce0df82ea9fe30b9c1758069037e0a241144fef86160b9a7dac35d1f693fb607281008d131b343444feb820200b40f14fe98e7a207c3af4fe785e20baa7f2c09f014613927f1c40f02f613927f0c6cb1fbf0bd43524fdd814602cc0d34fdb8f1a3f6640187108adb158c2b6863e9faf190c2a48fd58d2e1f8c7e9c81710513f460e0863e9f9f102c1e54fcd80a21a0432f83929f97104c05b4fc981ce110a710ce2d1bb2117c7104fc78cbe1a1a3e3c81f0f8d06be0728102835306bc04f81a89f8b12343444fc38c921a227e0c6490cba1a127dfc0d51f7b0d0c1594fbb87de001c22d84f3070e10643c38fb9903e1e7a7dbc2850c293ed603584090785145628a86a48a17142c3524fb38da21a92273c06b06ae3eca271c4e70166138a7d9c3d708020f0a7d8c697064e2094413877c9f5f179431b8fad85f21a927d5c2f70d493ea6256868f075a174424a86970f7a20cc4114fa78d1e17441d685ac9f4b190433685431f47204c3f0c8270fc13e8611e8f9f8d2e1d64404882a89971a3c265849d07f21aaa7cec0e702a93e6e212842d016d3e6632086510d16161c2c5858d0bd23e5e33686ad1f2b20447c9c83310613e46320865508ee19ba7c7cf8f182e11bc6224f8f88e611e46004f8d887610f40194f8b8c8219bc31182bc9f1312a434784bf086e1252335c6410cd5) (ReplayFast.packedGroup 6 0x5340208257021619341a04dd39ba6047c0968e789ba7374c0938e2486c343640d2435f86c20d7c31f504980c609d4824474b80c609d43a55041a08207b2856d0ad0e2207aa8e9d1d306830d1c1a086a4a3a7054428a82b3056a02d403f842e87cb095c1f250e1a1c2085a8e8c1b321d2473e82081eaa0df41bc0f751cd81b20aca8e5c13f031947261f887daa38f01340bc80b6a38b14340d651c3900a00b4080433d867a1a928e0d0af00e546fe3d3841ca37b17742e451bb85e60baa8dcc273036e018c82851b7850a0aaa8dac285055d44de0269136a36702c40d251b1866e46be141909c801f09d438c8749235a003c10b51ad82d204ca8d5c33105060aca8d4c28302fa44aa7e5c17d1f95469e2ef8264a2af05e40269156a34b063c03986f50e65468e0098388a32f104c8cb51a1881e0e4a8cfc26d0ab217da7e5c2911f95467629585c8a0df41bc1c5519b82f2438a8ccd07d031d465e35e9188a32b13f40c751938ad20e4a8c8c71103e5463e25384ec84b3096c12c86a4866b0cd4352518d800e0e1a8c5c46302311cc63ed8730a3130a4430a51879fe607728c2c13b0201460e3e785f8a3030d541c9517f804607728bec4bb22bd441e3a09106a2f715541c951798d7a13b238fc1330e3e085a879c0c521e54386870874ca2ef0c8c0d643e587ca02128bac29104c3104405b425d84c21a8c12e51738f3e10628b8c6bd09d545be2ee86a4a2db3f542a3516b805a07928b4c70b209d0b26164863ea2cf15440ef516581a60f8c04251638ea2084a8b0c5df04c5457e34b915d8f060ca2897c35b06b218fa890c04304b60f9c042510782d60fc483950fb82d61f6a87bc0532086413a879c3f308353f063638fc08ec309ac11681b50ec2084a878c4ad0ff9439641487d909fd418e05f803f0466418a871c0e5023543863a09038a163048c8274fb3808205347d9508783e241bc1c4506380be418a83ac68b20e9416e066841aa0af01948794feb87ea44827f4c26d1fd13f360b090569f8b0fc48704f9784de438a419c06521ed20be13c9086871b0fdc1c6482d8d16416a415c05f2161209e3458f96904b19247e64821808e3faa40fc051225d205e0b090fa901f0584872480987de0e22403c05f220d201602381dc900719247e245b18d1a16c22d6c68d0b5916be34685ae8b571a342d545a98d1a16a224ec68f093912663478498892b1a3c24a45458c8615122a3c6430a8d04ce030813280eb017c03a421380c6084a09ac061026904e6030813880e3017c03843b180ca0ec209bc061026d0ebe03283ae80e7017c03942c18c8e0b0215fc647057d0b0e32382c2889b191422644518c8a1142227c645089d112e322844a857b191c15e421780c6085a1d9c065076519b6320866c8d571a2c355449b8d1e126a24bc68f092d19c632086708893191422446ad8d161ab2358c68b0d61085603182148a93190c2a445418c8615022a1c6430a851f8e40b87e28ffb209c412479b904e1e6a3aac8270ea91c9e4138726802b203c00a47db903e43c236ac81f0da91e4e40f87fc8f0b207c3c947838f0a1e0a3b8c7850ee11d763c2875c8e5f1e1439747d98fb61f623e2c7db0f891ede3ed87b68f631f6c3d8479d8fb61e72396c7db0e591fde40487f68fd720243f547e590121f92318c8330c611fc641987f08ef31de440347ef8ef21fba3e8c7790fa11e9e3bc87a68f9f1f3c40247ed8f9e1fb239dc7cf0e751f3640187cc8f77200c3dd473790061cda36cc8210db11a5e4178696905320b434b4825904a1a5a405c82b0d2d1b6e41486968c63202c31840158db6005236cc6d900291b5636a8014a2b705a413a8300a09f038c827515182be4542855c68f21551abe34586aea04b197c8124ff980d23fe27fbc0691fed3fd63248ff48d1319243444fc78c923f1a1e1c06b0785021e0338086810b019c04245538c96154a1e2c06b07890f2603583c883f7013c0fd422980d208a2340c6490d01116632684588107019c041408180ce020208dc04d02351a0e32486828d0f192434346858c921a128acc6c90d49455e1489084a2ab17843525153825e063a8a8c06101c204f4099514f8a6e00ca8a6c76d0eb320243ac4fb3819e019c0418081034a3ecc2f282f504bd3ece0678067010602040d381a50bca09647d9514b84de0324192829e83fb07f415051498ebe0a82856c1692159451e0bb8509034d451628481a8872701441c951438a121d3e0bb84ea8e3f1d3c38f50c1a0ca1dde3e787768e8b43043a2514189862be23ccc7790f311c6640f8718a27f017c05f8233007e01c289ec26501a20aca89dc02f070144e60e98fa4a26f05cc05b513580620e02899c1bd03c544c604f80a309d91d2e3a58216a1db0a2c30b4703816643b204cc703013144be06c8403016d44b621b8fa8a2570364894c405016d449e14282b2a24b08ac150501b864a063237ec09920361bf2891c7870dcd448603286df2205447e38d8788a14b42940c950f786a643da81cc2732071447606c9118a2371e243cac8210f294466034827f016d0f1e03583c6a0bf026482f8114a22f034488943cb80d60f2a88acab9157617ac55f5113809e0a0405b508782d201848435111814602d4157510f88260a3c309510d89de1072885c40509d9442620984ec804b00941e55107806e)) (q (ReplayFast.packedGroup 6 0x161a9c6c2011e794e2e00b802303c54e26027804d061e0b529c3c0f324dd4bb635092eca70b1bb43c68387000e01528fbc16323ed4e0e13690eea7031b5c0f6537f8c7a07229bec22926f70bc4173537983664dde13d81eca6eb106487e87a2a6e715c496553718166028c0d6536f8c0214c42c0536d850e0924157536b87ba4da61ab83c2a6cf1994360536585e61a929b1c49302714d860b380e302314d7e0b7908aa6bb0d9431f535b803a04029acc27303e54d5e024838108ae0ea29aac16d02314d4e84a8670a4ef10342dd83650789125e36486550c9e125c61c84d706321b0a24bc3190caa187c310864f0c46194c93b8b9d18a21b2430e86410d861b0425e85e90bfe315417382f105e62d8c57f8a490ba612bc34b880b10461e0c3b887f720060af415f85ab092e08b409e832ca6a342041f4527798a2245448986c9268a0c3c26e84db0d82182c2ff80b703460bbc1a69277055208a401681f71417046c16e498985de49da45dc8bb131225740798a32931303bc07b89a49177262450580f1169d210e421884b01ee2122435c8bb10ce03cc43548bb81e203bc45d534f809e07ec01480b68f7b204c3f08540828f1ef40a3534d85de1a929a5c6630d7d3f7e3688fdea69314942a053478c42188c97e53458cca4bc618792f0a68705d494953418ca219aa933c4b124cd4cfe351815702aa0104042533d8a56086c2e2533b9ffe1f8c92782bea67312a42608494a66f0dac1bc8032a277006c89d53358bae074414d8242a667011404353319e1a3c7c2d38f28a65f1b3c3415041a082015a996c7a926571ed42335329897203c4980532780d61292823c353208d4a5694a8500a64b109c28f532381da113a990c7b108914c7e25b9214a63b0eb47c4531b9bce377409f8d74a6330afc3b8881d201148d60769234a62f019c034826304ba178c97353158a864c4e3f2876ca61b0bdc033930ca62314942a1530f80d6135c252530d8342055a91ac4b10c8211e441486db0f6248d2985c067004e00649835309875a1252983c10702b14c160768158a5eb01ac97a53039b8e359c09f8dc8a60310cc238844aa5ff0eb42d752fd88964bee15f92f98ee21eca97bc06702ad4bd621c84a6a5e7006401481dca5e31b2c36152ef8ac218fa976d1f504c94bae40587e50a814ba613180a701360aca8ffc3f523fd4b9e00c802903c54b9691185aaa5c700dc02a90af100d4b86371844aa5bf029c04d82aea47348e436d52dda4b211226d0c1411b414b6e14381c303f54b6614092caa5af011404252d58c8e1da43fe823905854b4e34c92d1838e18fa967c63f038e0baa966c06304d6422a965c1bd03f54b2692d82f901054b1e27592c5813e10ba961c0d9085d1b560d986d4a58303541a182aaa57f15741c552bd81c6417a95dc06507ee1f6a95cc20d1e4d4ade13c817120e54ad632b86aca5670354958c175016d4abe06a92ad82ee02da955c27f055d3e2e194877d0efe1da440a8f8aa55320c440852a79f4619b2952c5250a8d47c68f88386a54735fc0938d66a543172c2ee83c2a53f035c0678d7ca53b169c3b0529b806e0f3c0395299808e041a87ad0f508354a5e8578070a52b1f64414529380d20a2405b529189ce35ea947c0df01c635a2946c77d0651428602590a0a517012c01952898d921afa943c6670c7d4a1605180a10d7a184a0dac26b036a08b4109528387fa155c1c452818faa1eac228527f8b5649f617d820f05c949ee12b82b581a20212156c2b501420ab293ccfff0efd49de18382e4a4eb01fc0ad527397162a042ca8b7ca3530d3c8d4851ea4e3148c2a1526f886611b422552678866499a936c4c30d5e49ae28092698fb220ea933c46d0d5e112c3d6883682171b3c35241058216006c082526589aa0f12931c48924a549862098614a4bf034c217525d8c5a151a92dc0d3010949663d88828a4af130492ac4a90a01494e21c8458a4a3173c90b524f8c5a1502926c4b707a9492e264849ca49301fc0ac5247898611cc280524590161fdc2d747538fe21d4a921c2211fcd48ee237923b0895490629585c2a47f06841a5523d85f60b9a24cc4c1093148ee3d8881b201148e63d6844aa46f194480451558c96455291ac815089618848045233a4660afa296c52f0a5a00ca909c4b5242548ce3119008a46310e4250522f85e21a92906c4ab241948b632a922ba012425684a8328a453067c0cc80b6829303dc0a452278eba0902912c46f2429488e3fb880aa4430bec194521f8442171290ec6970c3a402290dc22105c948660df8228a42f0194031920ea42b423c804521380c2017c0c481468f8342ac3e09211902a4022907c5250b5d483621a849aa4171e3c838903f20e6002c0f6520980ce033c05b520780360772902c0450105480e02381e2a40308348ffc35323fb0e248918056a25305dc06b9128a3f7118c1c68fdb023147e60a18070a3ef09bc1928300a3eb192c0f151f38a62170a3bac26f064a1dd28f8d12300a947be2ab85f6a3db05b408951eb8aa20e048f4c3a508b146762ed919ca3cf1b9c02b506b81aa39e483550e184e606dc87051e582e60cdc0d651e3866e47860ba81aca3bf036415751dd8076015a8edc037027e01ca8a7c539229d476624884e4a3af101427551d5805e039c1c990d98ae615e431f4e79a062) (q (ReplayFast.packedGroup 6 0x502c042475ba42e176c49d88c7244e017c03285cd00c6177c45a81d504821d6c1eac79d07a9503e1ab83c4a81b0f1c1e283630945502e00e801f281308a405a83c4a80f1a6c35f863b094550162ae9358a8070284051822900620f1290bc941242e231aa00c413051602da9ffc1ff04023bb290bc647242e1a342e688b51016017c03187590482073c44c52178d1a17342f1893b2446485a9fec1d504814fee3718f90a7f3121c28b5227a44e178447552279276173402f806327f223ac2ee8941116a485c0ea92270ff54fe62f288eaa7ef03cc98053f589121a129f9c30f26cd4fc62c881d10bae49c29f7c02d0036078a9f6c2e705da0bc47fc41ef9bb607ba9f5c52b0bb6154a950d2a10b894fa60919398a7cf08b48a55381881a0a2c2df8610a6b3376c9c04f79836e4d62745c6c90d8528762558a1c9b433d947bc85a71e71366e6cd8c970baa2fb26cdc5d10b9e2f9a50ec4b9096e2872653cd9b1b423a2a32dc65b0caa1964653512d899244b29f2c6670a5216029f1c2eb048a3fc2440c03711014f8627e841ca7bf09142a893dd837e07829dac43909454a5e29a8032a05f194481786aa9fef070c7fb488181764a5c029460f910208049da460d8c1a02d430753db8442097a9ecc28103f5435686a8138a7af011404053d588e211d423b8c18a7a7069c7ef81a4a7a317542a047bd8ca6148c3de866ca6ef15749bb53b982864ee29e7c4ab086a11229e6c4a307954f2e3558f959f2a4022835c03d20d54f2619e82e0a78f14148ec53c5888618fa6cdc143027a366a9e1c67710b92276100889ca7830cec9a653bf9eee3d8c2d38f36a77b05bc9ddc46302294ee61198070a76f054435253b583fe3baa8bfc01722fd46960a180bd00e541ae0a191a49f6741ac81882511f654ece1198074a763133c3e88714868b21ac19ec34506794ebe3718670a75b1dc416153ab8caa402280ec66d203a0afa9d4c1b721dd15262eb81d505864c4c2a4506d84e641b28e8c1ff23a14e9e954908ca74b197434053a3824a05840c9487d8042005c32681068c63199443e41bb8c460afa0dcc1bb037218c29d0c12508be21329cfc78d20e23f64839800902294e7629285cf0a854e6e2948552a73309e482245898ed20b0a2c2c5890c721612743c1611d0d4cbe3858112a57b19443555281877a170a8fec63b05b940361a983ae9feb059c95e4f2b90263b663b482bc921319349a6488b8fc221260ea85d70a911f76055809d035a3caa33bc8490fba19dc33f8885809e013416d47dd9092122c3ee88571212047c09180ab1db202740d6884908d6008400b888b1c8e041c46788849c8f10cc22687ab0faa3912445c021002e041c467888a9c8b12c4280490990ae1f7408f8123109211ac484848b11e212c494085009bb7004c00291fc8fbb1f7406380ab1db2027442b81ad109202bc028804f009a376c7258e4d1c8e38fc275820507de156c36b81f104f609e472786bd1c89376e027804d0042005c094848b020e376c6e6820520193e0632e8ff49ef70bcc0aa4f2b809a4e52788c30705a93b6602688491cc219fc33b804f05b5398633082df265d24be0f188c38bc61a92424d01510921f7420b8051112e0ea442b80ab013a06b400b80231d6a07fc7c085a103c5214e21984489093225c80a87dd082e02ac04e8051009e005c01181ad10920ea476c81d30b42078c7308ea5125e13f442948499092230c23a88be9db3105c02883a90b4224e2730c1d3013a02b4159804d0402395409388569ca3117c72848819db2081c788484ba6260af2422d0e705411f7642b884510961f7473080af015616849cd86808fbb3dec055809d035a2114730884b002e008c0f1892f1e563e04027804d03fe222c440900d0a061f743c190eb06513e060268e5902463aaa795c0ab013a06b449780170046078c05680211e5607fc7c0810705664e5e100812d1be93e0605780ad013a0dbc159842f04023bba795c88b08ea2222497c0170046078c75a8e7d1e5611d444588c303a624ba75ac04f009a397c0918eb49cfb013c0268e7c9e57005c01181e3009e01344268889117e242c0e98e7d824e3942730c0af01564e5a422d39905be212c730804d1cfe3e04055809d035a3b3c091804f1e5a02b44228201239a3d32730c04d1e5639f47bd804d009e398405680ab013a06b4725812f108a08048e68e6a9ef70b7c9cc4f2ba7320b7c028891308be3dec44b804f00a23cac0568201239a3d2a9ccc84b27323dbc0288f5b009a39c422f8912a73302bc055939927371b1c2755399815e02ac34293978cba13aa9cad395024604a46e853959bce047c721539385be06b293ac1ad05ee069a806c88b03162202766ce71023e3862425c84b1bd13ace7ad855d1eed37a6027804d0cc20b6a6f1c3270f0620f26eac2f924e923d63b482be909719fc235848b0742212a435c0ad013a0aca421c86b108522be0e781d3115d233e0278def040a378a45cce0d040a37ea43ec04f009a0c6416e484b81560274010801705be06b4083887d1bd222e442588f50316233a45cc04d1172230c6ea8852917312c445c884d0866403422448b9809a062c45c8dd581e6048c6ea4de9809e3acc1028ecc90fb008400b8107015602740d6884511162214440887d031603cc6f45391840207fc773538f8a52) (ReplayFast.packedGroup 6 0x26d2a21c65529454c66a21861d0c524c62a9acfa5102618b476c484b8c46212aa99d4610ce154c60e982c28e53191c394872f1ffe1a5c31482beaa5f07540e98a72aa5b199c29a863eaa5707540e98a76aa5313242608c46aa4f3fdc17255218c7a18eca90552585d60b9c1448228a8871904a2155238c82485261ec6510caa30f2a90c1f70b15547e1079244aa3b1f5c8045443a9461b6c3119442aa3740240e594609557073c5555519a9b64a92a8bc1d114fd545698a82c297b70c541724a2197b612cc25a8a20aa2712ec4f34bdb97b612ec52a4a09aa262cf425d8a08aa2712cc25a8a00aa2348f480f4c09981212b45db550f8bd616a481e92b4982330442568bbeaa1b1924330863eaa173e24601534990521f147c48c04a54f173c9539348aa1310dc60155079f122d22990c5d70ff91f9e9a493210fcd54167ea9348aa0712aca6c550181e6112aa7fc0f3292d53c63b894f097b312ac25b8bd8a9fb1f8c3bf54fb8ba620a2a7cc20f05d553de2f586570d5553d621a92dca9e707447d242bb85764a92a78c62305792f3e25584b709622f3aa77c0f328ed02060678080a9db18cc31a8580a9d7118c6c054e9902603bc2c45407a81a1034a0354e7841e483aa64c989060e198416f94c894f3074c53c54e5862e4a4aa71c4c30d5553867fb8988a9bf0c74251863b0d8553760bf9220a8bb0b9c80482fb28ba2042a6dd3130585536634586512945535e2619074a9ab0bcca5883b723760b9c14483dd06fa08a40ab930700464d0aa69c66705b553463c190a8a89b130ca2652dd8c8a4b72a63c645298e20a2a67d009102653363f092a4a9830bcca60530780f24c1aa65d279058553267fb82d6a98f1ec49fb52fba5f64fdaa62c65d0d7d021e0218086a6bb0d8c9ae53ada75a1a5aa61c80b0fee16a261fc46f08f230fa571c5cf15c516a629385eb0b51502e2e985d115815026a04940b0f3a0bcc98354c189462f9631b86a4962f0bbc18382e695cb2c5c2eb85d515c92c5e58b85d917c92b8e2e985d115c55026016802f28110f561ea8828a97f03dca3b54bda97652f450c84b3146152f625a84bb176952ee25b84b10972287aa5cca3b09762ef2a5bc473145952ce3f387e90ee21ec4a5982c0a96b11e4a3bd34728ed29363288655149952ce317844e97d317442e78be8a6834f447d19340a963110425154af83a649c2a56c401078952ae0368266a9531dbc3b887b10d2e189c22754a78baa1ef2a52c3190cca1b0aa12d425089d528e32392149c8f130c72354a189864a52a4fc35d08120f12a4ed01f2937457441e546d82ea0ba2520c46f1481367634685250b9e365e7ea85429b23017c0308d9d1b2e51b4030805f127a4b6c2ae8d90a863231ca18893aa93306240c089c6a92f5184804449589921252a4ac659099241d2a49c06b06ae00ca4c8c991142948463289210a9231fd43f19348a91f1b1ca1654198caa5062a46c02f003e041a214c429016d522e0bf8328a913192436686a4a17742ec804548788e62fea337c0f30cdd521632a8c4ea41f173c907548385c233faa40c36507951b1618c86650d8951fe3d887e6a8fb198c2c5547b838e06fc2a95447a88e20da621c46f188551e62378b62a8ef4024a13c8130ed21eaca1354758c5e112a795cf2b0ce150fe345943ea8e70bec35641bb8ffa1b6c4098fff037619b2a38c2fb26f551b62cd852928d951be0c4814aa4b34964227546d8cbe1602a35cfff058551a62f58c86a8cf17ac611546581ee03cc4b254638bd62e0aa30c5891025517e21a9338a8bb3e4c357545b89923102a2cc04b03c5515e06686fca273165489c523b886648ea3e9d0030fa5515600f81e2821719240855453816206b2954d2a92011514629385eb0b61513e9a0866b0caa2d9aa26c6af24d23912a25c427091a145a91dc0f70caa48eaa24c771057d3e567ca86ae90731fdc41c86aca88f2054846544594d203dc61554439ffe0afaa20c6410c8a2d5aa1fc7fd10264232a1ec55b205d50ee2368c56a48b1a3492254398d161ff44099340a86f09fc159499183062642a1ace151bce13dc70c445188a250ce97c82c2a847190ca1154318c8e508aa17c0f7031237aaa16c65d0d8550ae2e78c7ea8471a342e79422a8532e0c2f58b8ca84f112ca12c62f057d508e2929244a8431a2ca0fc6512429423e8478670a83b11e42368b64a8371a2c3468b88a83311cc90a5375818e4dd2900c3f5240147ae02591eaa09305a4824474b82d21d2aa0bc0c727c11ef62c787bca77303249dc506b817a41aa976c69f25d94e160639384a82b033415151538186454a963c405258d47ee0b791faa82709d418251ef87fa47ba856c2792159475620891d49fd7031c7f54fe9818a3fa29edc5df27b5479606a91e4a76700fc9d9538789624e1a9b1c16b26c550462e79348a57f0ff495f52b385064aca8fcc03d23f1492e21b924a893312a424c524985e64922108c27504213f160658fc49f2f03247cb483387ea20ca83fc27720fd4fce01b882a904f190441353df80964f7a8d2c03d23494e961428fbea67b177c99e52a58b9e4a92937c4b124dd4b2606992c887cb034c1f248078176201a7f7c2ef1fdd200e3668802a4831b2c9f952278bb6490290bc6c727493fe62de8ff8a00f1b1c80343df8b720f7c128879da806)))) (q (q (ReplayFast.packedGroup 6 0x130c4d64be385e6549417581c717c6543241cc8392b2f14942d54be3ab062f8c1799525006200b422a8442a8d70754a358240a59f4b3ca924be3aaee2f8cac85409a8121292ac8c2f32ad6128aa6bcc1f17f61964a6b558789622bd2ab8c65720e9541634695048ebb1d743f44be388722f8a97dc4b125f525a60e88968aacf1a3c3468c7098d31a3c3468c68aac3403c93c82beaaa71b1c8038413285953ee26f83b7094948d617992352a4910a6210842884c301441305315857a163498a54e783aa2c2aa1dc3ad279e1ebc3fb94e705d52b962f386a495c72b8c5724d9daa4a0bac0168d9ca65b0d7c1c94d9d8062110c9684b6b8c8636725a9cfd525492d060aa8157167b0104083445181e61142570c4332659042e0858ae12b45042e5708b7715c22e141b88b3d16a62b840858b4108d6557a085d43b06ea2dac59e82f302161b3caac84eb0146102c173933f094e0ccc31d85a10d052d06179864b0d8e1a94aa984bd159a2d0434684b10c8a0bcca7d92950f6205fc0aa80ed24de2d8aaafc5a1242d554ea0384a4a9f71a34a7d47c18caa1f02a85c6630d81541e06b81ad016610baa6ac77d215153463209420a8bf062ca688696878f10041e35225803a5642570cae128be48947304be385e62f8aa2fcb5328770bcc59e83752b322f8ca86540b896230325a9cb5316794d2616282e496a70dd41798b5296e32dc425352fb8952303291ac01d005a565a912c5a11679487601680310885322e07992fa97c71104a92801d2b2d2d4e33095250062559a59ecae117160bccaa58b3d06ea0bcc5a9837115c251045b584bd283654f45aa8be328362d5425884792529301e05184ea967b0dd41b88ae116ea1a345a68b3d096e5104a9e8c0698331ff441a86aa97c705fc91a815495c30bcc5708be32a960dc460c4c638d161a346564c1986ea30ac17982e72a4a0bec00e95a101da32bc9338c5a97c72b846474bcf88160f12570c2f32a962b825dac4b717bd2b861798b5306e20dd45b584bd15c2553c17d8bb52a7a2d6c4168c2c95c32f3c5ef84b719222b84179923d10592ed623c84b128ee03b45c3d5a116df01140ac4b6ba9aa12925adc4b317752d4e1b88375176a2f8ca208b4116a62dbc1ba8b4b16d632345ad4b5386ea2f8c5a98b5706e22d145bc9441086a2e1cac38fa896a70dc45f18375288230645b58375176a2d4c9128b41166e0eb441487c52a0d2d4e1ba922516a530661ba8bb5169a2d045b58c07991a2d725f1c37117c631dcabb8375176a301c60c8c63086a191c645846d2ae2558441487c517960eb4a2f8c5e99172f8464995291f51318ea1d8c8a9833301c1ba8bb52ac253d2603c375176a55c4323956110521f1460c8c27177a0eb4a854be386e22f8c1ba8bb52abe301c63184792abe191c1ba8bb518e21a3490e921498c70dd46064c0798c60dd46038647191a30c2922c47d29dd2f8e1b8934917c6489623c8375176a54f4a7a4be3aaee2f8a646c6552449310e25e86c297c70dd45da868f0c8e2b8462182f317c60eb4175820f248a18b41799525003a1dac07695a097c72f8ca6c846f1785310e6468375176a2b8462194d8a69355dcad38bcf06ea502c3478647176a0bccad583ad2692191c1799552ab57191c6148651098256a691e9074ab4f0dd45dd55a583160cb25e7c375182d2ed65e78bb4a817502c2ec85d115e5502e5dc85d315b52d06a058b411595568e1ba8b54ab4305540ac80cf0109318e347868d18c52ed65da84b309522eca5dacbb5095a301a90ec62125b931d63258529250d2f763468c74962348743b882bd0c52188c90a4ae1962217442e98ae096232f742ec8b10ab3f18a415e559d984a174c57a559b8d1e1a3460553afa75e1132accc52f2a49565e0839582ab2b0a6c193559388664b72ac8c02d020d559e01684432acd563e0149524ab1b130c2608c38ab17046c16a5589878e102c20694c496d71a3c3468b6aab0f12fc5b24b71881613aa5b3d58716e212fc5b35587898613045ad558596ee261623f8473130955feabf8a80ab070bccab982e72b0305d40aa503b85ca0d3413f903aaaff164c5c1557d8c82423a5a0c5d9168155ee04d80a5035a4bdaabcc2f32a4955de179954a8ed7191c3b5557588e611fc4db557382aa056406781acaae31a3c3468c72a43b207490e556f85161b02ab6c63b06320b62ab5c4a7081655a6aac84eaaacf192c297863eaacb32ac2e98b2aaac703b498c553daa7a17442e98ae6a4ff149c2f5927f25695586ab085d10ba62ba2ab0cb250bb22fbaaafd53d0ba22f526f1cde30d59282e1838a0aaabb073c15e555b8ba62c4aaacc17d05cd555e32585e126c9555617d954eaaa712a434688232006202c3fb84c1267218ac31085af24fa41d2817c4c308e640baaa8cfd103b9125621b8494aa9f0bcc173423f85e61d5c3bf8327065a0bec0bf82e502b6083c036823ea8d751ac3ab4c758d161a3c63a530782b205543ce83b724114c160358409293e4c1c05b47598c8e1b6c4058fff0eb20b04120806d26095536076817f02a9552e18c82e6aa930c6417254f58d1e53d2aa3c7fd2a8b1df4196554383121ca40a54e4788da391aa6ad1bb29aa5022aa0c4c3204154fe11982c2aa7b2fb42ec8b22aa770d5c1e454c58d8e5312a9ccc970bae2c8aa9bc47308fe) (ReplayFast.packedGroup 6 0x32bc35885e90bd6328c5f88583096e1f9a4eec4ad13b92496abb8925150d307e179955897c7309c62b8cad18e62c9625589dc8ebb1d741214a87995e2c9432182f318562a1c63b84ab16cf277462d4a87ab66042c17982e72a4a0bac00e828916ba06640838154924b53245b38925095630942558c2d15ea30042648bd7150e074454d4bd798021964ad34925971e31c45eb810b05e62e3c366958f173e2c2c61c89250cb2553c18a831705f610ac60f851d097a3f4c5f18a86983f05fc5f192a522ba1fa25f1c1d516d92f5e5c78c78972f197c5cb4b8f85e60b9c18a831716b92d9ea9c8b6729ea2e3a3f3c58d0fcd2e5e366848d172b167c3404b8f85e6190c61689dd18012dd6366848d26492d9ea9c8b672a9e0c5418b8b5d17ba2dd25c4c65920552dd6ac98c3896cf553c18a8317181a2d76179958f021654947fd8023016e0edc5a9c4d509492bc657884ab095a2ef2578cc0f096e2f5a18ec2f3063a0b9a56bd2dd184d2b2eac98c3a94e70bcc08585e7291129c621a95088d770c6cab782e4885710ac21180b6847f042c36482f32b1e135c173952529be1294a60831b0046501c7fd94fb016d042e11f95b5047e2f8c08586bb193229c42398c4894e3042c5f1823f0d763264abb8c9b0ca20bcca2e8c48931f11cc57846bbaaee263c11f810b14e212a453986bb18da30cc3288473201220447c995550d5d29ce258823f02160bcc5658c1f17f61944a2e4a71aaee263c11f810b05e62b5c35d8a730ba62c7457d91410ca211cc5384a73931e1a3411f810b14e52bc623f89b095af55dc4c7868d047e042c1798acb15e22b5c2e98b1d0ca245045384ad795ae528ca6c948495e3042c11f898f159655dc17982e705f62d4c2e98af1163a2bec933954d28992d4e179952500460b9c18b831505f655dcac8843105d6042c11f898f15961904346882929ae1ec422580ed02aa4c1c0bf8b8f09492b5e320941f17012b2e61f948694e7312c3209418931f042cacb823f847e263c644484b9096150a4c7cacb131e08fc2e7852515ae194489c8a730b9e2b2c292898f15ae194489c823f1542263c11f8b03166b11dc4e44b0383aa1944a674ad7847e55dc64845338a664a5a565c23f26212a1ea66883493bb48f4a4a49ad8b9e1a344d64985899226124c7c9dd2b0a263a4eec23f16ea263c11f8ac916ba19547d1498f847e2f8c5bc4503a112119a11fc2f313ba08fc254898f08e6140c54384c115fa194432185d72b512a1e28189dd131e11ccabb8c588a0727744c7847f08e6140c11f84a90d1e25ec2e789ad8c8607545a9498f931e140c11f89dd021612a434789ad15fa54e4a2149ad8c86175ca8b498f8a0608fc4ee89ad131d29c64c29008935b173c25494d8931f140c11f89dd0b9e12a434782f3131e552c4d6498f8b9e263a4d6d4431605263e3219516930b20447c995108a072c5c28147598a4a173ca79450393ba261411f89dd0c860bcc2818acb0bae12a4347941f2a962e222f6c6512551140e11f89dd2aee173c321850309222d9c2e784a90d1e190c59a92950316263a281c4a9284108fe58b823e89e31abc9088836853b204c40887f31f26483c80f83ab097a129211fc9dd24ba48d432884f10d7608fc58485cf0a4a29c211fc4f10d7627744d68759096649740ea85d7246a13c435d89dd0ca22e7c80494971026204440d881501da1fcc7c987d9047e0a5c14e8c7124a230e426186af257a0bfc19285ed0dfa140a3acd25d0bae13c435d923513ba26b4a6c44f193ba48d4328868b24ba13c4543875916122bbc2e784b129451d66543940b0eb12a1e239847917ed1d662eb921489e3277432886a72b660bccac882e72a4a0bac31d863d05f60c5418b801d0046083c7fb84f10eb22a1c25894d90b9e2bf456b84c30fc614fc9d34a878eb219447ca8aec8eb311cc23c8aec89e3194417985d703aa1d642588a8708e613ec278949d17292a1e3f18b970a4a44e454347e39f165534a4b475983aa175c328868b0c860bcc3ac86db0ffa41d431687e3106a12f426185430d5a12942c785e9260a162c6284a71a27229c291ad2350d7655dc63c532ba656204292ed2350d762db25d7cb650db52e3e25e929496cb1f8c7ff925d0579277658b952709522f8c59282f316ca277426082eb041e190c34787fd106a0bcc17382fb292a3f4c58086230eb127765f1952709521a3c592864305e6552c1738baf05f61a5c3c1900f13b92d963478b250c862d94ad6954b171d549e91a8be30d7631da967c3190cca549a35dc2f305ce193421c93b52b221aec96747c188e61f024d6c47308fe26b2a79c59529e548d658b9234964b175c2e78b24ab6b042c63f559797c63272a8bc1d516215246a4895969f47173c53f95170b2a3e8aa8cc20f0bd216aa223d4cf088e5462988cbe3191d08f6107823c9f4719ac7d19310a42b190c90a5315a62a485aa8bc1d52a2d549ea9382d6ab670bcc0169524ab6331942558c16a85b1b1ca16955309c900960358024a8d351a46484a7983aa29e25f1d4c917c556be25f8c5ca2d749ac7e9503d808e45aa53cca7915a11ac6acb903d0d6156b625487fd106a48f4357547588f603cc36d876b0f5a51d2ad5c11f1cd154e6a9c85d30b9e2c62ad3d5551fa5568e0c5847525291d660ea8758a28313048a055998982)) (q (ReplayFast.packedGroup 6 0x199c2c5541f85164b449be54158afa2f5a9dcc03d27714e161f793849f671a7c7d9541384e250529edc16928254ece17893daa72f02fc9d951f9817a47e2903c5e3240d437e13e90de8eeb058c3ba51d381a6474a8f8c1ff272d205e09193851fb2205c008800323e13fd60308ff4a5ab507c348823725aa5512a0fc7fd0db61df47ff953f06594c863219320a4d313fc9348fd2a8330aa415380b6a81712b436d53118d924c42a04c4870a35501e331860b0d814f2e26e851ca723035c842532584320ba298fd0950cd90c4e14292ae86230c4c18880b6a623135c28e5307995217445f853059c2e047c73750838142420a840d081055d4aa61fb849320192776033809b014a2772952c63b01d54a5e03491baa4cb12aca7a525d8c720b6291ac71b0dd148562bd863ea4230bdc0d0815aa25b10d42274f0b8cce161a782cf05225a3c2a903c52f03b2154a8b2c0e702b1203605094528cb7196c406515d9e1207fc7974f3189864392771c2cf0c7d36ce03482ea9b5f1a740ad4da79b4e3cc46d982311de1369e6d3822d046636ba6d3cda7045e3b8a896c6a91e0d422627584a4a10309fc14285c497c714ac2a9804b17c540ee0169206a0571904a1c4e499c9237ac0918dd69f47037c08a4e49823e04a47244f958b4e084a633c363078530eea948c3b0986319a7c5cf4304023c8a7a9c6472881367614681fa995b0a4430b4c999ea63dbc3548f7298e711042518c6d979e129a62bce6f1e863c8c4078ec698a700e402a4c498bb2090a586cb0d27223b5a61fc29b0475304616d8bf581d218fa5f1c52b0b9242f42a94bd9808a4592586c20716192f5e14781fa979719449e549379efa1574796492b926e24ac25f891a97373d1c1008f26971f3e3401980fd08b12d9e03f83e896bb3d4c7a183251d8d2cb6acc89bd099226ba4e2c9c5164b12fc4dd4b0da7223c3a584c049020d2c0633082d695fb039c31f4aed81e6391a56bc20d040a3c3a4eec1ad02a526d60db874a935b12b4a4a497b80ee055a406c65318a51d66320846f263d1ac617c822105d50f86a2392bc863b177c7ef42bb97b2304214ec9b50d6108fe11f846b063a0aec14e431d86de0c721b3c1d52a290c76a9c823f08d60f8418e864305e61d64406836708462f8a406caf3164e2c245928afc8eb308fc23583e1063a20344bd875908de26d425589ad16c526d62378c388eb32ba43ac8a9a934f103c1d4480d847e54e4235831d07c2190c179880d134e31dc5968af7164a2c024d3c46b07c20bcc32486611b392036a9c823f06ce2032211c9a708de11f44da43e182160bcc1f08ffb05d65494173842300465392406c46b063a0bcc61589dd18ee12ac4068cae93bb042c17983e11ff60bac173894508465392358c9a308ee2fda1f0c2f305d65494358822316b90d9e11f846b063a042c5c786490cc21b34340858d2a9e0beca9c95b316ea512c0bf84bd06ce110c31f85210a821f7c3f48f930f060f841948b9d08e2264a1f0cbd707c10ed61da83e8888f30ac4ec847118b50c76179958f02161b24aa4831926ce0c741458446876b42041da8fce92f72774237847d12f52776576847712f120e64928838934f2ffc23b89a6907320e4600492588de11f44db483988ee26a2406c64316cd1ac608582f32ab2066428c43e1973642a454f42bb8216193417986d10d4a06841f0851e847f1ac411f8ad710722494a9c864305e62fd45868bcb08b22ba421882bb17da315463889dd19550aee5ee85250c86402461f88130fc20aec4064bcb81da2f2c3288c3fa632525c0ea8b0b095a2b9a5e5d56317e612b463c4ae98ca22b9632a8c5c924b2b5c11f8839170a0dbc5868643171a2db45b1912d168520e6326810b05e61b243188ae505e6563c085831d124a0c6c41c488184662202358cbcb2a7255dc11f864305e62fd45868ae9047e2fd458695771796318ca9c864305e62e2c35892a50fca202c63b84ad17e12c3608582f3087254940188b0c97eb0dbc11f4bcb847e042c179948906de179a586d3b524ca129a581c11b05c20b52574cc73195a315c4ee8bee8d63190c35881d516022c344ee8b2c95af08fc243810a94e30b8416d492582160bccac7831d05ca111c1119578888f111c41cc6c908561f8e28b851f09b648a2358ca7115d108fe14e823e888f008c114429dab66042c36881a105e62624183834d04fe08a481d801d020e056a11fc6b105e654e411f957717ba1f8c14e8447170a32aca818c70853b2cac328829c888f190c41c81d5162212ac61e84469073190c5c68b6d164a2d8a3f1cc2d184a2bd45818b54853b2b3458584ab294508fea9c86b105e608fc173952505d6249417d81c7041e3fdc03687e310722b5c91b8813053a1d545c293fd16452b5e5c68b2b195631740ea8655088d20e656b94d9170a194414e8839289e17a4a31858d15c7199c2c14ad78c862e34a8b8b2a8fc72e646168af516aa075432887e295971a2c3468c28950f30342568bba94e716545444a7183a22a42492d5b305e654940ac801d020d1f9e14d8ef08d6355dc4928ae314e6318c1798c2b0d622bc45658a7118c6190c3f3943b15ad1f9e5fa8b2517951ac66158c630d62315c5f78433096e2b5a358c2f305d63fdc1079525038e00c417382fb1856042ca0484bd09aa0f1425384310c76) (q (ReplayFast.packedGroup 6 0x3a640ca4dc782fe1b446e3932c9c6712446ebc40b26d1371e368830d02fe00dca0483231c6e14147198dd71b8e04bc0af907c9c6f0584091907c9c6714140bd8459087a046a495c04902010a7e873829e921304bc0918e38869f081c029430d92121a8c9e886d102fe4c0c22b8049027e02f419184ef272624ac186834d069e0b1c71993a30dda1bbc39b87650326024c1d18e3b041a0a8a186c4ef064602f4981804908ae24ac9c993d10da205fc28d8405027e04ec06c93a3061a1bb271ac2050ab64d62186c3230e6e064c0b1830d066238da186c30d1c694e4e9818457064613bc9c9548588be120a9c9c161009202f449581931d331cd437593a292131b44484430d86461cdc0c981631d3205ec187830d2726471a495c13f02760404072812f125538de7f68e36a89b0d4c1fa8388a74700dc02a492b817a38e401b8161024624ac0c95303a606121c22c530382fe02f40a1813f00da0c8c2778453087a377c01b812f00aa1bb439b93a303264c0c0ae811aa88f122480a543d8802503a9e8c17f0da24cb29e1c6d126994e4e05492f509d94cb6243851ea5f3018c0308d92a4bf153c6c750e19ade43846b850a582c24294089503780c609ac1169036a4ab09ac151520b85f2177ca4451958d9a147a8c8c0cb2329462e294859b0aa54616ab9817302a943ae204835d0725423e9058389001a004c8775067850a44147db4f898ba617da7bec4a709463b2e1ab8bce9083176c42045fd87fe17f275bc3bd094d212e75b861f10953adea9a866c9ce303dc725c4b928ed2116062884500ad388625f92549bb3012c89a81e49b9f0fb420d4d8f809607926c4c1f703b913c623984f0988718f425184a706ca2f3a5f7c40b07851f2626781350e361f225e5c3c109412c0e32084bb211d282e025949292a30f6492f494b8d9a1234340493f88de510491b49318ba22a3a48dc5d517dd089611282190215244e2f282ac90f701a4033825d10f5241e01c80e1027a030c478c135246a015246cc2cd2659235e0b7845d1f4523461fa8353070d233e070815f0269233627a816522a5227e0b38114913b05bc8c548898b7e43fa442c1290246373a428cd8f040a3622420c52b0b891f060918e588dab03b47bd46cfa5f249ba33bc2fb1885193e0628056837318c4087c10f0372221433480ab009e008450582e088c3008450543858a62487a0dcc1b9070a245c2308021002e122c0834461870a21341c28917117e06e423080f3091623c2230c385122e06e4087893101560274442867f05be222446881ad0316233a1c2c931070a232c46684c30ced0e162308385037202bc05584eb021e24c432789510d9e1b54027804d110a0ccc16e46d5809a1b546f681231bb11b5608f81291c951b3e49880ab013a01340d688d7031637b408f8e4a8c9f02ac498809d0cee130c32781ad11b21f740c5867f113e233c24580f31205193e027804d05be0b6a230c1b91262008400b810708c2122c4a844618cee25121c2c6d5126106e605780ab09d6043c498804d070a06e4230864f0d9e1b5642e93d10ced1b3e23a93048c9f245c42686850d9e1f72230c04d08c2213423f930488c30134239930527a23dba0dcc385015e02ac275893100a2013c026894b0d16193c32086510daa48dc4088f930f82130c3578f7d1e5a39fc710827908c250f406f816d023e044c0dc91908f83193c4a586d5246e204c3d58931070a02bc05584eb117e1f04483925311e212c442680f3089610c425147c180a2013c0268f7d1e5a39fc7168bcb0bda50f41fe838b01be05b408f878d1fb2045236ad44d0c9f24c44a5864f1226130c23a93c28c9f252c1c280af015613ac026864f122e213472480ab013a4e4a327c93100a2013426186771cfe388408f885c870b252c0108017070a041a27fc0bb006e43da1c2c10f126213fc4838677070a245c027804d21d6511c2f6438589fe241c05780ab09d60e1405780ab09d619dc498809d009e0134327885d08ea3cb473f81231d9e06b41a1889d1e99193e028804d1ce23dbc22f8f5a870b008400b9185126211cc0278f2d009a39fc32781230186058442884730cb217b413c83848c9f24c4239804f1e5a013473f80ab013a3b3c0d683231d46059c071864f026a1c842f6877704f20c02327c4730cb212a4a8e44ff815e02ac27593b4821f1984087944d021e245c498847510b9043e3328b17021e193c05780ab09d619dc27f8931013a21740d6818b05c23b22327c661021e24c4332895089ff24c446b86770cba236426188d0821f043c27f8665120d13fe087863b097a128a1c2d00910361f6440887b510261efc25484370f823e2427f846700c20fb4833410f821e02ac58b8669009e00842f682fb1605043e08786651235043e58b809d015606b4498864f015e0144027804d0cce199449f88d909d62334420885f0316392c75b8ecb2176043c2ad8385023e080406286d52a6551761d585c2a89b5134498544f8b7e0f12485d4a712155136239944788fe2132a1ec55d287941f6061818d125741f402a4907926224ac26184c1120d4f4642f84c3109925464a884c3122d3f567ea93d0a3cf013c026863905b51b5601d86d523cd4b86970866aa88712dc4295441902650ee3d58852a873013c02694218cce0b7290dc2f12435487e2ef921e8b17) (ReplayFast.packedGroup 6 0x33487e47678aae09c406683ef0ec61d7c3b390710f261e9c941838b23de17ec82d841d06a20d4c26185a5079a35ec5e78d809b93094c5ec45678ace4bba6c6c2f900ee056a6c3d59524f25572609c47d08fe304a37cc6f926352b0e76381271c8527b6093812d025e37224bcc979046208b46c649799b0e08bc72a495592aa25e44f880f313d925e607780f1158525564bc895501ee25d2971c41125c544ce3259132a5c750542be8031072544d60b0845f022d42261f793e0a0bf037c82e4fad891e34fa76fcd651aa215746904ed580960e02725c0bb25c53806324948299c70114325864d19c53696024810899c70d5cab14c818c96193400e9134983b09ec10286dc969b19241708cd4961f031c5874ab18c9219345588b4d08da11cc5ab4b4d956219246d28b4c9563192c3248c1d169a11bc64081d31561307632586490c9a11b42398c1c965b338c6a68cd7165a56626efc4110725348e69185590ab6354a691cd230aae34626d2c46f16f1363e84d841a994f4b6c96c82649737417c9cf894f80220e1a48fc91f1e0207fc793491f840a082c76b48fd95ae2e6a476c20b040a3a9245cc50501ae0cfc0bb81ac904b22e441282011c01239e76a8ede916f176412048738062363a42dc0490eb30394083444b897212ec5db42b18caa1d62155c43308de112a0a9c153119108e66538dde83cb03bc98c41538556216c48f8fad02a60aac47e81e50471054e03380ed02a6239a0f2d2f51252029c04d8067003201a401484af095a21cc47681532ba238dc45b82b106f6115c0f28da684730aac7d688fd25ea24a434782390ee2207491b95c9129d08e6053809b004e006403482c3057e072c3118da505d63f9c15882f3116e548c08082392b9523f642d8067004e006408388fd02a611f40798e4b10e5247e23b891491cf216c077887291cb247c47384a911c9247e25684b3123d3eb6052809b252e36940d2494985c20b62155c2ab12913ba605480a500d64222770c69d2af52096102820d1bf50aae155858d1b6602a4015869d072e2092746c231045e37d26d2c2ef1b651b7e2f28fac8557029c04d89492ba6575c15582b3262d0aae44d95d30136029c155820b041a01ac033805d003201a401481dd2baa3b9c7768e8d1dd6369477081fb05960b141fa83530176155472a8ee90712059c13a86deabaf226c33095d30b1a1a74aeb8682abb306040778de4abaf573c03495d5058a0bb2aeac0a70136006401482ab03ba3b52ae9c58d1cc13b56102820d04163b52823c3f5208d574617c92f6ab9f01a47f355cd962e0acaae5c06700d235c46b6822d1ae5572603495c786320bb288fc13f031d0e361c6911f26c557162ca81d328c24232ae1c68d0ba212ec3fe5449a8224a9c3f4862328915706178824705d556fe34a94d78b2a535aadec06900d64672addc22105e24ecc13280d1010556b632595acab730e6469655b78d2a1122adac40d231156ce3f08ed99db218b42a2484b8baa212aa97c0c7018a34c28dfd1130b05307660e81d315392dce20584130b852c3e02a8ac9a37e1bc253fca7f16e607445644aabaa5e2aac58755ad84a6077aad4c62d0579569e3c387b8ab3304b44db4b4d8c9619346098a9703a62d32acbd12311a153ce2eb94f2ab27068428d558f836609b40f65585a2460162ab7c4ef085d558e1ee8380aa9b0ea4a8b8b7f87c6481252ec64b0c922dfc07b8a5caa7f148c975553581aa099aa94c1bf141554162e79504aa4f28ec0798a10aa3b11f44d8551781a60ea2596c45f08ba353a4e2cb2d138a2732a8ac221044e0782a88c64d1f5954261b1849f0795540e32694fb85ae0b6c0bc8c11023553d61858348a9e7075442554e5843a3f9aa6bc1d31095533e2f185528627104c18954cd877a129278bc64b276e0f9c2f192d69dbf3b7c10081ff1de93b7e76f82071e2d4956062820d24a95326062826b0131418e192826f20c54af635181568d5f130495e45038866196435784c308da140aa4ec143007a02f403885d92349496e021925a88cb214c2198464a61310dc9844d9f8826440237cd49d0df2367aa4ec1431b3d525613c81f0a90f18ec16b50878ab609e4843540587fa50129e8c0bb00ad439e306861108261b0a744c51701ae146a73bc64509721ff271cc6cd09121a026efcd7f1bbe04fc6f54d9f9b3e04f46ca46f982823a221a7c6f9069e2af2541cab51506075453b4909839e07445bf46f98df22acc2c78ab88df3164c2ca8c94869f32742c88ca2861b00ec1a74195841a016a0c8c03b00a900fe0bf806d1c6e065422b8e3921ce0c3419184ef0c9a39dc1158fdf0bc600fc41087c0807f02f401f80710df21cdc0c8815f121139de0ca84571c72439c73b94870f814e4e09781231cdd39de368817f032a115c28f83a309de02f4186819508ae38e487393d1007e048c191812f1d0239bc105833100ae39dc376816327254f468738e39032a115c186832309de39a4a4387c1040e4f42a43c195238701248e14e69825e048c73447c1825e1f029e8c0bd227e418c37c809327271cdc0c8532d83f60b348135303806e01c28a8c0e30229439e0bf830d00da38dc4b0507d95fa040274ccfd1240538ee07181349c731b440bf819508ae434428d4e3785ee055a6e3c7330e3645420cac4ef064602f46e3830d0252))))) (q (q (q (ReplayFast.packedGroup 6 0x35e41cd8d7c983b1564102827b02ba57c46b381731ad6030c60e55f184f605740918d6b02ee05d46b48d811aee01840f886dd0e86031486d90dfa1be35ca948c1231ad635d404f80b12be2031494855f588c60e2aaf8c1751aee09f40bb8d810d520ffc6b4806102ba026438390db0ef217ec2aa92db27b635c2948cfbd1ae523668328d83018635dc0598cb322ea35b41038d731aea469c6c292911af215c446c51a78166027c058856b236a0acc30892db05ea469a948c15d04fa0ff46b4928f00c241728bad0651b0642860de90a0a0cb030c05580a5196645d46c290652bea082c6b68d75037a4b64af882cd0aaa15d46bc863f1ad242c438a8fd90f221bb494580550882001c40483891afa0fd494850f7a1ee35a2afac0c300b61b9c38591f7a16235a2832c0c31aee05746b9820d23ee41928bac0c322ea35a2af9c30d1ad943060618325041a430418155f1816215f496555d7848a0aba8bad1752bae35e41fe9382abaf45d49c183f3072a35f29c1c0e300c2057482e517584fa0c5c6bb45f580a2054c05b9293051a0a0c6b88d6f1ae6018c0db9175018a17d49c1558584f608141f5840f080610242fd8d811afa35ec0638579098e1072a84c5572b0a0e2a966c0c70e014a8624f92a12a113f360e18d71037a35b401480232bae15f47e692cd1af1575e0e18d71037a35b401880290046377c6bc846308be36046bf84131f961af40be95d72286520c06d55ef8afa377aaf6c1532bd257ae8148d76abd309bc13e8d731b0a0364203911283df08142ad81eea11342243d38714abcf4b64a1e8d6cabcb035489b55e38012044a8bac1530ab615646bc91751b094d8613482811ade06dc388c1f30e224d828fbc77723ed3f362b58d83017200ec10580570dce1bbc7e687651ae65786135822d05413f3606c8d7d1f9a0fbc1f98d790afa36127e6c0d51ad603646be80b90e161e1c2aa80632bc235e440480111f9a024c13a8d7705a2359c09181129f9b3f343ed8d6702c60b446bb55e181aa35ac06c8d7d007647bc37887a7282e577e1cb8d7eabaf03646be95dd017203546b595d71ade0284af08d792bbe07eaaf0c0d51ad6048c0b0806301b235f405c881708c606446c086e70dd61f6ca7582771aee465c6c255df8062028c1c955dd87da0fbcaedcd7b21d635e2aebc12304e64742aeac0b91afa4a7c1cd839d1ad635fc6c1812f0329463e0be86bd0b7e463aae9d0291add57466b895cb848a0ab2ab1c16304de1f6aa75c06304ea41ca20fc08d012a0fbc1f683f107e635e46bd8d811b0a01ac8758313083e35ca88ec26d04e635cc88e8d70a907101c35e850509d550f60ff94139aea0b2c6b7528ba25e4a2a9f0c2cb1acd4ea66b98207019a09c496d82a1045a35c298dc03b23dd4bbe1988d74a59b3f2ca755279868635d28f7c0c700ad467e066841c83fb08b40fe50fd8fde35bc06687ff20e21f3c1fe83d50aaa4b6c9658d71051a4b346bb90e182da416e6b38767859635d21eac8090ece0f52814c2c51ae9407e38390ef0f32004c1d94cb180c64ea23f7c0cd04f60804a02476387ae50f22fac0890ab2080c83687470ef217d42d38cb11af517d617d85590406054c136919f0bea0ff41f983ff1af235f46c080510ec606dc6b88289225235ac81481f08ec71564101826d03da1d1c3f78599203e20f43c187410ec60a8c19490298e8e41343f786e70b32065409785ec9f1301846b44c1d8ab215cc60e4cb18406057404a8f89082e40a494f8cb11ad540a620480510ab2080c13692931ae241b43a387790bee16941eb949e9f1302546be85971af23e24814504182d235a2814c35d08123ed41e583cd0b4a106c8cf87cf0f493e266be85971af2156404a826d196635a40b58d81093e43ac94381f10a621d1c62187a7079a416a721cf8f1579182e1638d748ae700040059040883f1554028857d0ad235bc6c1826d0406054c20f91291afa15e42b98d7a8af301941f686dc8ae705dc65985790ae6046c0749286883f15a46c1857d1ade080c13685550516182c3018d7100c606dc83690ef0e8e1e9c0bb840f09d613bc2868d7d07da107c6bd83cd293d15e61aa857d1ade15a46c1805102a60c4c6b982031ace15e45e785a50b7e43822bcc57d1ade01442b48d8302a60c4c6b9826d0ae615e465983d71afa03347c48d7702da390a7c4c1770d7a18fc24f90289c8701ac02883131ae615a46c1857d1ade080c1cb8357196632d47218bcf0b7e0bb2721c57306ae0dbc94380e9093e110a65acd6725464112658c15f1ad11d9e6b4816902ce1bf66bb82d11acd0f561a98d7b000e00341a885971b0609c406683ef0e0e422c37e87a70ef21d441e6841d07aa17dc2fc85550aba35bc3b38d811bae127c8f58d6d036a20b696d8d708ecf033413886a91aee0a349658701040e35b21eac4b306a632c465a85d107a9165e3b38597041a504a2cbc20d0ece155c13880cd07de32c465a82a1105a0e243c790710fda1f3c3d185970b3247bc2fd8f8920b610742599321104620d43f8925120e60bfc263901e905b09c406687670542155c1f7800d1c860e2c3c790710fda1f3c3d190730b3217ec7c4905b083a0bfc26384b31059390e0068271019a1d9c150855707de32c472187a30ffe41cc82d841d0bf63e2425984c50cb20bfc83a4e43800e) (ReplayFast.packedGroup 6 0x103c6bd8d8500ca1de46b78399038635c413b81bd1ada36040638d83041600ec7e686fd82de05c437e477983620e643bc8d829f7305947dc47798ab209ec10281ed0e8e1e9c3bc9584a2eb168c1a78d82a26b5484a96471184f6118c2ae8710a1830fcc1fe83f91afa35e46bd806b103d1dce14280b70566104c9a243038d4e35ac0b080b9013635cc14781170246036c6ba82c51aee57a419290c10606360c3b9856b0dd64b2caf950df84ea35c2004c16d0dd6031ca758d710dce1e1c00480110fb609e46b792db0aaa15f44048d78905b05b406381230e2a437c37386eb0f0e1c2c0898009002242b46c292e31af20fbc40494eb0aaa20b286fc0c700a91c560b680c70002001c001803b022635b438a870f25b21e442aa88091af215f46c290ad87e609f4839508fa08235da844c1170235421e100864e9dc703a47715085850a4212837c2cb254541560619035825e01527decfbd02e205946bb8d6b25de46ba7dec0c707fa09dc03180990fb61c1c7ec86e70f223ef481a855d1ade4b646b6803b00ae579c6b38463129e227281ac06304ee0ff47de80c7211640fc38387910f1657d46b395e720fe35ba7dec0c70e0e1e4408b85550f1657d46b3811b01d250f463a93ef1ad93ede14082af04560acc205874b1af6440c3c486e11f6e35c413b85a704293ede2058d7b22061e4437880c7048a35b401d830700ae35dca1e827d1ace05b47f54f9584ee3e523a5c5550e9635bc14082b3055e0bd465385e30b460b7c6ba474b8aaa0fbc06381170aba361420982850c223edc8cb85a50d4e35dc26991191ae206dc3a58d6889a709e40268d6702da35d49d2886b1ad60c8c09183030ee6436c38795e3013107c6031822d206907a69cf8386822f07c46be80c709a635e408b8d6f03d20fc46c090df183b081444fc3991b0507a67c4889f1ad607c46be80c703d2045c6b7815d183a360c10290df0dba360413c8d77234e016c37887a71f89307626988d9873235e244fc1f11afa031c0f481171ade05740b981751ace35a49478d7700c209e436e905d040235d460e8d73274a36120f4c89f022e35bc13c81e91aee469c46c8fbc913f134c6bc81171ade41bc6bf95f70732360c102889f00024152837c4d3105f0e5c6bc44d383e235f408b8d6f07de20bc6b3817902f605cc6bb8d811ad609e406584d308b635fc837855b252141be9ac82052521134e08b8d6f105e359c0bc8d7704f205746b4806103e235f40b98d6b019605ec6c083ef01321f34839907109ee02cc05884d307164afc35385550c2a3612417c1f11afa0fbc08b8d6f02ba20bc6b580cb20de118c6c0817d1aee35a4947827900c2048c82e506f83e235f44178d6b102f0fbc0658816905f07c46be83ef022e35bc0bb81751ad236046bb80c708c620ba832c0cb2112049489a41f183e2413e1d18d8283e3045c6b7820520ca030c6b5817302ea359c6b48d7703e2413c8568fd9000a1bb402c41f1822e35bc0f89065018635ac0b98d6702ee36040ba8d7720de45d46bc506f840a156c2319087002641ba832c1f1022e35bc102815d072a35e42ad908f04f235dc8d388d920c9469e0ba81791ad6048c6b3489f822e35bc10290df1b02016c37386eb0e164adc6bb81791ace35a422e928f113d4156afb815d1f1241520f8c1171ade081404690df1b020fec6bc81f10dce016c8bac39b2bed437e08b8d6f02ba05ec0be81771ace469c6bb41f1a09a025c08b8d6f21be15540f850df811a045c6b7815d22ea35dc86f8d8102f605dc6b391a7a7d235aa8bac17d1b02437e1fb90eb1af541960ae817902fa359c94793bb1b01413e0b98d67209e35a27dec17502f235ac8fb8d66822f1d9c08b470d8ae207ea08bc70d1b0a359c60e81171f7923667ec86ed00b51c366b380b111b257eca0a8d79024635ac6ba817702ea4a3c6c08d770e1a227246cc8d9022e359a7e6c3f10e011c3638687150dc21e447e681b1037a070c6b68d71042208ac11692c11ae53f360fd94150aaa35e41fd95f49f7b35ac0ba8d7702ee36046b488d92bf6361482783ff04fa1c4c9c18777018a437a46ccd6b02ea070c1764117822e030c09188d91b0a57ec0de81c31ada35c401d80530dce1bbc38587651f7a35dc83293e7234d3ef60ae8fcd251e045246cc12311b200ec6b6831722e9236660e8117018643da08bd05b0162045c60e81231b0a35acafc8177037a4b2c9478d81282a15546bc889d08c60fec38a879107151c161fe8d84822f0574058811725964b6c6b695f91ae2081ca1e8d8500c609dc6b98d672c0247346be95dd018e4a3c82e41179f7a360c0ae85550ad615c46c28d7907fa045c6b3817902f605cc6bb8d691b0235ac13e86a900c2030c38241179f7a360c2b58d850ae235e41fe81171b0205f40bb88d8ac0335d41038d7306860cc446cc8d91ad5045e6bc84630aaa057408b55ff8e2a1e44afa55fd84fa57aa7dec09f016208346ba8d7305960b146b390651f7a35aaafdc0b103f615ac6c194151af215540ae95fb1b020fec3b38d6708c6045eafa8fdb022d57ee0bd817d02ee359c8328d6aabf335b41058207234f360c8d38d72983b3074afbcd7f254604bc0b98d6a983b3074948c3a51b0530769488d6b02e64a8c60e8d74a52304bc6ba8d7f183b57c460e8d6f25224f82af8c3fd07e6)) (q (ReplayFast.packedGroup 6 0x1ddc7ec889d1b02104c18286a71f9a13b22fad2a50b0218f407542cf880635f210bc1231ad508460458d67002a037410883eb081e10242018d811af635f40b78065018e41ec22e95de8423022c1678fd90dda17d46b782111ae60fe40628195113d0846016811704220a0410b45f5859e3f643768713207e00542bf85f51ae6023410845f5802a30742bbc57700ad15fe10090870aef00140f542cf8116359c167856d82ce35a2167c56d1aee022c6b3801501ba00bc010811307261554951812307360e7c6b58d751afa360c063841f059e0b146b7456d8116359c06e816d02260fe61cb92a2871b226438042cf840a15cc36e42118116359c00a80dd005e0b3c1428281050609fc6c28d6f1aee35c40b68063042241cc0638d7d07360e746c185591ef240fc38992a323d90b3e0458d67002a03740108027022e02dc05c80d51ad6048c0b0811320ba3f6400086ed00a9085e8608d850afa07ea108c74122f63de20f6c7210eee1d4438e8741036e08440f5829b22b5022e017838d1b0a07b41fc808b071a36141478d6f042e0a2c6b882851ae6080481c421781160e346c2828f1ade35a41458d71036e0a146b980c5059e02d4030801501ba00bc39f87410dc21c6c839821702720fd42d2856c83db022c1c68d85051e35bc1458d71036e0a146b980c5052235dc05a8d6901d20054659855521b2159c6bc8d83040615dc3a281ec871b022c1c68d73050609fc176456d89220f2c6bd438da82608041c683f307fa35f41d9c3951af10e3606282cf1ad2018400a808b016a00bc1c68d790aba1b721c6c3930aaa1b72167c08b016a02846b480e9002a00bc0108027011202540b5815f02d236046b58d771f964acc1468d851ae635bc10082cf280a35e2167c117196617d46c1856d0725022e045860b1aed022e6b480dd01160b3c829838d082610343cb8d80871b0b3c829808b030e35a40b482fb0ece35bc03080e9002a00b408b8cb3071a155486c85671af2360c10285771ae24df41d985a50b7e36046bd83fb0926407a2bbc169002a037401781b7196241b409c83f50e7e12446bd86e10796169410b43b3a6fa16f42df863f094e1ada1c6c2cf20a6022c0c38d6902d21d9c6b780e901ba00bc1c685fd076635ec2bf8fcf092204e21d9c02f011617f46ef8d79030e35a4030801502d21d9c6b780e9071a1c1c3cc82cf21b60bec016835307664df430b8d710d4e4f6a1d9c117196616941d984910d6e18fc2de85768d6f1adc27645fd8116061c6b487671ade00bc074838d059e414c06e8d810bfa1e5e9b18d7a8bfb35a49e6857f8b4a16fc2bbc9b51ae10e361c68d8107f60fe66ef8d78871b32cc6ef8d79071a0fd46bd42cf8116061c6b4816900c203a400a8cb301320b3c1f783ed1af235ec86c90ea859f03a404586ed1ad205a403080150ece35bc0c38099004e008408b83eb016e0b3c6c0874305f600b46598d7d225635cc10095d51af20fd46bd838d0aaa41b46b885bf26f90e3630886150b761adc31f42cf87e20fec6be8d7901b257546b941878042009c08b80b9018e02dc2038d7c811735a40b482fb0ece35bc00a80dd0042009c01681171b0a022c05c80c7016e35f42018405080235e46c08d7b0aba1aa4249818710021e5c2fe88330b4a4df46b84187818e35f42028d81080235ec249808d20a61f3409a84d1027613bc0c38fdd1ad5022e6c2808b1ad2018400a81690ece35bc1c6908b0f9e40fc1678d8107f215742ac889f1af10fe635482fb0ece35bc00a802d0bfa16949be8f791ae10b3e1c6802f234235e46ba87671ade15746b48061002a05a4845903f05f603a400d802d19660b3c7bc81f30c7e35c40d9937d1ada14aca8a438d87fa0fe4aed408b8cce0bec074802d196618fc298808a85a715dc2bf863e812335f494f80d91ad635cc0918194802b0b4c6c2838d1af2024400a809701ba045c6598fdb0aaa17fc30082e301d211046b384ed1b0257fc44e4fdb802a09a4391c02d03f50b4e13e82d31aed0e3600a95eb002a00bc13e95ef1b090b4e81480148123005404895fd1b0904661c68118812303740488411082610346bc8d811af60b4c6b38463113a0e367ed88d085a7005465980e905a60b446bb941f21bd02461348015005a32cc04881fb05c715d490a4091805e005413480dd005a045c07484411ace0f2c6b48d7b012215542be8d7905c60e348bc8d8085c74dec7fb82ec8123185c18c808ba6fa0bb200ac08b04d203740178021004e045c6b7827b04f209b41398d851aee35cc6b8911d1afa005495980b71ad60b8c6b4809127c635b494286130c2200ec0ff8d810d7213dc39180e90882359c1e581231af643a491a93628e47155404b808b196618fc86c8d7923fe4dd46bd83cd24ed02466b782731ae209e46bb801504f6361408b80911b021af48c7844109d902466b782731ae209ec6c285bf1af6169413c8d771ad209b46b98027002a00849598d6b012e037424993630e3a1c8c37587990766001c1a98d79072e41546bf40159ade09ec6c2840d1af610446bc8353082636041398d7104da35cc13c8d77012e024406e82e31ad2124c9b1871d0e461e641d985a527c635b40d9803b0029447613d8d85022e101c88e51af82e20b1c6bb51a782d635a27e6c441250d1de608d8d6684ef00c41c990eb1bbe) (q (ReplayFast.packedGroup 6 0x360c96d8d71022e07b46c28281269e07bc6bc8fbd0e9636020f6c281269e02a402791b50ee60acc17a8ca70bbe18320c3c153030e15542bd81ed1ade15fc96c873f1ada00ec0f78d790aae361402b840d08261b9c6bd8d810f0e23446ba846327c107be140860b059d07b60c38153022e15642ad8d851af20a141304187830e013c6b78205112235d40c39439015a430a0c3c153002a32cc0c38205041635bc6b68d75037a0b34945418783de36140a9811703da061c6b741ed842e07bc6c28153022e444c1f583911af20fe46be8401080a57b46bd8d8106a64a0c3c690db00ca0a0437e878b018607b46b582d103e642721fcc153002a32cc06383f91ada06f4333928a842f054c08b82171ade15fc14092d91ada1cfc1fc8d79103e182c6be473f8ece07b22bcd02703f50fe601d83eb23fe015c6bd86e708161e1c6c095f520b5085e0f78d8502a6045c0c3c27b042e446405b8d71030e41b482686e707f235e41fe935887f3016c0c983f8842f09ec0a98117016a0fac10b93591af2207c20784091afa36046bd91a70af1085e0c981ec83df054c08b80eb050a35f405b80c707d610442068d791af6440c3c7903f042e15ec8ff803b1ada4b640f78d6e8af708141058d6f25b235b210bc11702a603ac6be840d1af610446bc91030f221bc43c7903f07d6031c14281ef1ade15ec39f876700aa359c6ba8fbf042d1cfe00a8cb300761cfa3a2c3371ad51cfe6b68723837a4a2a390d1711aed1c4e6b98d6d0e2309fcaeb41e98cce1602092c2af04563e52006c3ef02c2049422f81e9001a2e6a0f4c12503d11c368668d8083d3058422f81e88d6f35e46b7826d018e0fac3f78d85081a104c6bd8d8100ca469c2bbd08b0fb640fc373857683e336142098d81018e0fac0de81c31ada35c413586fd03e1185e6b980c5082210246c28d7b03f606f40e18d6d1ae2082494e460b8bfa36041f880c725b235b401d82771b06082c02b86f10f4e107427995de84ef09dc38645fd881e46022bfc1170afe444a2fac20f20520bb22bfc0d51ad60364282cd7d079735d416582c51ace20b46bb434584da0c0e37587410afd0c066b3816d19690846231877883e735dc19190dc83db07b46b38153018a35cc0638d7d022e061c40f8d79018635ac05c81f3238a06b46c08463109a3e6a0f9c0c51ae6030c93c8d6a83db030c6b580c51ae6031c6be8117254649e483c41e787424a8a0c3c187032700548444187818635ac0628d73018e35f408b8d671aea0d0c0c390792545061e0628d73050235bc10282851b0a156413f8d7120da413437387431fb20224089800300b104e60b292ba81d7036484240919ad6048c07580911ae6023404b804f1ade35d4056809d196647446b682af04aa0d12075c139022e03ac142912a827301ac0a98d7b1b060fd41ce8d788123013c04840eb9ad635cc0758123011a02541f58117016e203c6b781391aee0c94181818709de141485281931afe000c39a86eb20a9061e1f5811709d504e66b583eb022e03ac35e84eb022e3e6a075c28f0123203c6b74015802a35a2045c1e71ef1005601380eb1ae604e40108117018a0c0405b80911ade022c1088d791ace00541f781ec802b01840488d6f0116359c0b380eb1ae603140f98555002a080436e40eb81d636140458d6702ce01841088d79002a03740108027022e0a140c38301016e035406c8d6b1afa048c1f7905c860303ac6c2808b1ace059c03082111af200541f5840d08261c1c6bd8d810f220d4c231838683e735cc09c80911ade08446bc808b1ace0084013811703e635cc1808d77018a03ac6c2808b1ace059c03082111af2005406e907b08c60c168cb8d80860304e406280911ade0c041088d790116359c0108027022e07ce1f583ef016e07b694f880f1ad504e606280eb1b0a02446b7808b1ace059c1088d79002a03740178117016a0a441458d771ae207b4182813907f60fd42488d811af60f2c30384ec81d703ac6b980c503e503ae07580b5042235e40488d6f0aba022c6b3816701ba045c13f8d71036e4d84388845f20fe07cc6c08d7f0e7e031c38d8d7d278e04e20f9c2111af20ff40458d6702ce005403087070f22422c81f80911ade15740f940eb842235e41fe80911ade15740458d6702ce018400a80eb21161c1c81f879103e7468c0f940eb842235e40458d6701ba008401381170172031c05b8d7d080a10046c091fb1af50246016809101d603149ec8d7281d703ac2fa8287051a0a046b88d77060a35ca2fac0910e4503ae1088d790116359c0108027022e0fac1fe83fb07de36146c08d7d051e4e4489580b701d611041819130812340a404845758d7a44c2048c08b254a024406380c51afa35cc14091cd05b20d0c0618d6a812302446c1856b042235e46c283fd0116359c0b38061002a037483d845f074a35fa180c2111af2022c6b3806102ce037400a907b08be35fc2318d8121161ddc37f871b0eea0c040998d6b064604ec8a24305842235e40458d6700c2059c06e801520f6117c6bf84631b02422c3bb86ff0e3646b48ad813b0eea0c8c8a28d6a812335dc1088d790116359c0108027022e16342fa828f030e0c141f583ef016e4a7c0488d6b0dce1c2c8584305811608442c685f5051e061c2ba8d6702ce01846bc801501ba045c659908b0132) (ReplayFast.packedGroup 6 0xa2c6c281e70aaa15ca0f3c0a71af200946b78399127a15646c141b7824a022c0128d6f040203148dc4187811600941a28d6e824b04940db8d7c824b061c6c0808b004a35bc13680c50402064c09283011aee029c6bc805107e60fb46c28d7b00d63f2a0dbc0a70765061e04580251ade09b40628201032604941808d77014e35e4028811707e20ffc1fb8d7d1b0a35ec1489060824b20bc053c015022e029c04a81248223005408b81110ef1029e0128d6f014e35f40c3808b040209b40629358824b046c09241878ab6413a092c0a71afa022c0128d6f04da080406281171ace35d40928555030e3614203935907f63604048850d036e1c8410094950e8641347ec86e726aa000c84341b7814e35f422f8d7f117205648a34187811600946b7826d04020314a024125811600946b7826d040203140928d850aba0ff449e86dc824b029c6be808b004a35bc1368201018a413c2ad90571af64e046b8906d209a1b9c0f3805a814f0e0c04580251ade09b410080c5022e1fbc35b83ef1b0a4d642aa80a71ae201a414580b7009a359c092883f0aed04960b681871aed029e0128d6f0116080413683ef018a4d642aa87ef1b0a00540538d77024a061c6b38d6902d61c320c3c16f060904960128d6f036e018c1f7808b04da08040629050814f00946b781b700c60fbc045826d040203148209050804b00941478d85011607b46be82871ae2018c1468d7704d2029c06281ef1ada061c1f980c5024a06f40278015006a00cc1b581e2830f022c10681871b0507b6012808b03da09a41438d71051a35dc062811703e207cc373875f00b63e5c1518d751ad60c8c83c906e83e7018c06290410fb507c61478d8507fa0eca0f7c03b040e015c37787652bc1061e10390a11ad904968708700804b013c08b80251afa41846bd8187024a35e20f6c20d209d061e0128d7d009e045c20180b702a60e746c14125804a35f40278117024a360420280b702a6413a092c0251afa013c827808b022e054c05b84071b0a155c13891a720ad0096027808b0526045c0128d8302a6083405b81250c2e35e42cb8d85082610346c08d7b0dfa416c231811911a2000c3c886f123dd04966c18125072235e2092c55507d6022c10680c5022e165c6c28413081a18046c08d7b22061e3c83887650f46467c7e284ef1ad606b41919255054a35c41158ff6804b022c08b8cb3024a35e41f781870aaa15ac2b785651b0a09c40f681ef040e35b46ba90fd058a0b2c2fd85f71aee359c2d286a90c7e05b46c08feb1af6102c24f802483df03148f78035000e00ec4048d6d0f1e15440de8765224a07820f6c6e70f0e0f520c3c08b0526045c9658d6d0076081c8f786ef0eca4ea40fd81f1269d04962b88276811735cc0c38d8303de07cc6be808b1ade0a042b8860a811707cc6be8d7303de014408b812501160fcc1f68d851af60a1403580b6811709841088d7104e6018c0f98d7d018e35cc0f6808a84c335d46b991ab211d04961088d71036e09cc6ba81f31afa031c6b981ef016a0fac2078409082236046bd8d85024a46bc0b78d66824b018c84587510249084610881ff0e2508460f98d7d018e35cc0f7805103da045c6ba8261223208441f5840f081210446b68d811af636140d9806526f209ec81f830b21dd09866ba81f31afa031c6b981ef00a207b40c38d83022e35c4031827320da1d0481f82cf04c202dc1f5840f21163604185d1af26be359a130cd7100d6224c1308d7a859f35c403180c7050a0a0c6c28d77211e42b2130c5630ad2172c6c285a7112908463888d7283e707cc6b941ef830e413c1088d7903da045c6be82611af60f2c6b880692232444c6b7830b009a359c0f78feb04f20b3a0f7c16102da07ba1e5c3cb041e26221e5c2611af635e46be83cb212e35ba1e5c1ed22061e2437081b704e63fac8938d85211e3e5414190d684c335e46be83ef018e084408b806b222635bc130830b1ae20acc89382831b0a35dc84783ca8617045c435911884c3084408b806b222635bc6bc83ef018e07b41308d85050a02dc1fc8d7111121a9c18584d31aed0fe61f780c71aea0cc46bb908f29d61d047bc426187de031c13d826103fe35b46ba8343066235ac6bb81630e2235c41e5d4eb0e8241fa167d2ef1aed09860639404842f0f2c6b54211816a08441578217049209546b88d6d03fe17d46b74217816a0acc6598216842307b46bc8cb303e635f410891b5224e10346bd91030f221bc48f7803b1ada095410b421187d635e40f681f31afa031c36b8ddb016a32cc6c293771ade08446bd840b1b023ef46b8936d0566085e19e8d7484230fac6bc81ed03e635f40638ddb0dae36149bb8d6f030e360c1d58fb7082907ce0c3904e83df1d146bb41ed83de449c6c281ed1ade15740f98d7883df07b46b781871b0607bc8da8d850aba23620f7c1871b0607bc46c41f3830e227a0f7c18703da35bc8278d7d018e08ac2aa8d83002a045c2ae83ef0e9636146c081ef22ea07cc6b89381048a35ec6b681ff0076015c3738787042223420f9cd81018e018c13981b725de35dca4781710c1a422c2d2916283df35f411581871b0614f40eb85511ad9075e0ff81b3007647bc0eb873b0ddd07b62aa81871b060a0496c92db03da35f48e682af05ea09942f19175074e40520f6c555030e)))) (q (q (ReplayFast.packedGroup 6 0x480232dc6510cb5230e2e7949089c31384a6f48b9a7623e8a44fc0cf240922760239012817b02f488f489982ce454244ac22f2605224e14585bf2431224631d82da909b122441fc6cd0a2d20ce07f80fd0a6520be25e93b4905b130c934481f8dbe042a3ebc7d72755203e32a8479096251048044801a3020ea23f7d2db05c91f3e9f894fd21511f36294938f221e16023ccc1f703911e5e24484588f1f1f8429085408f17122408d80e501d211620f6c6d105ee46a40f64779a65619aa3bbc5e52a211dd617c877380fe055a3b3c0f125c11d7e320943e8ebb179491747518c96230a04bc407012d0aae25c80f127f60aaa3a5c4b7127d1d1e2cd8e608e8b328c2f58ca8848701bc25d8f9f04851d0e0e781d116f91d0617995a08e7f301423e89ba8e7717242e18723851618522cbc59712f2362a390c0a301420b8c30a471781aa06b238ac22703911c4e16c82db051a15e2388ceb102463972344c4890d111c3632292388e0b17749b246fd8c8242421a4c34925e11b7627e95448daf074c2a146b78d960bbca7a45438c8e202c34b87e50ee256a42a146258962191ca3a4617814e160a305c473275518260b0818e825704ac8c845fd8252241a182c3050a763ff49ad45f58cc6136c30486be86931b2c1a5834906261b022cbc06d12f2394c1198e628aff02848d9457b87f613d422d83872b4e120a046c7890dd20e1c04680548aef10041e1457381664b12020c157008205522b7c047008605622b6c065208d06ae04d80a5035515a636d86250a8115968768cad05c9158e06785058082020a269cc3b1925107e2ee9280861b074c18682c287f30fe410381ff1d5d0fe675382011d490786016801b03c10fde3ae854287d7177c11082f104c90d961b283c887ab18947d243cb830245f21d9c18126a50d1617c8154861b4c4c2a241318ce204c438b881a861730f424b8c64860b00bc00f810086030c0407880f3141d0c0651c80ef16a90b3e1678a2f01de2d2a167c0f101e6281a152d3d5054a11f423f8bf8859b01ac20592ac811f023c6db8da9045a36c2152d3d5188e4f5423d8c0285472f542ea8c6a854313046224277986a130c630426198ca563463c4217990e13046524211a60a049c0968dd083fb18ec16c41f397ae17120f8ce85023e38ba0f6c6d105ee48fa0f5c04f0e45079e9c98ac2836f08ec8a682bc836705f427541938bbe08842e44187877a46f2092c5dd0bca042a08bc2f3204504462f28b66814f18e416b409785224ac204ac14320c5024617b834c811f023c79982311de9023e119822f1dc9009606591c8802b0114a49400b8c1a185420685c88013000c0688247255500161ee92d6800700140478d6f2bd6009406c8d7d011e35bc00a81931ace002c6b581230006025c04980b904fa1c546c280530dce0024997408f9aea064c6b3800b1ad6048c01280b9011e35b401d801521ed023e00182791aee09b46b9833104e6574200ac003002a35bc136827904e607fc6b98d771ae235b46ba83312b9500560058d6b0006009404d8117205235dc13795e90a0a35ca005c02501aa00166b9800304de35dc13695d28007000c0058d79012a064c6b380250172028c0028d6f002a0fcc1f68d851af60d7404780d51ad6048c82282052326360a047c003000a35bc00a8417004a027420f80da802b064c6b380251afa4a7c06c8d6b101e35ca002c0950326359c01280b9000a35b400a8d7d253e03646b58d7302464a3c0c34015801635e41f883f31b0236142be85fc800b0094050800b1af200140de819303f615f46c295f1254625c2005c1931ace00941f783fd07f635f494f8d8501223602002c1bd004a02840fd80051ae608346c193730ad61c146bc4005804a028408b80d9218235f46c283ef0afa35e2001c0031ade40a40534003800600146b681b3239e00146b6803b000606da002c003004a027400a808f00161b9c00287470e821e44088806300ca35c4a948d7a822300940c98d67024635ac94f92a3017241cc08883971af246348f74005800600940c98d67011e048c6b5929f00161b9c0f5800523dd002e0c98d670006009405c904d001615b43ed400b801607aa047c0030326359c047856d0006009405c87db0dce016a047c1931ace009405c808f2089000e0c98d67004a02e4100820503fe35cc6c18d6d01aa35ac09181610005029e6bb80a71ade3e2409241b7804a02e402b41878226410c1864125824a009405c8d7d253e03646b587751ae504960c98d6702da009405c809d0136005465981251ae635d416687231ada00ec1038700824b009406a8216814f064c6b38d7702da009405c80a72732474410282011ada360c6b98003824a1f6c82e86e700060152092c06327be35c2053c1931ace35dc0b680250172048c6b580d51ae608042bb80010016473c843408b8aaa0e2a012c0a71af20494012840f234e3602012c125014e35e402880251ade022c08b81931ace05b40b781611aee36046b592931ae2061c9518fe90a1245da0c3c0a71af2022c0128d6f040204940c98d6702da35dc08b8051252635c413680c5030e1b9c377904d0eca41b415081fd0aaa08ac6b6902d0725061e04580251ade0804062805a824b06dc6b88069024a029c6bc8051011600946b7826d0402031408b818720e601946bd8409016e) (ReplayFast.packedGroup 6 0x3b6c1038f1280130024469909f1d7a21aa6f4d5ab1c1121ae6f48897040221ac75c4de99bd2215c44b80ad009e3ad476e909d040e3c526f4c857112e02b46f48ebd213a3ae410082071cf93af6011801703c6234c75e80089bd3234c42b800900463ee478c8de89f7321ac42b8897009e04bc1fc4f19a4063af62d082e09c8339040938ebc9d73215c44b804f1d72049c77881ff1e293ae6027804d1cb739540ff8e5a9b4f369c09385969d5b38e4244863b08b1386602788ed91da3ab40ff8eb891a7225c056809d009e0acc473938b00120274057805105c23ee433083a91296234a708c1ff1e3137a602689ec9ba3168c47349178d1e502a487c4730fad242e291830c92070be403f85e504cd237e17c85e32911234e1b8842e917f1b24a8547dd8baa148c7ea40098012215a318c5d50df9043e237922c801337a446980ab00a201340108017021e11140838211272a1f7483c85090012232c48b80f31ba238442318e188013013400b8021088a041c10893950a1211ac027863101e651dc6fe84b7001118c6026801700421114083939502fe013c45f82d51f220bec84a410f8c6237a44a288d3009a240c46f81e7090e043a46fc04d02fe013c16a82fb06de534c1ba865b1f7a11dc487890b11bd3ef691588d29207013c0268021002e041c4818211272a1944235817f201220743c1922105a93eee22b8b089e073c0c77c4fb9891a06e27dbc1e316193c0e2ae8f029f4b14c42ff947c92f706744bd4fa39c623e7e11382ea96df01245b7431186220d227cacee70cfe3bc24dac9b5057e18a431792589f1314bc0de85529e970f3c4034a7f955629fa799c69d02a932b62648cac9b33017c0328d9898cf127c2058c669dcb11bc6164b2b96560a6c5d645fb87e609c42fd4ed385e20b92757c29b165101d61f683cf0832426c03a4e8d88be11747a54e8781963ee271fc6c9280d38d631f8e31888210fc0194a29943228a450d8a1d158504660b3811894e72e945398baa9c3b0fcc20e411988be0462709c51f02ee145a04bc6c91d16146c04b85169c1f1a8c34d85cd06325524a8c86c09c0f064c206921e9c0b010c0f14df78966544a6eecf8f191e316c2368c2a9ae331fc62584c3193d2b4622b81048e1f1c3c0af81671c7d1c3e7438e30843f177c29c821f0b8913160938ed288370bc411091608717191c25c80f727590ce6a348c88860735c451384b517bd0916206944e845301a4a0040098452386470a8245001109e603090fa848b0e5c1228e0701aa031c1f88cd51c2e13cc20c8ea50f461e7c6fb86eb06060e2c9ba89510002000c3ed912104a61cf413c827b276e383c70e8339236d0e2e10283991c350c0e0b58ddc848b031c136824506061e8a122c3f10835002670a83f11c22031c12280091c0e09b471a870e8013031c1f880d515a2106427784c5071641c400492b723c6383a004c06300be002470244c589de035423184c5097e3744863817323ca03740d38e0f1bba04ec13c806120952b463d187a10f3e41c43ca838b08c6374486380271bba01840b587db04d209ecaf28e1d081a4aa4709438b8716156c387c3a51c35091606383f11c2e116c2798fbb08324dd43d1820120e21bac70392bf11a2015470e8e1304220a14035840d2bc908a670c8e1507e2379ca1a80cb08321e8c3d0870f0f2a1bd4568826904e609b413d8e051c0e38747468e1104523a946fb4229837e091411488930b4a384c1a983b09d4b00ec0ff93749d1b09ec70e84111bba09cc702806904f2383c1368e0704d2379c74691c701a2476c0014e8d9bce42c46e84e8988ba2262568ce15286a38641f88de7019610643cf81650fb601846ee4a85a19a0b7253cca79150a07440e98ad09d0b52e425c84b71451398e18089611ca703dc4c545b78c7a16dc2534e2f87e6515a6edce8d000536de36083130d8536c601c80c30252014a6cfc2ad1e81362e031826b20e51d163a28cae98c3318488d88d09b0b088442043f78bae0a6c0e883f69b074f5c1f44ae78bae1754573407b8d3a17fca03842b00f602da6c0c65709823f4a6bfc6432a0901ee03d86a326a106ee32081ba91eb0cb485d877d0c4623d26bec62d0abd35ee32985930cd935e62ce939a9aef30942e88bba8cef1f543be818b201e19dc2804d75881a0f0a6b9c5d1168507060e081e2934700bc00f8108930f481c99b42cf859e268c07b898693573a240d2851a931b0ca43be877f0ed22054919496392c6549c07880ef16ad258e4d5896301ee26326b8c4b30976295a6b7cf93256935b66f7820d1bc935ae4e785cf13a909d613c82751e1935a64e48993031225826b3d277094132d652d8b7d183652fc64e4c7b987631ea05ec15f0179025e06b8096903f1c1440f45fd82be17f2659c17d29050036065800c99631964a714cad895a4c22653c063299106560628194992705dc8e2423f8a7a08fa0a4c4b90291323610092b898c30fd48064c478da2564a61ec4ef061530d61259010983b03648db4c058d7a367a601c067222d2fe60e0925e973702ec9d14951806e4f4246bc40112a1222620688888243048446b48cf827a233a32dc6690cb52dfe366944a8beb1b242fa4563829a158a5b3c05f25f12c460698b7e9587191464649bb8c8e2c424dac645295125e62eb93fc920f175ca3548d9818a)) (q (ReplayFast.packedGroup 6 0x10cc07993ab10261eac22647d7a9ba3dea155c66905560d3a29fd34508264902278c4a90fad079607781e50a7e525a155c07b0b2a2a9458b807b0b2a2abc4b884730cd2054c5398f910316206c3ec8e2115520aac7cc8a9a855701ec2ca8aaf12e219a42398f8d24e5090eaba8b35188901ee334807b069d043e2ec824280f72c5c62589cf08ee199c32a810f14b613c43208153174a3e441558181103a306c3c1864d06520bec3f386c90bea3a2c36084bd09ba135c2ff8c6b18d2325c25784371f52548c5f385cd2a7201ec8ac47e7821e312c2788a5b139e327c1558c1b08ee121c7dc87e718d53ee633386168fcf2e945599237130a0bc458c82ad03be1d0c3f34fb788ee11bc4d24f9b897248ea234c667086218f478582dd0706043423445ed8cce17b230bc64d090e0dbc929892b15fa14c462145ed85060a1430b410f8cd2043c1a740978d92025a087c15309e2043c71885f5112e312c32a86671f463e6c4e7848718d6306c3378b7c821f312c58b8669193e195433389cf08ee3e4440887b5021e31ac21b84c90bda119c17d810d1291043e5d289cf08ee327c179954f05f617b425e93b52962306c5a0817f021d3e8e36487e30a36137443a4f9b89ae4c44745832110e913c62788c7e904307dc78544f1904213c46254f998c9a10e4a96837706de0da401992870a6231ca278c2f32a96553c64f82fb09e13e3625894ee904331fc4108ea9962e42ca410cb1714b62df45598ba50312273c0d4847f01de379c47a882104123aa264dc68b0d1a326a623c6670b063c2c1c886128ecf11f43b340918da206840484603896e1d7a0f6c1a1261a07b462346018c02180c05b4f198c024dbc20491f29e27098c7e88e049e23190c9754edb8bae517a3ebc4730fad051e0a3849a9d7b439c3604eb98b9a408a04bc0970d7d39f605180b3034938f60a093f29c1f199470747c18f823aac0938e3c97971b2c19b8bca9caf39941038e569c7f0a141a64e3588561f8a718c31f1c7d386632e80972989215617c88549ba344f412f46e3a70e1b8c3054dcb8346147a6e0c6550df936de03783f6801300247d14229801208a2188c009062133760048e3497eb002471840978012025a44ec00911392f2e0048db680f7002403d49878012261a419c009106507b600481ec869300241a442cd80120b32299c0090a652e3e0049060802b002400a4ae380124a2a505c009141503ae00480ea8a5b0024296494580125062189c009062524e60048b8e885700242154429801210a2497c009266d23fe00493429197002495748c580124a4a459c009256522be0049208912f00249144885801244a243ec0091f9502de00480b690eb00247cd4033801200ca437c0091f19219ea1993f690c70604196485f89ae11822dac3192a9216d480347d7897e1f5a3f1c0090d921f8a42ec75d0e0a08fa42bc5e51fc1188696e86212a4521562f2807f04c921462e082ea9087104c2754187801256f4295818706fa089c71a458b801238c45e5803288c31294a6085b923750fe6179815886b30b7c31f431b89ae1b24a5242df8012453a12ac00909ae4c3c04b81b989ae4a22080c31b0c0e1b02057c5df0d4902b610e807f06b2002417991650065027600491bb09460874718405186de0412027c0d5286d01360fb8ae2802f2fd408d4009802e002416f88b2807f10cc38640239eb23c8c2ae8f72802f005c44b40219fb24e1200bc1b910ae013c011801710aa00fc0ee80ad013a0abc4738021009a232c43a80f3015e23fa026c021009e008c00b81dd015a027415788e70b1a01344318867108653cc1ba886e809b02b404e82af00121b442304021809e008c00b81dd015a027415788e700420134057810700a22312057c00903421b4424380ab8746147a028c04f001206841fc86d1013a005c9088e7d0156021445785e126990136011801703ba0084431810110ce073c73e403f801202bc3688051009e013412a803f1fbe18cc31a864b10fa0b7417d833306620c3c1fc88e70b4602ac42e8f9910bd02ae027804d110a048c1008cdc807f002436880af04aa2154028804f009a008400b85cd0bc602ac1a1833104ae162c9088107090e147c1d194391c320d3c01f915d10a24e846e0458b90ea21bca6b8866815700243688255015511860d08307012102ae2f1804f11ce168c33380090156118212ac00905ea005c01191f5125d02be00486d1009e005c01182550b160bd435285e3015e3eda2c5c0ad013a013c00b8023055e07745864255809e013431982da815f479c0049389015e02b4028804f0bbe0954309891f0b16168a42ac85710aa22cc00489451272005c010813b0202013475c8dd11cfa372c1a181231bc13ae607788c49ba3005c00480210276040404e804f1ba2020c2f28fdf03fe333a6e8c009009e013475c8989060e0924a108dd09d73002417a804f009a3f7c1338633216d24e6004864b1271251642a8023002e47d400481e31273178c7ef48b3809e00240268f1090ab45fc42a8945009e02b404e82af11ce1634459893929e6231242ac85500121b44325934c9d6b1a3c37e48558b9a02b404e82af0276008400b8023118a07740808eb51cfa03bc421885d06ea535c42a4eb5918a073c4594e7d809e37c41008df49bf71d7c4e848d39bf607fc6fa486ba7fe) (q (ReplayFast.packedGroup 6 0x3f42371c3490dc514be3328a8526890d2605381f90cca01ec325866902a614a41a486c90bea38c41908e8b09ae02dc00b852f12921b2e4a281a305ea0d32297d03b205a110c943434980f6029c0fc86650c9619a40a9858d00960dc41a482e10a5e481c63a8ae30a9b03a416c452f83ba07dc16b43498b1a14a40a986650c961b2c29f9345248214bc90382f506922a5c771942125c620c2297d03b03ba07dc542433d9ae62e12053c1f9063225ac2c6807b27d607e4332864b014e1a6c2a68ebd080602c400b40a792d655fc0fc866500f619a42c685530a5e2c5c170833d014e1b243e6496b80f607e42c6939b0d46552a418c48f18820ea2201c6651d7a1b0414782dc867b0cf45498403153653bc4b847cd97ae1b02372c4b30dca32c2381c5d917bd164e3688faa89d327542e9897e88cb11945ad8c1688cb12c45da43338d161a3465541f983f20bde1ba807a8563002c4204291896e2f520fcc07b03f2164c1488c23194a1a2c17b85cd0bc22fac1588c5085ef19442c98b8300f616344e9847d01e619bc2328c6f0c7a14ac1b88f7c852301ec17b86a30bb6178c03d858d052207dca9242f780f61c0c03d858d273614a417b864b0cd219040a983710f9a26a46008f91102620743c192871b864f0c1708b99066624bc52084e88f9b2ba42c689250f9a03cc23247cd936e276c3a5899e8e072d545c68b6306e21d2c5a144e997763094ae187d714711196a8d855283f307e46c4865b09d2072c54d8a8100f60dc480488130ed21eac15e862f2b6e1192274c07b0b1a4fac1b88abb126211966c48aa083f336240fc42918a52199c325938f0b060e4438141f980f607e42e68371154107e6148807b0c96163417b866903f20b843688fdf06d6012c29486670c9640ec0ee8f89009a13a49c78395072e4364381844317c6127c28b41f982a601ec33385290c960ccc49781f908d64a1c57e80e9042225b423789b683f3199c148807b0096192c0a985290666337449781dd00f61f340a983710a52199c17b864b0b1a4a1c57e8c1101d207e416c817510ea20c410883a912e625b44b5896f136e0e0c32884b709921192418c513245d1f3603d85290cce192c9438afd01d20b649ca82fb12e625b44b789b7279e132441887a8866714a4333864b0b1a3e24a7d429180f614a433382f70c9619a42c693eb299e0a4417087210666066c00b94e128411c863e683a10e41370e0738b08852301ec2c6939b0d4614a4a6793eb05225492390d39b0d364fac28f87210a39362654d846f1549278e54584bb13c5311e25b89e095432a8454047cda7361a6c9f5851f0a360e543e642918cce07dc0268c4705220b5a550ca8f157e2a6c25b94d885ef01ec1ba82f70dc72a4c2018aaf150225c43718a9a9483490c81d46e38dc62a924efc1fb0502097a19ec33d0b26308c2588c868807164c4e98b8318463e34643433d955e12c454d4335814202d421742f780f60dd403d864b0a52100c0a9837906d63e3c334848f0b1a0ea41c88a410cce160c38194fb250e0b8419182f7240e261c66e80dd23aa03a416e833315410bde03d85290cce192c7c78669091e53ec170858d27d6176c1b8903b16120cf419a9421023605cc04f82f725ae08e44ef882506022582381c6670e06440400b9420948301ec325837902a614a41b58f8f0cd2123c943866703ee00cc66e8afd01d2290459acb1705c12a862718b351d9e3a8c7168e7f027a429a390c3970f990cd6197833489ff14a41bf8ee489d314a43338f89009a10449c7440380f614a4333864b0cd2054c2c684031542481ca6781db06e2261c1ba839506d60e84961842f27ca4e3c66e9517013e035c39084e901ce03a46ee8b351c923d3410684fe9543163403d840306e22a842ed842f21060e549f24c41885e035c96190b51881100e201840727c931069619005085d2a86333858d27360e541bc8d89271d13fe6e18e7f09fe3a8a0f9d2db03e52a5e0a9892e93bf27944f389e313be1b8c4a94a9395422a4c2398a96954311e42378c410b262a8260acc0b0ba22eca54bcc150b262a5a549cbfd0b262a4a520c4e3042227147b74a31948228c270bce1702523b1a7dbc63905b60b647c48d9c8643199419084dd0d852fee7db951d17f53f3607687d6944712dc51149c78ba20eb4a6147d78fae553a4d2c9c708f226927e5c36912713f2632092949f7f07f42bc4305860a41f217bc19705ee01040428e369f7b21bc31f4fb9895a28ba603c09f180d3e6632684390c7d2dee5a384b316f53b96326886f250d3816a1d88349b970c7c05b4b359f9239244e24a73862a0c5c05b48338c7a20cc22c47e7824639b239fc25f1c0a098a30bc04908b111a6772873e855712e492241e582fa02da03dc669069e01ec155859502a62a940f2897108ee11a454d84870c2e2afc1779237130a3e6455446178da217d4718934509ba21d46e580b688d301ec2ca8aa50cd225c493984770fcd079603d8669055629cc9398595154a25c423b86671ef619a43f382e1153611a44f4861703ca12bc5544469890e2a944b88f91103a1e0c40887b508ee3dec0a98f9905e62aa423481f9130a2afc2fa8b3488d3199c0a9858d2a0611a441981549f47526c3564f7b892e2ba2634c5f51c622cd644b8fa288d305fc19482fb08d2508486284588fcf) (ReplayFast.packedGroup 6 0x1a4a429c853209d439e1de81929b23364402283eaa1c319c440987ab153f29644f18621153d413e8278bc88e770ef420f873b20c2101c6c142f785ee1ff2827d0dd0bb2413a86fd2db03ea374228cc519082a225a858d2db26910ac629593eb0bb60e941568e5f25b607cc0fa82b09e2b11d4aa048b982de22e2757d5871625181e3038abc8ef319543bc4e93a8563222548cf151575023e034815300ce023a43dd3ff1d25023e04788e710f500ae014802b0a7510ae21590b1115e147a53bc3352399092624783a88123092404849eb93d62a440378a768c0f3abc5d546058c0e181405b42b580860ad2272c66326961b042c0817d09c943765dd85d915e942de85b8ab2a1b72fac2ea8c94a1b307446cb50d790ea147a359c3bd1d6e129431e86b3083d430e2ea8bbaa18318f42e150b78baa2a3a52cca750bb22a3a525ca59147611b452550b5a12e2ca2859c97f0bb2267a83fd07f18fd42c621583e8a15b32a42e78c9ca14f0a4ca5549a7934e20025aec1b316b930266048516a14b190c8b650a18cca0b6486686c28dc71b8c1ab919ca13f2bdc5de806f1475426e0ba86c28a6f17142e385370785425e2ec8bf0a12b31fc2ea8bde9be7376c6f9507ba25e4f12604d13120f52f4660484ab096e2f42848c61f1b2d2a1e54384b90956294a847c5dd22b1422e97d95b0a1132b642eb8ba497d3175434b491b97d2246a843c6432a7d421625b8be6a1070ee420a44479072111a2cbc11f0b2d30ee61d8b28a0ff175c589507b9c26069428f5079895612e451f506f8bae27f2836cc2d28ce309282ed05d1939418605080a30c2930663458c18a0bb17545f8505b8d9a1a1282bc99f0baa273a6cbc6431b2d41465ef8479177538de23e899698f7102c2e34b7196e2128a1a3c3471c6d2b9e5738b190bb22f9a62fd05112fd30ee2eb8c9c89a730ec2698c7b097e317a5e1c47708fe2f0a828c5d7139d31260378c489e2b173c559427b83fe09ea76ecf23024e3972380d2cd0e0202ec6dd455b9dba15642ad8f5e9dbb3c742ab8f289da3002c2e242df8b8a171c03582de9d033b440918e809cbf397c0ff82011de1397e78a82071db937a672f82011bd1397e6ff811f1cbd08c676b8dab04623c32827c85315fd412e05080b1034d2a7e8158a9ea08f00e401b8002a08b101428d504398b631dc2648cae84c3410c6228c9109920982821d58d2b5e0982820c0d7085d2a1e60684af14710956332825485230a44543503f978212bc50d503993e212ec56d50298a4e17aca7b845b0abd2d4e17984a716a62fd4800c89700813b8e80084bb1dc5409e81384bb095a27ca813c9ef095e2b7a80fd01f140e12ac501501f897212bc5a54c6d887231b4809c357094d287e25784ad143d14ce299928695e703b4927901c8dab1b5498c49fb93f603dc57945698cda204c40a87e10ad14046034806725d118ae315844ea01b54f437e46938d2a1a4a472d2f511c9401625b8bf2a00328042568a0698db10e463693b49fd324cc90988709fc306044bd4fdf85362bfa7edc903009e21527eac68d2af9398e731830113512e862e8899e932321bc10e937e92f7285c0c58a5692bb2574a4c8991174117b614085ec813b4c9c04e45b58d4616d217ac2f512f538760668e1c912b02ec44a43d58c3a0f52772c40b1dc9370e22a8dc2809b14d40264c9381ae324a639c02f18e50c8636483209b3301846cc4fcf8c8e4b527dcc68d25c915a632185689f5703048a44f8d8d16457a7c4c3fd2a1138be1388e2e8f9305ac3e443d58d220f5278bc0c92ac500960b280249dcb0d8c9504d918bbe56ea5f1c0cf1e2d09ee13d940496cf176c5f14a159b222d9a4aeca1512ba062c52a4ee3895e2cea518ca3108f252da763c0490701275e44b81548ecf189c3468acb14ce1d9c4eb4bf7945a12bc5fb4ea388d6147c6ee4c598d1a2b2c2378c5897a7123c7b84a5197a629442568a2497a712bc25d8bd29d172bf4ad04e7f841e3f9a4cbc99708ee2ec25d9c69b0d3a097a148c4ab05212c5662284b31791288e4a0925112752876a148b84856b094c15a41c9843a0722349ca1d0d2612ec2578bb288972c542258a229c5b38b450184b7140138b625c84bb166d28de7168a37096e2892716c4b909762ee2349c693143a3ee45144df78976296a6efcb6308ee262a6b9d5371911263e4c78c7e9acf359c51c84b5182d359e25884b914ad311e5bb847916a93106891944c92df25bc5dd84bb1471304e1d4838f07012ed6aac84a48b1f163c4d8427784ee1304a2d4b15889628d24d2cc1313492a3657584b3162928f65468a3d096e28aa546c4b909762efa4f0cdf7151a12d44f044e5872213924f1c9e30972311a5adc7f124fd2ba617c954f02b23f9c0aa80770a260cec9b888fe837318e40dc4ae3905e2aa2550ca93144e12b45294a93897612bc5ea4a4188724ed425384d5281d188617b862093bf40045ec921092e74f3c5b6496f897212dc51342f78c4e112203dc2f700f525ae1b68938837318f426b8d670371252617c8750924b19543298b609063377c8d086be8dc721048ce860507850d2696d89de83f324946bb407b83f20c6403d40a7a7562d8a03dc0a703f2199403d864b0cd216341a4804b0dc61b2474584d70d821f342f1920717ae0b5c7f082e08f9b40ec81681dd0886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c3c78487143d1e3e03d8ac1211a20743c18983030242a453d46e3965e53cc569465b80f636444f343d5820e36445734307860e52f403d8569060e01ec08386e310e90c1e334830707aa196c51e43d5860e0f54296807b0cd21e3c4f78a2b144a0c6c34685cf145127be4f794d7037603dc54549ef8b9e2ee47cd8bc68f1f2cdc5c2868d0b9e1e3a183c3d50a5a01ec4f78695060e38b24f7d08d10261eac3b4875f0b9e2e145dc854114490f5603d83d51c5a53cc9218a2c87ab14b403d810724862b9c4f383d529e606ec07b8ada87ab0f5453d49e793de28023c7cac31671150607b94248a5b150429685d5153212cc25d878f13e62824a6b89e693e712b4259866500f62a7c4fc478f8cca01ec6c8878f141253cc4fa478f953e2a822a0c52d153212ec25684b7297a0c6c517452d8baa01ec54c84b3097612b4296854129e61ef44f9878f13f3294418592a68f1f1ef403d8a4d00f6299c530908d0cce204c3c78f9893e736444f989f9141b199c2988f988a8312ec2ea807b14263b8c84688130fc21ef42a08a0d0a42278e3338f988a5b14b44f14a4d949a4a9a54fc64d087206e431f4a998baa291603d85688b2b17542b443d58b2a2b0452283d48ad319042b4861f0c3a4baa523d4f3204e3ad456f49efa9e627ba43ac87516f9287e84688130fc2287c5799252941b2cfc25d8a0c948b175c2ea8ac0945b40e425b84b913dd06ee0dd861d0c52407250fd08d0ebe204c813888b1dc5219e079886694371b249e5491b8a7a246a38ac5390e291e6629a879893f719348b749df8952287a4e3c63d1dc9254e34689c68d97026c3654147895e051a0c3c64b030d14be187852e917f1b444ef40ad80d202b22c5d3270b1520b632c882c859f04ec16741ef818a07ba43ac5d51685214ea798a7487ab07441ea47678bfe22fa3a0c5d517e5064e0c98e0707851b8ea5e85d520a2289c3358bba860f535c4f1875e81230c1c048898887d74eccae083ea863b193418e43d587aa424437e4621a9e62baa296d5bf1c5907e6ab68c74820f041c0fc85198bc635e20fcc37503f113fe32592f508720bdea9684fe83f3041c6bc86a30b3a4fac0fc8b170cd208e617092ce83f3041c6bc83790b3a2c5c334807b055a0b847808f47107219a417086a30b3a199c29486711ee2204c1cb87ab1e16081c0fb8e8b153d075e1799548820f0dd417b8669162e041c03d81f904720be40eb82e117a50d260e78ee6847308e4abb81f88473041c0fc823902150bde0838f8e8473176c58b8669020e1b4c0fc864b26c9041e08386c9064208e432582f6820f0dd40834255a18a433428d41079072041a0ebc5e3045614f41d283a305c23bf47b481d71e46072686f8348820f07e411c929700f6041c31085e32a76192c917822b0c1a14f4aa78317062a21d40e485130a1e14641cc8f711e123e0c16281d71e5d07260fc8239162e4a5c03d810705e60724016954f1fce0c5c3348157068a091c87185e305c20d2471b83a518ad07262f18379125e14b486f81c8820f09546399579003a041c3a04075818201d2310c2f91fce08747be829196de2fd212acbdd2a7a0a44abe423983f22c5c33482390cca14acade93eb0c960e941d182e104aa1f8ca7d82870dc508e61ba82388563411428f423990722c5c33481f900f619c440987ab27d6176c277864b0c820bcc35886a50c42144c28a850f0ece0e6417082b115363d6477e8f691ede08e425b83fb00764dd2310c1f90d622c5c334807b0ce2204c3d593eb09de1d9c31083a507460e6417082b11eb23bf47b483ef00764dd425b8a9a8dab17a4a2e46218ce2204c3d586d50c411d9e358869510a6437217bc66506324d9c20193ed002d07e61ba81f884731eac17b41f980f619a40fc8239148e1d9c6bb8a450d1a30923b3c65b29791a4e5d885d117fd08e60fc823900f6291c33282f10632552410c8ebd0d923e3c334869312a61d9c4fd868d158527ee5c2866b14c91d9e7ea89fa8d2752ec32dc31b0d2507e603d86410cb619b4409881910221fac7c9876703f2291c6bb8a2d18b228dc2259029147907e63b3865b00f619b4409823908de36440fc8c59096e12e450d476780f6291c4a98766948f364411c4a2d945a2ec4ae18bfe93f72e143358a4692a71a547db4239847201ec4a994bd2a7a291430e86290d1a19b45c28813203a1da44fd955d154627a47cd8a9892a7254c11c807b063654f433486932ace291637e86550ca62d8452290f717f9254e11c807b2a7a254c32d866d102625bc62cc6410ffa1d7c62c4953847254f403d876684732c5c33493eb26663b440d48105074a0ab41708ddd047243b470b8952a057319c2e14ed1a0560c64768502b8cd22c5c170852b0c963b443328321002e0b62768c839162e01ec15890e09d174c2c3258e8b125d1d9e3b3861d1da11d9e4b78ed120561d9a802d00518593ede6bb833d0cd649144b04ed192de55f271bcfb70aa507d60fa8ed0932f265c71b846f133102ae1d280aa8e43167439051179272115c5745113955e12cc547497390261eac4b9496b86fe25aa887d0fb16da245c5a1510187460e9428b50fd8ba232aa4b9c97316a943ee56685d9168519ae07b9347284e19aa87bc0f703751886310902b16b143beae18b84a1db3bf41038f42a1d3398c001504f8cd2) (ReplayFast.packedGroup 6 0x36478780b9013e3e3c59c8cb31e363a4419291ca9f1f1b9c02f8f171e3632cc792894f21c63972798c0d71d62027c7984f838e2204a48688dfc9efb2e6c798c71102523cc21fec0d91e1e09c40698dab006e017c06b8eb101720e5478e83fd07423c8c82a86e71e5f3cbc3ed4f478e223cc68718dfc9e5f057c7484f0b8f3e505a66cccd90d493c060e593ea8ee719243b94eafa05a40ec2214d678c46378a542d4fd27e122763328a85291d1dce363881e88cb11943b9908b045622746b34773962e1dca088c2cd110a04423b9c4650ee63abc6b38f010da63ebcac8908a9e0355dc6b34ee997ea129a569c07b274d1dce3b98eae913b107c0854773a11619246b382f908ca0dc45698ee924921dcc3308fdb05d61e3c9f7856f015a22726d0c5a1240d160e6d081ac8823160c2c3841121fd3bf60bd91d69dcb077c1568ef49da3178c325922e9ad325ec6b44eb79e2e45ca75ac1890f061cbc19690a728dd363634d82f900ee54d46c649b58c8a26d2214c42902210b0616094b30ede151c315c7b10c553a36323868d1f7218b43b547d388ea1f4a398c0c30e613a2e1b8940e9be7315c72f4a61895651049d541e5880a07922cbc64314c1000e2cb80031be5399e24884e29cb703ac209851c96370f3c6df49ff93fe2b3a0cec19d016d2a0e0ef8d0d121324245414ab581fe21ba484cab5121254ac5674ab5956a242458d4e5182fa23122d8c20f0b6112762f486a9244e0eac24e4e498d2e53c437e4b1f8cbe2c7a576c18b15d938de32486cd245d19de25880f308f619dc710c7690f563882718c7ab0ed2150625c85409c5b17ac2e783b29c430afc31795009c2f0bec90d4e0581de532c4314e03a4fa3e826fdc07b0ebd2bde57b8ba492cf259c4e74df796160a6c55445f58bea0c8471880b69baf375c27385168b5317442d44a4b83b607640194a318cc20b82504d04700a9256e5188a4a8df34e5437c895b12b2259450489569bd3030c02d4559851e0b8c99642038ab2080c55c497b92f6060c7f08ba29bb7166ca674dcd9b6614ca5dac06700d60fa242fc07b0ca21bf239dc5dd21ce1cea285c6c910bd01e617985dd077a3adca668bb50c6e18f4285807892a712b44a94dc18c8e4eb2310c0432592496c12d850a83eb204c40887bf1f26188205fc0bf1b1507ce96d81f503e532d60828de6929f1c2c3c3846307f6253c9de49779b823d32418c831196a25da6e0ce8d1cd6116c7334c5798ae183c10382011ca136860ba8177291d36469b8906128a618526b7c12d23e2049c6e649ed93da392265ac29b12fd316657a829b173120c614d899286bf0d7c4184c578c1e117c72d4bfd88ea2a925f2d48f200e13743024bdd954a2f4e7ef8b9c976302d48824b938e2e02c484e4825904a04b46f44b799926025a5b5c66120b52d861ff83fd1eb52d3e34e82e6968f101c30a4b3f8cca0c3c16b4a218c76288259ccf1d07f63c92597c07b104d27ce32189f2928701a46d08942963f166c3414af795660a6c58c41ed88d607b46ee4af3843a1e62575c6650da5013e132804f04cd2b7e457826685cb4b6c6ce82e495bb16847304adb86fe21ba569c64915a515362a6863e95a71b1c36f41b983723372561c10d05b12b06875923094a319845284aa38cae45aa54fd02114d12a6621c864d00965542545c1bd03e529ee0fd921d0af1299e322864716a929863228647169d295e178954a8fa742ac3e98e2093ff2bdc07b89fe94a31b349fa4a4d83a62daa523cb9d24ce2eb2522d26f20163c52520c29b159928be517905914e928be0e881d5150125d62eb8a7492d319843248fbf05a9000e0018ddb0466380a4b3c96912ce074c4ba4a2d805a4282515d0e3230928a600b8ffd0235289607e8358944318f4a7d47dd8c8612dc3ee4a1f8c2e3f2a500c5d71401284e3458f30941338146584a0183aa365a35dc9f505e21aec18c8ebc93f32de4a0e8b56936319944d849f58632486a4f9cd7f1fae54fc5c281d5163d27be21c8b7092d307544b449e7a8c62e124f0c06900ce098a4d8c31905ad260e34e957280f317741f485c3237a01e4114487587420e8c7b846b3a15e254220fc6b3083d210ea738b6c883f0bcc75b863d083d1ace2ee82f30d662f9475b458ba962162a20fc3bd083e53345da88428f1f00c4a2a46e389862d8a36ac5d721b117fe50784b916a913962ff853109c9196e2eb8acc8c431abc36a93388ad315a425484af14ad15a663284b514a50ece9388d6f0fbd0c1e083830717ce041c1838569144201ec1d98b7d14b606ec07789ce8ad3041c1838df7020e0c1c03d83b30ebe15a431086550dfa1a3c32d81bb01de37ec18d8c6a8cb72e0418d8b688c4301ec5af81bb01de26c22b4c07b0ebe290c52f86550dfa1a3c18d8a4e8a5b19a45fd8cb487ab1b2419086650c0a1afc9b384db1b950c1e18383b307aa535c4f08a4487ab14b45a143b3820e0f546cd4307860e14b403d8b17020e196c3108d9b0dc653cc1d98665153e0c642b4937b204d0ece03d94f3172628ac5758bcd134211dc1d946e380f62e145a3868d0dc5188632d83070a5a01ec1ea8d910c411b8e3328a9f16723b8c6e04621968653cc3108665153e2b7432a8a468cb70c1c03d81070cb6366c3af8a4115410ecea3883b28cb701ec32883070a5a2c5c1ea865b1b22)) (q (ReplayFast.packedGroup 6 0x4dc79180cf1d6213f40688faf1e1d0026051809b0d7a15d40d99189180a147c2b3869d001102fe09b8f2300ea36ac0678eb1025e0344787801306aa46842aa83991e4e23f40ca86ef0fda02fa03ac2130136028c00980a102de3ac44658f0f02723c840d88b9b1c961bc41158233045e1e9c76b8f0d21e6012c9ee92191e5215442df8075048b0fb478f42138136028c00980a102de3ac44658f0f00be12f409c8f210172344c1e683cf07a20f4c78f8ecb0b4a3a441098f2907e609c40d88b9b0dce1e4c3ed85f90bee05a4ab841b1826e3c8c76e812d036237f2109c3cd002604e479083cf1e3e0d5c76585a518ce026c05180a102de3ac44658f0f026e0914786826b045e08543a687490dd63eac7db8b9b161a3b748f581b1813e438a0b7c037026e3c8c09c8f2109fa415409786ed0e6e06d209bc1b11b560e5c78e8013026e05bc75881391e420fbc05c8d8f0136028c05088cb0a1200dc05c8073027606a435b914282df026c0518013014206c409b8eb111963c3c6d5816f0dd60e947db416f802606c46d581391e420f4404d80a3014204dc75888cb1e1e12f43d1816f22860e9447e8f81154a243c55e416f82723c841cb8f1d07de467a09bcdab02fe15940b7871d0e6a04dc0dac0bd1d2104de2778fe509223a4409f815f026d06c600980d1019e3c3c0b781b1032a0e9479341b182723c8400983971e3a033c75880d11e1e0fbc05c80a30dce1bbc37887930eca1e9c20e84ef074a3c9c47e8f971e3606cc35386bd1e52156c2fd416f9f063ac205fc07b0b3101d609c8f21017243d47db401380ea004c78e81391e423c942798f8e8027027c05080a302723c8479284f71d6222bc6d5803701aa3c3c2798f23017e3c7c0b783cd00263ca41ab936904e20f140d88845074a32320d8cf0f046608bc76b8f0d009606fc2c5416f817e3c7c04f80a1014604e479084f71d6222bc6d5805f01aa3c3c1f8816f045608cc1178ed71e1a224c90c8f290b4a09c471790f3098e460c3d2416f813e028405181391e4213dc75888af1b560fc405c8d8f100d02fe09c8f2109ee3ac406a8f0f013e028405188af1b560fc41a983cf017e3d2c37b86f320e21e1446884bf075d02fe09c8f21079e02e4050822b046608bc76b8f0d243216941d88785203101d609c8f211e4a0fc40b78f1d049e36ac2688eb101aa3c3c01b80bf1e3e0f3c7988075052a4dd205fc03701aa3c3c13c81391e420fc405c801308324dd43d08b0d0dea201c115822f052d004e06a8f0f00be04e479083f10172028c1e682451e1a0d5c9b4826b078a169400986e10f961bfa009c22f04d60d5c10981b50362004c76b8a0b08821bec05f87cb82d63a4237dd0710dd60e1c7db846323d61ae68628e5c89a3017c09c8f2109a23a1a122c3cd06ae0912268c16504f217a409c8f2107e202e40518d131a2e15943d187cb08320f341e783d107a63c7c1ab9369048a124413a84d11712133a2b2c17f013e159213ccf2904f23c3c06a8eb102723c8404f8fc50f4615963758f7c87fb12449b4427982723c841f880b904e232cc70e424f82de3c74792824f1e4a3c7c03280cf1d62034478781391e4209e4786826b1d0d09e602280d102723c84050827906ba092c90c93dd0aa22d9a1aecb0d26363b5a13cc1391e420fc405c8ac8849f034478781391e420fc48cf81391e420fc405c87a30f3e41c413c80d11e1e04e479080a31a2a09bc138826b1e363ca478685bf07ba0f14a01835126ba093c40486b90aaa15920b7cf2502de1f4478f835d07fa36ac0688f0f04e209ac7948f0d07ba09121fecf2502723c841f889510dee1bec37587a707fa3c3c06a8eb1173636c40948dfc92a33c940b787d11e3e024c09c8f2107e202e44a88f0f01aa3ac47a38dfd0252050c8cc8b9a92a30d74138826b07fa3ca478687a3048a1bac1e68951052a201a7a3c1391e420fc405c8ac91b63027c7df8b9a8fa304e479083f1013e1f443d187a10dd61bd46d88f0f01a203546d58eb1079e46947a38b9a9f7f438c3884db184de3c6c6d88dab07323ede64689509b630a4c0678eb107323c9c47e81951b621c448cd8dfc8fa304e479080b908320f3c6d580d1233e3c3a0b7c1391e423c941f8816f1b56034478783fd02723c841f880b919650ff609c919f1e4105be09c8f211e4a0fc405c805f07fa39740b787db0e0e1e7c3e88419079a0f3c78f8fb50922133c22e8f8f872e3c8a1fec1391e423c941f880b90146028404d83fd1d62579478782791f1d3ebe37887a7233d3e3e01b80b90dce015c1cc8c8c9e6304e479083f101720f3c20c8cb38f3e09e613c8e9087fb017c09c8f211e4a009405c86e7072e3c8c01b9034827302e40698dab006e3cc402a83fd1e52034c6d580d71d62036478781390dd21bd43b185bf1e1a225409f8e908737392c9cb822b045e3b5c14bc8931e1904e678f8139072a3c7209cc1391e461b9c3c383fd1e52034c6d5805f01ae3ac406c8f0f07ea2344a268f1708b6155478d91971e4904e606b8eb107fa3ca465980b9082e036478780d31b563cc423581391bfa0e6c7c741398dda1cdc37486f50dce344c68b8143277247e48d2949d031e063444a8ed7045612cc14b8f0d1126439409c8f1e996705940b18f2519663c6a7c7cf1d0dda1cdc79883fd1e52035c75880d31b56) (q (ReplayFast.packedGroup 6 0x2c3c00483f107e63c9479484d90c020e4a04dc02717361bc43d386ed0e6e1ba437a80bb000213bc20c83f307da3ca478f806b07363a4478780bd01363ac202dc08b004e2c4479080c701ce1e8c375819100b63b5c39e810281cf022c5888f210012141400084ef018e039a08ac457020a022e0458dab029a3ac4748815f0276000408a839509de009c061818f0e6a1cdc375813703223b5a09bcbd907c634546e4824b0c423c3c7868b39194d04560458dab029a3ac4748815f0276000427780271e42032c0c787390f4e045478e83ef083904560458dab029a3ac4748815f000213bc013813b1e42032c0c787390f4e1cd43758de903223b5c07382b502070e6447e40e7879a0f7412284188117022c748409987423c8a049cf0d112a3c3a045c08b1d6200042778027017a1cd43758b9a81173a4435c8075004e1b9c5cd4075804e45a2039cb9b01764702010cc4713f10006000802707420e547918f1d0042397422f80731e3e2344045878c80e73c747918e5d08be06c409b402180ea216a000c07500921d6472e8f2100023c8c0108f1d08be024a010cf2100e6000479184fd1d6200847928075081e1d3c7e08ddc80231e1c385838700220452039c0271391008603a802110b63972010c0011e46117479084f3004e26ba003cf270706009c83886eb1736015402d8dab000e23f448f88090ab60a1484940019e42008475880730002004c72e4001872e3c741f783a5019601d40138161102e118c2478f251f02039c3768b9b00aa016c6d5800111fa247c04c82692125039e271849102c204ec8298e3b1d2101ce1cb8f1d07de0e940248eb1019601d4004810301ba039c0728e910e1e3974030881708c6123c7928f8109c612440399053026a04fc6d5920507ba129a039c0270dda02641348b9b00b636ac47e9093123d00867908075004e002402483971e3a01cc8a38103035e3c9406e8e5d08c600849de40739e42031c78e8027027605346d58e91006e2e6c37386e90e321bd4039929b079a3c7c7dd801301ba39740b3894f026a38cc79241b1804e0f8c1eb8dab010a3c7a049c027270a022e7ec808a80eb01d422b8f2301263c84222802706de0e6478e819b1b56158c75884fd02de26ba0cdc02717361bb439b819b08be39748628eb109fa06d20cdc02717361bb43dd86e70e16120c27e8eb1218a022c72e419587e213cc58740759e4e054c22b8f2301263c84013800906ea06540cd8075072206c427e84f31d623c940bb81ad24ea1d3c33183108363090c4e540759e4e3c8c0138801134e01d40598f2521c6117472e419b9f823f1c09c89a71581065622b8f23004e3c744db816f88b6117c79290d11cb904de00481368273009c27189c51e49024e1b78009012604de200842e81270dbc00483951e3a115c79184451e3e024c7928405085d024e1a9802708b615ec0428eb10ac636aa045c8991d21022622f8085ab2e2e6a040cff51cb901d64d9858f1371009e03a8eb10272009c1d08f20804f021401380751d62022c0b780810012021403a8eb1011605bc0d281370112024c36883231a2a009c11593d304b2095c7878b0d053e0d720b7c0751d6205cc72e80851dba047c6fe8487020904de0458085004e01d4758819b026e020681880811bfa006c08f811b1cb904de68a800900ea3ac401380850116066c06386d1064604dc78e83ef04b24f4c76b825104ae05ba045c1371e3a01d47588009010a069c0b98e5d02ee3c942318e9100c205d478d815d1fba06a482583ef004e3454063811f1bfa158c8188e79079a215c7878e2f04de3ca4839861520e2022a042c1371e3a0fbc01380751d62002409d814d1bfa3a44070811f007239740b98085035a065403a8eb1001205cc0d6816b02d23c9478d90cd061e03a45b884e2832b0c8c06380611a2a06549e083411e363c3c824826f1e1a4b3447e8b0d0aa230d20cac045001244841f38ed725ae49ec128816f9e1e2c3481b8f0c810b009c03a8eb1029a37f40968f23018e3a440a881371e3a0fbc0048d150a12144c79286a502d6011489083e724f602141ae8f0f04a21bac6c58f0c826f009c03a8eb1001234540d88563029a40c41f393d302e62b4476e4027804e05bc03a8eb123620b52013c21300ea3ac48628dfd1b563a440a0816f02e6046c013809b007a00240968f23074a3c9c03d81371e3e06542ad85851946200c8f28b00826f0f3c09b421380ea3ac486281b19bfa0e5c0968f22832b0a14206913682df01d4758813902de04ec6d580371e1e065476b8b0d227e42bc8f7419582de04ec6d580371e1e030402583a51f6e1ba437a889500e23c3411590bc82df05bc79383a51e463b740968dfd01ca24aa0b7cf0f1b56017c20b80751d62002456b803723de05bc3789147072e1e9c59c919f09de069c0ae81750e0209bc78d416f80ea3ac409ccf231dba04b48628dfc826f03046c78072817f431c72e409b87e60fc479483131e4901d60bf812f1e4604a46fe8711002703947dd4009826e3c8c03a8dab019e3ac409781391e4213f40688f0f017202fc78e83ef00123ca41388e1d161e1e7c0008f2e801304e479080bf1e3a0fbc03a8dab008a04dc79180cf1d6204bc0688f0f0026345404d90551bd20004646816f00123c6a0b7cf171e15026e09c8f21017e3c741f780751b56) (ReplayFast.packedGroup 6 0x69200ac0071d6200440b9800f1e3e00046fe8027027600e401e90c7002a03a474880530a1214447928f2102d6124c06388f080a7001c758800900b606b201ec0111e3a3c8c22d8f25007a006c866403d9e3a3c8c22d8f25000e3ac400881731a2a00f40298a2100b72cfc5b8813880a73c74791845b1e4a00f40038eb1002205cc00481ac807b04ec0038eb1002205cc0008d150a1a143c08d803d075228840178dab23d22f8c9db83e70701004672e80531e423c740088dab001e3c7c01383a101123c8a008ce5d00a63c840078f1f1e3a0fd40038eb1000237f40138d151d22059c02d8f0f0072031404c845f00aa0044373405b962201141f291d280a73a4406380011bfa009c01c805500ea1b9a003ce91000e003c78f80011bfa124c2fe4007801e3c7c00383f507da026c78e400781163ca40388f1b02c6001c7918f25001e3c7c03280011bfa002401c80c320aa020c37486ed04de09d437a87371e1e08a4029805b1b5613f41238bd91e41014e0b180011bfa009c0a1805323f203240c6822b1e1e0c8c60e408b80e23c6c13e8163000e3c8c0078f1f00ca00046fe80390186020e819905480e3030c0008dfd00723c940be8009010610144628f0d000e3c8c82a86e90dea022c6d5814300e222541158f0f0506477a045c6e70e9205f40048405118a3c34007806717b221f40f2822b266209a410a4083800e3c8c0008dfd004e3c8427e8039161d001e0038f2480a700046fe81430079001e0078f1f072e3c741a983f5000237f4013800907420e947908f27019600e402a8153000e1b9c3c3870b0712156c43e8f1b02c653ac786822902f63a4472e80e1022500560008dfd01ba037c05f400f800237f40078dab02060e84029400f86ae014c0008dfd004e00241ee8045010604ec01c83a11e42031c02a86e90e12003c1c084450115003e02983a500120f7496b9207002a003c0498053074a0e8479083971e3a031c00387ff07de3c9c1ee840b081a3c94a588f290ab61614a9d82770b4a17ca007c053074a00241ee92d7240e005401380011bfa00e41d08f21018e0154373804501060d5c9b583c5001e52c2049c053074a0e8479083971e3a031c00387a307de4432045c16901f5014e0498f251d22022c6d58f23075600240298f2108020f641ca8f1d162204ecab780e68127022c6d583dd0125003e2ef85a505f204ec633840b1d2201ac00080091a2a0d1405782cd02ee143c10d8f0d001e3c6c43e86b516e214da049cc670816022c6d5806b0002002468a92d7008a0d5c765920505f211641a280af07020b340bb850f267a18142754053818e014a045ce9101163ac40008dfd028600f4070815f022a04aa045c06b000237f40138b9b1d220504049808b0079040e01e81411d21014e7918f1f000237f401c802700a6065479040bd9e463c840008dfd004e00e40ca40538012100402983d7085d014e1eb8f23000237f401c8027017a014c373870b0f8e048472e84ef1e46139c24884bd00d600046fe8039004e00241d18f27072a3c7459c845b1f12133c794817122ae3c6a05ec3a311fa247c1ca82b51e3a36ac05e8e90807b00046fe8169000237f401e8027020601cc5cd93f3079a1ba4115870901f6111409981351bb215441d44133800237f401e802702662e6c374870901f611149f9822b00e60f34a4f8135009637642a781371e1e08bc85e8f0c826f176c0049080826b08ac0368009026a4aac1184133804e00046fe803d02663c82081cf21000237f401e8027020604ce78f83cf00e5040e2358f21018200046fe803d00da009c50480730dce1ba437887190e121e9c07d816f1d6204dc0818f251d2205ac09941038002009c060806d072e3c7450486f10f4e0fbc1ab806b029a040a09bceb107a20f4c1e683971e3a0d5c035846b0012345c09b83a51e4a3f24793840b22862f3c0bb86051f4a3e042ad8ca282df3c8401380011bfa00f403983d324ca233c748416981c23a420a6c49101263a4209bc0c107de10740138fc5129e3ac409b8e5c826b3b5c0138f0f161a2202049c0011bfa050407086e70dd21c6437a8135000237f40a0800902d605a47928f1b081623fc4598092826f0f340008dfd1d22050401384ef27e608ac0b980010012046c93a81a70036568208ac7330e360452095c0011bfa04f479180011bfa057c0958f2109ce12442fe4115811604d2064c0c9203502f60008dfd09de009c0a080e71e4614447588dc70179039e0008dfd01c20fec22d87c901171244273405b800237f4013817b02ee39747588e91027a1822000c11501ce3c840458b111b56016c78e80491e46009c5cd86e70dda1c2c39b87bb0002111408480e51cba3a4422f889880030454791800109de009ca42818e81cf016c78e808b004e002407387a30dd6053478f8137173636aa09bc3dd0a09039e02d8f1d026e05bc08a8f2307de105c024808b000213bc01380c701ce10646d583cd17360e0437683a90e6e1eec2a88307090a117c0c7ce5d218a3a4405e8eb082df022c4d1414d822a3c8c838816f11a104de2228f1d0116009c00481370f461bac5cd8dab06de141209bc1151e46039c0cd8daa8207102c5f7936b079a36ac060841880b7016c04dc3951e41016e02d8dab006e0d5400084ef004e026c1e683cf1e3e01ac2048fb5293e)))) (q (q (ReplayFast.packedGroup 6 0x84659a86610422084c59a920b15761a343308e390b1a2a045598a910a4a086c547822908722aa42568f108453482c55d8ab30a4a2a443308e390b1a122436682f90c9a1e5c30b80ed01fa4cec3fa8837245e37347078ab924fe2afa10dc6cd0eed084e58b8a7515020b843308e390b1a084c5598a2f12ea086c547854901da498c554868f095a150a10dc6cd0c9a2172109c6610423168471c41b9a48a25c20b5c1b10c9227a40c081b90d9a084454d84890426198471c858d04363e642a58ab30a9229d4921816b245d086e4f48aa9095e2afc34583231812086c18b910b1355086e9bd82ed14ea083c7e7814b120e1ca4559837b14b1084e244889b0cba485c70c84dd06321e2c80382dd01c315ac070421193d2084c3be84b90422219c552421393d21eac9948aa4842327a40c0832d06520bec55284b9031a08d49bd8a74837327a40c0832303622abc0d481b91536041423d8de7285e28c433e8677157e07367238aa4837327a455784b5064606a40c081b905861dbc3b4872d0efa51bc80782fb26f629d47e78ccb238633aa0dcc4b50c8e06e4196877d0e4e1da4a3782bf0c523f3c3fe8a752486073455d41b983960a4c0dc8a75096a191c9d98abb0d1a07340e8d47122bd0736548837b126106e625a8233046a550a0d8c9e9157a2a0407781b1153601ec58b8a89030206e455784b508fe19c40dd953311ea20742e68235039629d41788eb483732af40dc8813211a19b424b8abe83732a245408abd0ed20b0c15f81cb0c460c1c98f82fb26f606d61bd8014836327a454082ab157906be3208e48835b01ec84641a794e6486a0cdc5d125fd0656363865d0d7506465958abe831f20c44b8418d991618a4a63417d9c2a19fc714416f982e1194433416b8872129c1ed8c6c82d350cc226414d94da000c4b641438422276209cc37b020d04de58b82e1136104d6a86831923fa03a444e413385e65224085412b85e249fa090c529273603ec3e640bf81420a2c05f41158052006498b81dc820703dc4da40fb8096154a07ccda903fe36b2073c6571bc5038696d82ec81bf176436d40c984462f6a05fca7305d902f60ff8f02814f29e455b8b1d039e2e0204dc4b90cd50266350863e81272b849fb40898cb2130c219846d0d161914a50803f142620a460c907502c6032c3db83f304fa417c2334081810200440448c4712e6029a044c98b0112125c0408b55002211f44b99008811b01ec336408981022d54a3c8b8d010200444b99236810b0dc40834011802202145c2868d01120cf403d808116aa2d0c25b875f0dfa125c5c64085810202240428b8d16aa2d0c3a58b62810b021404481070c962324008808d03b2076c33281b8811b2b3404480850022135c0408b43020e142ca588a0f010e369403790e880232d8c0408c4716ee2d540448b43096e0042045c2ef04320c24174408986e202165be8b630caa02140468b77011602245b1808116aa11bc9d588130f56510c03c8b42811b2d8c040880f16a9022e5b1808116aa11bc9d588130f56283c994898a81132d8c0408b5508de29845b64081962e2d8c599836f168602045bb84b308e64eac40d87d91316062c2788501105e2db2042cb85010701ec95340819bbe0dbc5a1808116da020c03d8085171a1a2c04482fb011a4ed425e83e10bd2279c6c2954f21f6022a046c4390c9a232417b408b9606283a044c085171a02045b6836f0106041c02588c9165e2b4c2f484bd246202244f383c1108206fca588032811302045b684ff01050216040831b16d9020e5be808116da020c18d8b8c810701ec0408b6d06de2d0c9a085210a46278c5c1408181062e3491b808501022d8a042c083171a48dc40a881309220dbc5a18641141e0214887831d21dd02165078083171a48dc40e8783102a0dbc5a184ad0922190459994d1221e0cf44c581811c2e0ca2041c36f168612b4347864d0d92125ca9185cd245e43ea040c2f3130901d65208a8080e303143b0405b84023d2202cc1cb2315014e93887e90ee20af43148542807b29f40e88ac4804f3bbc77590651ca900560ef801516322df4170803c802b014c0138a2f002a2b3402c95b310250166336865515fd0056013805300b228bc0ef82ad00b62ccc520801480b7009c02994f280b3214c540405380f6009a01ec2ad15ee0d245594027855a181c0ef8909002b0b847734011a882182a007d55b191100263149314800f028414291be8003002401380011bfa003c78f80071d62004401c839506aa0e647908f27018e054c02a86e90e1200f41e683cf1b564b5c44f813b008a3a4407080fb088a0e0400a92071e4a3ba4029401580220e5400a80bc80a7001c758803d079a00441ca8f21001e3c7c1e78dab113e0d540228027000237f401c80c700aa1ba4384813b1d22038407d844507022f8c37887a707323c9c0a983ed002a3c8c0048177081e143c05b841d1fc609a42368080807b009c0008dfd007200441ca8f21018e015437887a7001e373c78f4015872e00460008dfd007200f4008813b002a003c78f8f1d06a6001c7588065004e345404288d1011a36ac3c887090de23a4402c8c5301c2031436c80f91e1e07348e98ed700860f9201ecf21018e003c78f80151e3a23443c886f1000237f40138c52802b0054008c011000e3ac40b98009162e) (ReplayFast.packedGroup 6 0x35cc1ba9449131d0286232802b014211dc61884ad06de2f0a050c465137a12b41b7899a805711fc259847306de2662001c665084e000c0a6802b091a2dd45bf80a10d462ed418d8e3502a2067c18f8be507690286015821300062dd419f84270d4612345bf84db0d921a845da814d06de0c6c0d2857f019e29ec21583b50632401c16e85bb002d00ae21386c900061a841af86a3176a05341b784ef069e168c0508e631c56388c70d83ef05c24f24197833f2482383470f8def005605f406d860482fb0f341ee8e27018e019475b40a18d421a8c17c8593002900ae21380030d462ed4350814d06de28a4364831b080602841878a7b14e1000e213814d0d92000c0159159211e17945148015061e100a015c003084e1b2401584db069e168c361851d2196350a015c4270d3e2ed4001802b029a05f434f86c9069e168c66c8d4305c20c3c0d1821b19ee077c686812912cd05f636480b7069e168c6a182e1268a0c3c92085091c7d053636484dd2136286a015c4270d92145c26d85a31001000e1b784270d920c6c2778649129612345ba8b7f29120d7c8478e1309b61794514817d0c7e00aca40912f07ce0dcc14281c525a2053400180a11c6905360ef88bf029905f6a4485e50c92423c1b7831b243a54920a6cbcb0192398c18440038bca077c33483cd12260bdc0018955061205f4537847102990bde0ef80c9031e259c17b8eec862316f4308430d9cbe183c6f984810f721e1c468886a82fb05f46ff8df91c4a0fb4752430991a6081c1008df085ef183c72f8df307ea0d4c1c3878d0f7635bc24242ef91ce032216ac29b16250afe589829b17450ad62628e4e853f1dc4ad442978ba21a3425683ad1f4e356c9114295a8d23212142c6490b42522431f83810bba14ea141c523140109e632f8b9484ef123436685a10d0228c47e1427585f202ba135c623011909a689c80c884b32a14aca4257897203dc0e982c3061a18ac3b742119316075e0e980c8839b173c42f41bb8baa12cc36b41b98fc2074c76c41b1961a03220bece7b023e05f20b5c4890cba025c26e878b09b61b3410880a181420c7c1ea840282631234aaf405980b206c2064cb1702d6016602c81b90d8e1924179818d0262444c06480ed15020c640eb9007039a083c2f486a51d1a16d455d41b9831a04c488980c901da2a0455e807b039a06ea02cc131157e016485b868b031a444c54780c901da2a043238aaf162e2a243b588290c5e1ec412a81b91535016655f868b031a04c488980c901da2a04323805914b2042c3fe86db10263ffc0d682c3157a072c2d093ea80b304c43588abb1262178c55f868b031a0bcc88980c901da2a04323885f1016208c36d8abd0fee3e4c7ff927f0586016455c4131819203b4540818d155e0bcc0928131103e408c3248a9b08ca52d455e4131831a2c5c0988abd0ee62afc5408a89155e095c54d897115da2a9212bc18d162e04c455e8773157e2a2455781b992e22ff40c68aaf019225c40c58a8101da553c17d900f2ac21dec3c086231f261f647e9925715c504c65408a89019203b40c68aaf0cd21b4c4b882e108fe062c4c682fb00f6199456181308193226c0dc825704d209ac17980c900963fcc0f140c9962e096444d81b904ae09a413590b7031a444c179864d1502191c54480c9015e2aec34687fd0efa1f5a064c2f30c9a3634064804f008a445c437835b225e5434575404f8d36013c6d740c9843a03241598bb284d70bcc4a4836d06fe445c10e81d901922ecc4c48d8d056509a612b825905e62e1a12cc36f0371095e58b816b951225c44f4816b150107364988a5924862aea0dcca81039a2af40c68a9b08ca06e20e6cb17031a095c55f8a9b15022abc544825913d2062407b81cc84b30634ac1425795362a040c68aaf0cba1b1c58b8a890cee25c20d8c1b112e101c6103807080e700dc03940c181824a6a12ac4b7089d086e368821a849f14d441042478a52376a122c4ab225901e603c841e846b02045c5423191ca1192117c0e504a908a634586e48437027c365418d92e22a040c689e9162e2a240b5c0ef02d506360c6821b157e08a454d8231157a2dac552846b0cb210cc11787a91f261ed411a8aa909923f4c23382fb021a07f492e950c846b08bc3d48f930f5e1f941188abd031a086c55f8aa50cb2200c2c686cd2a9e0bec3568fd3097a118455d91152822166c559422f84622af40c68229153625c45b58aa5086611ac117844c846325c41148a9b045e01ec23e8aa508664eba117c0f3150108a61178abd0c9a226c2438229155210e41b7925306ee0dd485b80fd15661ef42998ab8845f06345284229954a086c55f84370992063410d8abf12e211dc03d8ad30ef20bec08682d905aa0bcc33387ee8437063444d86c906362aa410d8213154a2af421b864104522a6ca048487097a147c2168427151e3ea41ea8aba845306341098abd1502125c18d8aa90cde25c210dc971033e05fc364818d162e2a2444d8aa504262af47c8881d0f060ca417d8665145a17d49b38bd705ad084e2468fc08423225c86b418d842606347548abd0d9a084411f95571565084636686490e09063654082111536084c4b88a8f096e29640c68aa484272cd41088a9b0c921b3490589711502084c548821b0dbe2a3a10dc0f3096e26d2109c5e3245d)) (q (ReplayFast.packedGroup 6 0x205404e433d867a017403d806500c624ec47581070ba2072c2d7862d00223cac463433d86e224ea197c21d15b50ba6032805f0baa493213fc08500b9091e082864d20f90276008867080bb2c5c46a809d00ba22d204ec09d118e051e0e780c8813b231c04e80ad8536032204ec0ad00be018c11d87571ffe0b0c077885880bb295c123809d10ee2c5c46d805d125a0184032805f123a10dc0a3818110c1091e123893304fe251c366864905e202ba13fc9470d9a02b402e806500c60ba43fc87c5065e09fc19e84af28610cf602e89470c9201940318921284612ec3ae88e2865f0184032892324962442174ca2304ff178c71b8946848f02b458b805d00c2019402f8247125a236c0c48147086e2472123c06100ca0664909872520061264493805d80ba295c4a642278c862fa2056c09d10e10176921819900ba250417880ad11d6251c113809d00ca018c43884bb28461d4449d42278d9a24ca056c09d065e1a2c113887100ca018c909872b0e5e1fdc05642278ba223aa0cccb1711a9017658b88d5128e0bc42f294890332110421f805c83331a9c0cc894705e21794a44956a8333251c17885e5291252c425083bb00bb251c04e805d00ca018c438893312823fa425a872b28461fdc49d94511496091a04ec09d128d03e62438fca813b2c5c0cc9583013a042c8dd82270cc2192402e80f9156a03fc51240f9813a042c8dd822701f2201411286610c923664076806100ca2cf485c8e971d1e2bf4103852b05d103e604e810b2376089c33080f90c9201749ae85c12a1a2bf455a8442824b03cc60b40f9813a042c179864901f2197436386a50b6e1d6c7cc846481f30274085807911aa0bcc32486612a9e09fc17582fb058a089cac1880501f221e443f888d108e220c4508647031617642598f8c81f31924030806500be03e433d86a5055a16e443d40f991ce049407c42e980be018c43c887f120e223a13fc2f300ba0184032805f2a9e0c5c18a8e9b1b2a0bac1df88af044e17040208cdc824b09fc85c40ad8b5e186c34b409d813a049417482f91b32018402f80631b261dd40ac8221009202b4a86937129010ba604e8d99024a1ac419e4125813a0be402e92431b32055c0929371281d049617c8157024a1dcc1db82e90e9e0be40ab83f929624a6413388b326f50ba617c8157276a05dc4f7409d80ba192419f86c7069201dc03e82f909c24d9404e825109be372c174434985f2490c363807f0c92018403280632b123a5412886a4867f0be419f806100ca24cc4a6892709321f0c3e287f710764dec175924305f6092c5118d81048f091c49e433f80fe01f402e924318e60a7421f9012867b0d941e483632a190666030806500c60cf417c94890692094474a920b0c921b3436f953b2416192436686df1d961b3417c948906ba06647d99263067d0d76366848d0a350d266cc920b0c921b3436f8ecb2416192436686df06ba21341a4435d878e52b421f84a286930be4366833e867b1b34030805f00c612341a4835b067a465428b8e1306ba3ecc6c98d990b723b2a1aec6a3170d0cf61ad83490d9a10941ae81990a1a0d7c19e91011d590cf61ad875b06920d7447584b70a1a1a8c19e435f80c2017c0318fb31b2636642dc940c86bb10b499f43498d9a19241ad85e106910d6e366864926c90d560e788868693217449d433da912231c3ad86cd114e0cf446e84ad11e60c6c23084a52376179ca4f888907be285219fc64929121b7c3ad88fb096e23aa19ec5dd22aa23e447b805f00c649443a98978865f12d42598868864b15ac5eb415f82be059474f41938c7a10e421d8192863b14f4189c66900290c3e334807b29e608d217bcf1304bd0b068648266853b539401941abaaf606aa142c5c51aea172210dca2f1631036e740812701b5084e79e8f4f064a3b020e6c6530cda204c40c87690fd635f415e41a58a46164436a41a3a15a0dc4983417d99aa1a920a8c9d30b22273a07cc0f9041608146d1414d88e211d460b40db825e3932041c4b703a61754160403d810600f45af408383a6020a067d3ef253102865188e388107073c57d401190720dd4008402b858608d2008c011139e11dc6254011810620e41b7802b029a1a3c008807b014211dc32a863113390286041883906de004403d8595178d020e12185cf0d1a004403d8f7b0df900ae05086691bba0c6c23480830056265c2e880111bf502860158c6c810700ac6368422805700ac1b786691bba0c6c23480cf0d1a0734008c01106de20e2015c36f0845004641c8c6d0142054406d84ad08d600ac008869502fa11dc4708bc70f7a020c5e2865118d22f320bec07b133a266432a92a681430dbc050415181420dbc050837501b612b45f340db81b600ac61e8083029b30dc23b89c081b702841ba8c3308ee26fa050c29d095a12ac5dd80cf084600ac03d80a1095630f495340a19802195404140118142004406d84770caa0534041895e829b12bc23b89c281b7004406d84af1871036e0508a052b7e2792050c0110142036c0a68a3f148612b41bd903e829b036c25d84af17820dec61940dba0f22fda050c01108de02842578c0d095e2a841bd8c6a814328e4550837b14b50046050801112de033e1b88bfa80231a546c494d7002102861b78c6c80571194235807b0056028492980ed16ee) (q (ReplayFast.packedGroup 6 0x76457942419d520302046c24100f619c404684970485090603d908d15ca023211ec0df17e507e60ed837d020d06de0ef8306835f06bc30e862920ed017602e905e81130174044419980ba1cc2012c05d0049050e02e87068243017437f411980ba1f6a06ec05d20e5030606e80c10b3a14a4325866706ea31d408c824f27ca2a5c2f480e915fa0484730894b1f023f1c232846b20763f9cac1824b03521be2090c667018201ec0a9859d02324f94294837918ea093c54b80e90c96153457e8cdd062e07e488489d920863b3208cc66701ba03040a98c7500f61674294864b072e3f1c0a181eb29f50376060807b02a61674294864b0cce06646bc94cf27d61a8c94380dd072e050c49781f70f324b3c20840dd9af214a4351859d27d6533c1279524818308f42ce81211eba06dc08c83710aaa03042038375074221d4a078fc71eca51343c886f101ba019c48c89011b7e11c45cd40dd8b3a04847ae8555036e0304203823d06e2503c7b2944d0f1a3f64294824f0c96199c49780dd250d03062ce8121047a3d7412781b701820ea211ec1210b3a09049f5412180ba06dc2ce85290c96199c2aa838f0afa0004608823d0bb656f49f58375072a03ec5259287217a3db40908b671e72031c24f82731ef23dd48838ea0847b0e5c2ce8119036e0dc4a4f8f65072a3db433385290c9615f46088fc7047a261c0338b1b11dd08f62ce81b70afa04641ba83911ee23f1c33385290c96304411e88fd154e2a7423889d8847b0ab42f6852f0c2506de08c859d0cce4f9402681b70a5216741b8864b0bb656f491380fb250e2fd47da41b786e2527c1cb85290b3a192c7e38943250e24bc0a1c0e915fa050a08cc1b7047a02142ce824f1eba04647b88241018316741d08f6d01823d942068e8a81830fbc2aa944d06a61e243c687950dea3f641ba859d0a52192c3338c7501ba24bc83d8067092236fc1d78f4b00de030206ec0dd01d22bf47398ea11c36059c08f811284831674294824f06e2192c33385db2b7a3c6407d836b250e24bc66e80e915fa0f0c1428e731d42386c5b390bf023e08ac71e8dbe823316742948f5d049e0dc4325866708d600441d495bd06d60de4943892f19ba037407485771ce63a8408c8f64847b06dc294864b0cce15f4a7d41b78a5216741b8866727ca01340db83971ee106de32580112b7a489c1bc8cdd1f6906d60798588835b39a4720408383a61754041862d0c5e151ca3f825483332c7c34d918a82d7175c2a141319bee2e7a080cc790013066463b8009020230345b6813118d62aa40e98b9718de24a44e1836f02d60a8c529806301de536a080cb6d001204c46358b9718de2aa40e989c301e6040416186950eda1f94031410180122db40988c6b1552074c4e1886718710026363865d16da31940048c6b06ea270c606867715ba2e7a004cc6516da002463895670202122c90b858d155206ec5268bd50ee615a2080c00918e2173cab38c65181a2db431289c2801331945b681b518de148c363865d0c9204040d6848b242e163455481d3001206ec5ea89fb0e0a0bc42b481a5161500263488008836b1b1c2cf84e4835b1b1c32e86490632529453d82dd02f650b2028c0510005066658b8a570332052603d814883330dc452b8313020e072c18c8b0b17aa2e7c2ec8199187a023440987551bee08f4176419996da31942598c3908e626ea0a4cb6d161653cc635411581e6388204ed03d2531023e03d896280f3045404740658d9e0b0a031c591295d01865a28a1100de2b3a02fc12f0569017602e8669046a019402e8061102606640468653127a027403c877d035a0c9c17d8767029201ec338862300be018c0db81cb039e04e44468479110d06b60cc80ad00f1052603c805d00c2204c046865500f62434a7988c080f301740308813011a19541ae88a880cb0174030881300f101860328061013a01744fa8079835a06d404640658eaa017403c824104d60cfc03281490109090603c8241114e0d5445e424180ba072c04280790f360194174827f116101e603c8241116a09fe46381d51275090603c875500be018c13582410bae24ea03cc75500ba04e40e5807884d701843b4805d114609ac15e41b58caa247203cc19900be018c45a8c3f0191018646381b506ba017403088150eaa0274320805f00c601e4083893b12f222942ea94a7122e24f450688ac80f31d540e5807906ea09fa03cc05d0ed20af431687e100f109fe458833f11d106d61ae819900ba018419186690369018619e835d00c101e603d854480c3019413f81cb00f201840a4c1cb0eaa066402e866900be018c11d829b00b101e63aa819900be018c453823b0536221a032c7550332017c49d8065114e4cd4443406592761d540cc805f00c601844bc933510fd018645288a300ca01843df920d115a1c9c04e805f029201e4432433d903a1e0c02e83cd067a0d241ae835f020e24ea1afc0610ed21d54393819900be072c19f88a302920b0c7e6886486bb490c04e4349879a1d5404e805d11ee041c0e5833f2486229a19fc05f00c622da19ec79b05d2027402e807b067a22f448294f313ea229a19ec05d00f61e6c17485d5103a1e0c04e819900be018c3af84bb10da490c3eb88a701da241c45e409d867a017403d8941013a494219ec94100ba01ec19e809d8fea) (ReplayFast.packedGroup 6 0x193434f81df0f1e47d41c083e30581006610680c8800f001c00c80690052019c97692de813f192402c40218c96192432680211c862ac40e989a51899001e35086990c9a1a7c04f8007020a023c1a18e6302f9023e06a8360800f027c003808f0276035432482e1224e35140758cbd2b5a380406c8d3f073e0e9c69d8d3d018e09ec84c800081b3192c324864d01b227644c580c903a62fea075c64905c21634325864d074a34fc06c89d91316032403993f317f6073c42540d98d421a6434f8127025a3384862817c811f19243268343011d027e00386990156193432486a1091e377404f8d3e811f06840f68fac800f001c04786490d42027e170833105cd023e03d8d42800f18cc00380b10166428c0478343066e579416c408f800e428c32489d90d421a64047834b02f20a42047d0a306621a8417340078c92027c3258699000e242406c80b70566023c29f8249069e0a5c1aa80eb1ac60d4c28e84d284931a64324864d072253b42038e5b0491023e32489d90c9618cc35086990c9a1a7c1a183371a8649cc61580f302fa431416c40078c92276404f864b0d421a64326869f000e0364159808f0686350c67f927318564fbc187408f813e001c06c80b70c92276434c864d011e11ac15882a481b3192414082a705c20ba2047c64913b2027c32586a10c9a02dc06c909327de4a640ab811b011e258c18940d98c961a64324864d1a1a34241a7848f0722396ca764007800e027e324864b0d32193404f80a301aa036475182af05520cfc15d89d9121233a419e812921c6333215dc64b0576259c03d86a10d321a7c67b8d610252048c66c801319c90aee03d8d0c855f035404f864905c2350c157807b13b10abe32482e119de04a414890e3169907e62c3834e800f192c31a86330c9243e488882af0576001c1a740eb8166028c05a86350d3e03ac0fc43558c6a1a7c5b943538c6e0efc250434983aa297219fc64b25ce25140ef433d8c9619340948123198e033c66d429185223382189c12319910c3e94c80f302f9023e324864d19ca023c66342e98c66434a15dc64b0c922a0a14bc6490c1a1d146b24291824633ba139c649069d08e664b85eb193d07e65c785c281e303c452241d997622e4c0d7d5691d9d061e0e98e0481430284344413983f2192c04c8665027207647de41038972040a05fc2ad1dcd026e0e9959f0dad026652b866501320a4418c95c901361b0413980bf1d79026e04c8fef0cd21a7411c409981360264295864b08ca199404281cb010206bc31f829713ea43740c38eae852f02344098769010a072c0409577058603dc15e862f0132119433487ab12b61122148c24104fd0a163fe86910d1a06bc5c2427f9fde295c18941e1802239c204dc0992aee026c187808113ea078204dc07b134a026a04cd5770131052618d8008813302640a441e195ea2bfc7cd89fc829302344098a5702921a54040852d20de175c7188af48293295c046831b1026190454387fd0d1e052204cc37101020c1c52b86c90636199418c86c104fe19940f088732b8e110c7fc80992a9509fe52b83070396199413f831b0c9606bca9e852b1d5e18fa13fc31b209d06c60ef81b0801f003c23c959c84e71b0c20986c084d7398ca98425580f6026e52d80810136306a121c5d314c908762328dc083b716844a541af80f606ba00fc01f1026023441a924305e2178c52b937b1fce0bec10781db0486087423294891d09090e9bd924314ae3f9c00f8813011a090a0edc01f03b63f9c9bd8a571026023492182438486166c61542438a52199c13541db9fce083c9bd82fb14ae007c409808d106a490c0ed8465043b35dc8368c2d0d5a4ad430c861f1f7230820edc8df20da328c95a8c2e803f490c17895cf0bc61fcc121801f1fce083c10e821914ae4dec17d81db052256446128b531aee41b41d585ac83b72b2c12a81db291235dc8368f5305761ff45978a3c83b72e642328c1704e617443fe861b03b509ce5db8bbf1432195c2f581891f4509565658b85146e0cfa0edc7f30ffa16ac3238b510bd62d6200fcfe705e2552c107825503b6041c921801f0792090c174860d20da09cc46f8bbd184e0a5c60742739aee566c142425584fe09cc29092432b361fcc1748fe7041e095446f8465067a0cfe3238d770ff90cf659b8b8503362d2a174d2432b360bc42f182bb1aee522414242bb977a309c7a995c314750a162328a670ff909fe121924305e2023452b827e84e7090c92182f104e60234aa5827f90223e4c320959b04fe0a1413f8693182a17444c28bbe850b1fcc3fe8bd124fe0aea13fcc2917fe2614605427384861fcc139863b0cc219945de8c2719463d4c6178acb0ba216a43fe83ab094e2bc2139c2430fe6573c325863f04e6191c1428bbd184e1a3413f8c0f088210fc14e428585e2573c2f1864b1b423374acd8d770ffa5224232427f8ba243c2139c64b16ae2cdc5a88b851b42149c66e8b4b1cfe066a121c7bf2b9e178c32586670a52090c120827316ae2cdc2cd80fb248633745a48b97181a2e1498e8c1684e7178c13981db1af109ce12185290cce1fcc3b495cf0bc6192c66e8d79039656a492182410a52199c52b937b1fce083c12a859b04d70304162841084ab2ef4613819b181d05ae0ea816a849f1dac317870c8497188c15e89248487))))) (q (q (q (ReplayFast.packedGroup 6 0x57140e5830706de2a5204acb17173e31dc0338b6d012a02ee330894b0b4231aa04aca53012a019c58b818d0262061a04fc5a1012f19844a5409598ee294c5b68b1700ce09dc63580670d9a0254003853d0eba0a8a04ac09502021a2c6068c39150e531a04ac0670d9a0404345866100c238e40648a930b1a1b5a03cc18103a101c658b8b9e80db2c5c598806709de0c2c804881d0f060ca417d90bb29a208dc9bd8ac680cf019c63b800916da294c4e180ef162e06a45cf8c65031209842718c391bda11d4082848b1d9d019e0048c79162e294c632808d10361f6425a8b9f0312491c61c4061800e1d72022c1150fa900ee2e7812a8073204c40e87690f060b0c09e90a88053001c17886652a920cbc31f40218f4e050a003c64900b2011401c8029004200ec030869f000e1a8432581df0e7e0074131878f27de1934a97820d040234746908067019e333c09683a51a3d019e69085550c9619341cc8ce31daa346468d807f220604243c88067199d0186022869f000e1a8432580290076077c39f801d04c61e3c9f780390aaa00843268d311a2254bc1028d372b720e946718ed51a6634bc03f8061220604243c88cd100cf1bc46294061800e192c326812d019e3342022c045037e012c8fa40458052192402c803b8076081c1008cf88077001c67d81ff1a2100e601480070c9619242d1834f1a6e348410080588053001c32586a10c921a7c01485a3069e4b6c69b80390076343412f820714e900ee003864b0d421a7c0de80c68073192c11581df000e34dc686822d1a4d00a6014803b0c92192c02b4029808a00a42b880c9040e00e4686403b808a00ec06482070072340a01dc0450052155401080070d421a7c030856b1abe00e41338d0d19c600ec03880671ab1018602285550042001c350869f0072099c67180611a0e355401d8c4100e101860308d0f1aba00ec0388067a246440a030c2710192081c6828cff1fd60b141658d0102da336a022c0290aaa00840038d371a6215c42b58d2d1a72018465c8d29058a0b2c6958cdf04fa05b47f5804480c3001c01c864b0d42192434f806d04ce015e58b8014805300e400380290c9233ec1058058808b338c6974039809644ca014c20d013d00861d08029007201140108d56808b001c6998d090d421a7c67183d700ce099c6618307018900861d08039000e34cc0148d0900760e546a6802111b2155403c403980420e5402b809502a6001c02280610072025c0618ced110a09cc69a40398d4200a405d80210b1a0e541d0954d0276034c325864d00c244ec0228057012a054c3248039007601c406c86ed0e6e03ac09f8d4f165a23346789137084a377209fc40513ae10ba075c64d161100e61ca864d1a06036401c8b09199902ee0308045005200841ca80bb012e03ac6818cb7006e0362075c69f000e1a84133864b0c9a44ec324803b00e21ba437a80d9197e08cc89f813b1b4a0c1c4ff8cd681b3192c32480d911b1025e0148021000e192c3248d2d19f6082c01d80d923fd0186324864d084e3772022c029000e01141e683d707c6341469781ed198101160148021072a015c04a83a102a61634003864b0c9a0184069954d19c6011409d8d4b1a0a34bc1c0803b00e20d4437386ed0f0e1cdc9418d5d080e10bc05b84ef112e05748a98cf280c3192c326913b0052008400386a10c921a7c13380971b4a0c1c0758cfb1972334484f8061069227fa075c029060e1a7c00386a104ce192c32480eb121232da075c021041a00a4183864913d5031632482331651025e05d80070276019c6828d2f198208248ee90af227d019e3508b6f00cd02562c686350c660a3c2c080ea80f303ac01040578042163432586350c6619240fc4021874200a431a86330d32192434f863700ae10042038405084a12842e186bf0522004426980211a15015e1488095005201e41ca83a300ad01c6103864e80af001c69b8d0d1aa2081c062803b00ae1b9c37487870e16413437a944d2b1e3564690876300e20a3468680071a6e025c06b80d319ee331489f813f19cd025e03481e5238e23fc6b18ce501b63a246734079872a058c0148d0d0aaa025400386330d4200842138c811b3a01e40bc9189232e025a0b1c55502f9025601480950746343204ac39502c61554003864b0d421a64324803b012a34b46a88d47040e031413780570dce1bbc82687652b1e34642b58d5303de09246928d4f00d20a1c442834d034233c204ac03b02c60e542aa80070c6a18cc1d18d371a92161ca768207018a09bc04a828f00ae05c406b86e71ac61e1c166944d1ab105c60b8827a85230e8c6b0416382c600a40be8d631a9205c4686803b000e34dc103826f018a09ec1ca8d5080e301c4693427b87f60e32038c5a500e109ce00380c5017634b42b1845b2b323342124c17107fe0e320f6c2070d664e5a05dc007018a02ec65c41638d4236cc0b141a1a29608ac00a417d8c9619242d14163872a0e8c01480071a6e34346a48d51018a081c01d8095110a143419a8057079a0f8c3748cc50dea4e5a04ac03b000e34dc103826f0c961a8434c864d0d3e33dc0b1817d07ea3564671835707ae3314763809519b105f60038d37018a0e320bccd231dbd03ae325827281b315541a740c78e7e077a033c64b0c9a0d5c1eb83808053012c003864b0d42) (ReplayFast.packedGroup 6 0x1d54624881d0f061da416180ed175a1f5c535402b81a600ac02883750ca21a2c03d837112de4032069c051005601ec84688111f26204c3f9868b028a090400f80d31cee29940958a6281a701440a2801f010200ac34a81e1127e2922015c18d00a20dd412581070396194403d81450022020401580d30c06007a015c081012201ec846881d0f06204c3b486690d2a35dc015924501da1f5c4c9418d831a092e1b88050831b0144137810681330dd4028c24b00a202640c6424b813200440a2825480a3051464b8099028a014400d814514b612e42964099962e19a400a8099011a20743c18145174a553c17d948b0ee902660148145193e366c03d814517ce1d7c25b801a805309fc04c824b2aee00a4143424b84e60264abb8287039619943348a99002208d4120808d10261da41258aa100121a3ca9e94a2850f0dec1834029ab9200a213ac445003509ce1bd809884df0bcc2b79186828b05142ea808129ae0322134cb17172105161378a57028a2fcc32881450a7a09cc6cd8bed0a4a09a40404273a48609ba0a2c36f0102023440e878310261eac13785e504e60be4985924901da16240e58855120608649bd8775062e22cc0a28429076e0914004414582fe0a4c0a2832d173109ce1b78e630102023440981d70b1109be58b831c836f4ed4004419582ea22cc56f418d86de06da048c6d101220572034c6471045006e00d801f18360146625868d06de366c5f3805100d2327404688130f7e295c64f8c6d195a0022034c36f17ce312c58b9025172e2e943638c7f1ae22df425989cf0c8e568a028c36f17ce32540288661032a2df464f864712a600246218f9880a332546cd8c9d011a204c40887f31f26295c0958c9e803f006c178837500d2305c00f8c230a4e0144615807b011a0264329881310322044616906d0fe61fac7c98827205e49fc2af86af05f6174463085b11da501461ba801f1846573c2d0819514ce30b41b8826f00a1007e120837118561d1c00f406986ea027c615824106ea308c1788c2b011a02644098811185a1fcc7c9927f06e235da028cbbb12a60022014c54f0051006e64b83751849000e24692170732485c190865d00a2401c03490e30f16046c00b801b005e152c2b08003070101a60289007242e0384028865d05b901460c692170746465413a8fc1242e405415682c7058a0a1c6f98bd3173a0e8c2d08297298a136c18f82fb06420c6c00486cd0cd213bc0bf88af06561df43d580690fc601446eb830d04e612ac21a932280d301a44278da711550a5e13a90151f820b1416382870cba1af441f80c9055a37cc48a8bd3136e2de40d64291959a03dc57a4287a42e09d48b3427b93da063a13bd39d24e2328213ac6cd091a09e40ca42739cbe37cc1868d6f0612394c4ac426f98e6261a133c2f1015d001e003830484c3001c17b425f800e09d2124c0070ab108de0038a288467001c2bc40af800e02ba116c00706b1089e003935c843b001c2c94205800e53ea00bc007002d07e6003885c83df001c16441ed800e1c120f5c007103d0796003871283b3001c16941d5800e44d20dfc00703d5069e00382e28343001c2b34187800e4a1a0bec0071d3105e6003932c82e3001c36f416d800e30420b5c00715f9058e003952c82bb001c917414b800e4b420a2c0070681050e0038fd0827f001c28a413d800e1a9209cc0070c7d04c63218eda80a32e5c02841099ede04bc7644101953e323a07cc5df2b9e486c11081a710fa31ea069cbbb29fe267a038c6610d050026004807080cf12345b5400996da00244e180d30316019c06481d50bae42a45b2877e81a7002403389c301a6075463280f9181a03cc161876d0fca19844a5858d109103e6069848900ce075429e822b13860c8c3308e390b1a077c09882ad11163bc4075c77d025e0cb205dc44501e60872033cc39138602ec033810115da034c2458c0c817703ac632406781d6319400481d70192270c07581010d4e138c191806701760be4069958d01f2062c61c84751d9e07644068f4d041a08047c38f2d0b3e4b2a07ccf0708ea30e205dc0eb0176040435389c3160e2c142718af922822bb423a8aef01f2210c0ef8f0681f3122c06940eb9616019c17c923d000e034c366806704ea002408080d30cc2252c2c68b9718e2063463781d31c5902ee29e800980122c2c0698c6b0176237c03340bb98d631940808375138630345768c388013034c63585a118d602ec0048c7904560c8c03381310192042c2ed852b27d603ec85e954f10820bec2f48d671b0d02ee05d80d281b3073c14d86471c063ec2069c0d918e203e40758c7700ce034c1b882f9011a20447c988130fe62f542e8927f048231ba07cc0eb18ee019c0698371020e2c5c17c85e3202231e42a7813881d731dc06c808d10261f8403d8c71282231aa06cc0670d62034e0388c7700ce2c5c098808d103a1e0caaa8326818f0ddc07c40c58baa1a2c852829f044d030e236882c812b0bcc0cb815680db05ac29187cf028a0fda033c9c3012a019c036836f060e072c1ba8a4f16d253a4046406d94a62db404a82ab1819019e03880950202023440987270186281c0c0806706de0b3c80f8b4b029611f403640678186025403d810100ce13bc185868b1dc618c459d40c394a60254080808d10261da415580ef0586)) (q (ReplayFast.packedGroup 6 0x3e9218085039a0784007864300ee0a4436d823503ae2d92042c235010a037c0888077020604da088d24306e2034a042d243010903466dd8e9d02823852063c5d1175102de3c195a480df01bc156823b1976043a00fc53d2486007a042c12b0a7a169413a405780ae176c002406b979e01ea002c057012a00141b8824a800b01ac06f8645000a12ac34782f305ce0bec03b8b17031a08ec7d8406b846a01ac0a3809480d702540358085049501ae002808500d612b40c2408586f6015a035c0050d1e01ac0768dc1046901ae02b807705e60dfcad0405980d60ada02bc07700ad014601481b7056e0aa4a0740418d3601dc2ee8098806703640644005a52e0bcc09e8051010a00147cf80b700820a8c17382eb00660a24800404185e6002405b8f9f00f6141c28781550082553c01980e503de079c13940098c7a214415b400580a20214179813d00ee001400482b70a1e055c17382eb1fe239440688c0500ee3fdc10e8015043a55dc03b829703ea08ec02c8e111ded0016028808505e604f403b800500f6307c287815705d60bcc3ce8ffb118a0b9a002c051010a01dc17982a505d654941e282231ff6225c0028156810b0bccabb8077055200241d582af08121034173812b010a549417d81d504de543c07a405185e604f4abb80770216031c02882af00120adc20990c0818f0bcc11282ea80a301dc08580b705e63e7c06380412a9e00cc1758051180e3942063c6d3032e067205bc2a505560ada04ac08100ef55dc03b409184a24af2045c4ab01bd01de9bd808b00ee4a5c1798b6f011a0a7401880c6811b00b4063407780ee022c10c800f05e602342f2807f0eea04fc0ac83e901da0eac8dd9243041e04ac90787f50f5a0442046c08b01220234139817f04320bec03b800f1fce490c107812b0a4a02543fa87fb0f5a1e0c05b8111848a037a05bc23501e60ca45cc408d868a03b4046409583360612046c21900ee08fc11a818501be12b44da407785e601dc0ac808d00a206dc584408d81160bcc03b81572a9e067c04a407781164a5c179807d00ee02dc1548111054e0232088d29700fa02dc03b8094816f014403d82a50539025604582a91ca246ea045c2f3012a02dc2f2807f03d61b4c1a389e1011502de58b82f30da605741738219001e490c121809501ea0bcc17d91bb04a2055c0ba80b700124dc427540b782560eaca87826f0cce089c9b883c4812b490c10c800f0256149404a8243028a190c0c283ad2a3e3f9a04ac1eb0da607ac179877506760b9a045c07f012a1dd404582f5022202dc15980088433086411a86470d6204ac3468371010a06141d684ad10521f14164849503450b2652b80f48433295c58b929705e60b243a886d3054e0aa4287815700ee02dc10c82ea85930bcc004805100f601ac1b18b6f05390a5e17982eb05ce0a246d9863b02163fc40a482a9112e1c82141c523052e0a0a15ac643175d048e014845880bf017c15a81231d050286a2380a0858305dc8ec4145895212b40a242bd8562002215dc49109d90ae624884428013129400442b7894e0022159c3b700110ac61de8008855f0efc00442ab87820022154c4d500110a9e26c8008854b10fc00442a388820022145c28b062108ce0018582830f061c119409388e2024a044c4b101110a7e3539114852f1a541b34291852e0dbc1484297830a12ec09b429181be12e409b4287820a06a44ae88bb1bd50a1631e902a8287050ca2c427f8b2238b2007c00f19390406007810084e7003c4ec426f801e328a12ac00f2889092e00790968487003c48d4241801e42d211fc00f20b908f60078c3a8477003c3034239801e258a0fac00f0e8907860078c62839b003c85641a3801e316a0c6c00f175506160078bf0828b003c5f04137801e29a2095c00f1951041e0078c8e81eb003c65740df801e30aa069c00f260d0266007823f2aae3272046d325016d021600781a28103003c594407b89460022028d4b1001100e611c8c94805310e4004401197ce12cc63f400f8022003c01480850d6209ba014c00f248600a2008c00f2486020401480510192073c04688130ed20b0c15e82b70572188c317881d0f0620447c987bf0eaa01ec58b800f0a56176c00885a50132034c1e6837b0e760c040048a87007229ac50b81f50536565485482fd05fe41ac0cc823b0e3e132a01cc0c9039e204c3b482bd056e0ae431782c3103a1e0c3df8011001e03dc07a8c23173230b4aca90a900720bf417f8185093612742b681cc81a7014406481cf011a204c3b482c301320af4314881500f619041ba896f047a1d7c06f90dd01ee289a04cc00f0bb614ac0088085151619a409b4051802203240288085164227f41bd81cb1af60a44a304051860e072c00880c9164227f46bd88130ed20b0c077897e80572c8414d8ba68023004412080298cd2015a008d243001f2c5c3348029002201443698ed10cd2004401582350132003cace8e710216090c4fe40998056034ca9e402b80f600ac008875f01321192069c37b00a100ae008808d10261da4014805101921904ab2819101a600ac3fe837b08c9034eab2808d1026190408381cb050a041c0e58a8d16f6034c5f9401180a20dc4008402b8c521a34593955d28350046028802900562fcc87e8107039600445c689bb06ea4012069c08d1026) (q (ReplayFast.packedGroup 6 0x146a189c01524c1066e0e6819b271d00d6322864700690c460f7830103e90c3e00d8a34861b062c02b430b83b20bba143c18f12ce3bba0d3cdc3034d0a06140922503f5031e58b8286800b2c5c063400380060012015cb17005501c6038800483b7076c00240a181420012184c35b000904ce0998004860f2c5c5ee4305962e20320d5cb17035509e613c8004809f2c5c0274191962e06420c7cb17031d04d609a80048467001458b823286032c5c51842fd962e2bda17bcb172a0d0bd658b8b9285d32c5c77242e3962e2ec2170cb171b210b6658b883085a72c5c85142cf962e291a166cb1714550b264b48004857f2c5c38b42ad962e4042155cb1713b90aa658b8a76854f2c5c7ed42a5962e4612151cb1721110a5e58b897a85232c5c4ae42899d5a001213fcf95000909ee426800484eb2c5c2bf4273962e3b82137cb1720cd09ae905800484ab2c5c64942519f820012125c94b0009091e58b8912848b2dd40024243aaa60012120cb172b0508fe58b957a847b2c5cab9423baa1a001211cd489000908d690b8004844f2c5c9b84225a04a0012111d007000908767e380048433123400241f59f8600120f7c681000907b633d800483d71b1c00241e78d9a00120f0c6790009075e33a800483ab198400241cd8cbe00120e4cb171731071e58b8a16837b2c5c5d241a9962e06a20d1cb171325067e58b8ba8833b2c5c5d3419b8b3600120cbc59f0009063658b82ac8313168400241858cfe00120c1c687000905ce342800482cf2c5c56a4157962e2b620aacb171745054e58b8bac82a319f40024149962e35a20a3c2f902e2056c09e807d24f5025e04b8004828305040a2c2a118b9050626484bf1921023e58b808e826f00142c6894a8227006c51c40e5803628ca071c01b12ad034658b8b9c808f2c5c8f04043962e572a01ac01b140500ce0e98a1c805f2c5c0e44019800a00644c580c9028208ac178802f0b4200cc0e98efb1fe6078c01a8043008e36ec068882a806700644e7402f805e00cc7b681530032032409b898702a100ce002865f0b3e2e5c74e81450066006409b937b24863f9c03d863d08220b4473680e302ce4354089402f800a051400c802f172e04dc019937b054601ee03d82b7081606ca017c005005e00b40a280190cc2019c01981370546490c0f281390a7603941ba85a11c2a01c43438ae91cc505160028f81074a3f02033c0670009050600c81368067006404080328033001458b80191d8a04bc09487e71ed23854246848b01ca466c94c8b3d0282438c7a88efb1b7604ec8518f41040e418a00cc005162e00640b990c51c2a04b47b4848d0352001458b8e15025a3da424683a5130601c200cce6d024e3da41d28005162e39b40938f69091a2e4c7a080191ed9050658b81a9020a3b140948e14827f2dac0024137962e063c6cf412b838e097207fcb170122048c0148617014e077c05f8fed06d20dbc0648a3103220ab4088824700d639542908531024e05444ca898113a225946db89a0817f2c5c0c880be8123122c0024051800a00a402882f900b2024434d867301fe25ac2a892d3025503fe014805105f203fc02c81430256052c7e5412b962e374400a807a81230144048951080a30014366920b02e20142092cb171922062c5d64111962e077c0538191055a3bc2048c029036e0adc8dd840b0e9e0242087cb171665041e58b8e7d02ee0aea036c5910d1601b200dc0c9000a2c5c0888b990036305c366800316aa26a461681810d16027c60d810f020e430c0308af4813f027c002401b824a2c5c5cc818900361df43ea832905f62c5c00284ef035204145cc81890cc2300473189a9012a05348108f151bd612f4616867d0d85006e58b8b550ed2398c62c82c303a6490c00d4125962e2e640c4832d0efa2d5458b8b99031213bc3b48125162e00140d481050b42398c6f7820b058504961358c1a82232d544d4811112de032458b80ef17320494431877d0ed20b0c0e98c1a824b001423286cd00c22c5c62c4111800a027c2324095962e398c04a410f83a6398c6e04107a6425352080c6570cb2314207ac4c3190d037e0928b7681a705bc622409983a6219a04ac1a91ad232d2045cc89192209fc63f408181022c944e6408189920202043cc9100ae276a040c4c1135d01de0029015031e001480a8bdd000a40540d480c91ad2001480a82bf00af11d425f8ece804f262c4b38dc0801f001480a82ad13da09ec4b38ea7004e3e52002c00506ea003a020c5d5210d003e58b800f000a0dbc02b403f802a0b32019ce671ed500560589016800b2c5c11a800504aa037c148803f1369003e0078014800b00cc07a805700820012019c235031a037c01f868b012a00141798041030a12dc019406f88ca12ac0a4403f81a600fc1b8800f047900fe11a81a301be00fc2478465088e01dc082827327ee1eac3ea807701e6041c0808137030612f46f59345035100fe0a4808b00ae1b240378239088e020406f805702921a3c1b8823d007d0206364806100ad01be0b881ed0131015e52b8185162e0444069806f012a015c03b82f3025605240648235095a1a3432381cf29f23e82037c111055a020411a80c9026e191c0e7810f00de021c67e41119fde08ea069c0d32486090203bc05700ee042a042c73f037a2eca035c06b056d) (ReplayFast.packedGroup 6 0x7402a4009800207540c1818d00420024017820503aa05cc34e85bd05d500260ea81730d3a1a6c09f8251082a170c7338008804304fc01f400184a207540c181110312008417180010c1a381c9d9853928b100060ea8021030604fc0128251006e12f4000842107321054159800d89920512000c037097a0084171813f00460214000805b001603741d58f49001a105202dc1d50732060a01bc1d503060e6401080b3014607540c181890222021416d80371eee03e411b403783aa0094088810100b60bec7e9883504a2008405181830312163401b8421011603e4841403783aa008417180a303060624088858d027e008c0428001004a0944006800b003200dc07c808b853e00e40dc89e680b7075404282d6807f0eac1dc800a804307540c183a3027e07540428251011600fc01081b305ad00fe0ea8183031204440b9869d0d36021412891890e46521c1304021811607540c18189010a008410f80c928b22c32010c08b016207540c18189022205cc34d869d017202f405f80290192044409f8023010a0004128805b004200fa05fc08503aa05cc34d869d0222060c0c4808b0162006405c80bd112203a4000813f04a20ae41b7800b0192016c0108217006d02f60ea8261029614ec09c40b1822202140588392811704448c0813f04a207540b982d309d6044413780190306062434d8023010a000406480bf1d6613cc05e81ff27de012c9ef82df05ae0bec04540bf83aa060c0c48111192a0a4c08881d50306163409f80231706067464381b90db902e604280b1819223f458681890f1d0216058808505a60b8c6014085817207540b9869d0d36060c0c480848173075405c8182816307540b981830d361a7405880b9832e4b6a058c26504c6065c96c40a79b2e1b5c2918b82804b0c740888251194a094409f81890b1a029c0648b8d193e324462e81d308da30b41b780250e8202c402940a7827e008a010c0010042016a012c25101920064154833502222d1c05c80a7004a000418e839d00b63294010c55d2719003608882a90042002c2ae83ab001a116c62840b983120c72053c25103be029c05f40b189f2008a02ac189036100fe628829508da41b2018cbed17e617ac5f5401d822207ec00e8031038a07540c38183005206241c040378bd20fb41d5811104a23d140668271019200fc00092db006e4efc79b82b1051a32ac0cf82ff053604843708214807f0804064400d8222094496383351e8a2d1c7bb8037001a000201bcf771e8a094496d802525964efc15881911dfe279c14f81cf1645003610183a31ee9002e0108111004609440b281f5001a4b1c19a85731ec6002c5c788d716c209c405c80d71b7a042413e803700aa1b9c0af8118801b09440118111004205940fa801904260874000826d0162002c60383131ece00fc205827d09d600340bd8e7480173ddc7b1860d0b6649dc444800a81630944088821d016200547bb8f6324ee56d40ea816d2b150876128821d002a0a3c7bb421d82224b6c0fd801d005a00c40ea817303061a6c01782df1ece2f3c7bb421384a2008c088802102ca07d4064821d053200041468025042600aa146c015051a3d5214cc55d18a2321c23a89d2843b044400c821d04fa032417d821300560a640ea82d68427044400c821d04fa09442ab855d00020a6410982c99eea06240ef82fd145e3bfa14cc111060a009213ec2511d923b0c00a840b01eb06cc07a84ea843b03242f4811104a2008c27e8155190e0ce416a855d043e00046ce921a83eb3cfc7a2840b180e4b1c01f8313036613ac00c8ebb1e923cec0bd827d001a39920b2c0210046116c06e8f3f02ca006420090411d7613d462240dd82220084011845b18a20c1c06e801902cb13cc62240dd8222094419a8b47004a00042ae805b0191009696d92cb03aa2ecc0b940218222008c1288f3d0042006496383350ae63d6c5a38f5f16c209c40128f5711ae2e3c6dc80b901ae3b0401b8165025e015437580dc804b044412892c71eb6008c01284f505ee3b02012c3ab066a09445a38f5f074607d40c1869b0c72170c19c40218046094401084fd09e60874760402181923cf40668251192231140aa8299004a3b0416483f1099a008420e42c984a208767ad8213844e1d3a012c0c91e7a055414c82d5126a0334128817f042600947ad8c0710fa3d7c0ea80f90306065c19c402587e2009486741f388b60c1a011c0230223065c10e402384a2008c7b78c07002a0c4cae68f730192044479a81f302a60b247b082b10b4e32aa0f9c25100463dbc60380152b9a0c4c7b980c902223cd47a181f305360b247b082d10b4e2c8c0ea817317664b2c7c542d182220ac2164c251180e102c01f8b5c8563171c2e5869b0c7205ca0f9c25100463dbc60380152b9a0c4c7b980c91cce35040ce8155021e0c7c2f58f71033e07cc1348189037606f20f9c2b10bba171c088d2db1f1503d60bd82c8804709440118c5101ea3292011c31f1ee2008c0648251005e09bc7c5402f84a24b6c192828f03aa0714005869b02e5008e25e82511ee60c847ac8023005e32642f58d9d05a207140ea8e6f02e6118c34d81f318a900be18f8f71031200bc34d8110805f0944017811183aa05ca017c69d25b6044401792d901090c8618f83991ee10c7e2c6831d83aa060a18dc4bd03ce)))) (q (q (ReplayFast.packedGroup 6 0x10f4347803702360afc45783a90b1a02040a0803500822f7c254807317e61b1431e80310136064c2e58475001a070c49b407381920b6410f80308083382c7358db5023e01ca01ac2bf08b210f408d8123044e0b0436281a9008200d47058e6b023e276a01ac0350321010609184ad044e0afc22c843d02360b0436281a90d1e00dc04d8977015a010401a800c815b00e40c982fc8083048c256868f0081026e62885eb0192312c62a81a503262bfa040c123044e0b0436281a902760bdc0bf808103e2374c249809b18ba1f4c648409b89920a82040c6c501023e146e2809b1efd025601684590c76092c1b780030246079c880810702ee0aec054843d06ee0da404a409b879e01ca04ac2f3053a5682046c369006e0e4c1cc8289044d00b61b48037005a0e4c1ca91a104f6089a000d0b10001022e0bc8000810b0b2c000407f858a000203ec1ed000101e60f0800080e3075c0004067830a000202cc2c7000101260a88000805b0dbc1b4837508aa0124033802d26ae09540db402d86de01ac15b8001055e07841ba817d00b20dbc2b190c5006e05fc0db802b045a12f43a78139005a02342e08275011e09740fd80ff05ba040417d8fd3107a03243c18e5f18ae0ca4068406786de0da41ba807100f2000422a804903c207b41d1802b00ce053c07e822d014a02a403e823e80e300041b7836906ea01c406a823300f207b41d182d305ea0b8c03ec2bb27f101e603c935680e30dbc1b4837500e24d5c1b7807983aa092c17b407180020dbc1b4837508aa01240f081ed02fa158c01b8007029e04f409c85e7025614ea033c1a9020e09ea01bc197006d01965c28d7f16f900f600d89f0806f019c0d482f300ca000401b803d03be019c18292c105dd019600082c505cd01560e480552a8d00de000803702a2019c0d482f9027a4dec17582f5058a0934177403d800200dc0328397007a066a033c1cd049501960e6824b0351016e20d822128da22ba027c20d1e9900de01b81cd03de079c34e81a900b6013c153837100fe033c0ac404f839a07bc0f381a900b600dc34e82f707520e3c0328c131daa3b1c03e804e80cb07340f781e70d3a1a6c15692070a5224bc0b5824080b700dc0e681ef0d3a1a6c15681e7035220cc1138305046a0dbc09c837710de064c309804c806f07340f781e70d3a00dc0d581a910660dbc5c38dc3027101560e48047815a2bd201bc1cd03de079c0d480370752035c023954e806f07340f781e7046a089c3a781a9060a1a741c78037005a058c912804d0572184c15e8b86807f053423d8c00806f07340f7818d0d3600dc0ef830b039a07bc34d803703be0e540c681e70d3a08d46e182a5007e032416c8967050e3bc472a8ef31bea13cc04083f108ba22e201fc0c90002370c0e681ef0d3a079c152818d104a00f6162954e806f0de40ee8d78805f38241008dfe805700bc0158235063204d412182230c7a068414582ec805f00040158235058a0384111402b800206140648037005655dc00181a9020a398c0178def0416378201ac2f9047900ae00080370192061400181eb08a6115c01588e7031a0bd40a38034806f295c0ea8bf920764bcc0df8134806b0524476402f80060522015c001058a09241114023806a006c25c82f1004601e400181e7015e0cca012c00303ce0bf401282671935009617e81810972008c0e84021803600840128181065a1df43b487ab09724c042a08b62804b00ac0c6402180360084012802b931600ac82b81028057079c03040258042041400d80350302334c25c832d0f061a5c011c1e70b9a0572010c105003612e400a81df1bea259c0c0832d0efa1eac980803d14dd00560008105060208ac73180150042063405680c903b6077c00c8df48043008400a8e63020a02b4115818d03520a5c6f24021802a032414d898b039e398c11581050042077c0c68df4804300044c5822b1cc603240e782c30ede1ec400a829b020a0c040c68cd312c2006c0e7822b09720e2c274852b027210c42274015802a068a00ec06501a100560648e63021e073c161876f0f6207240689329038d004e6cd825f15cd000603380010122025400a8013032e2d3c03840158026065c038869d062e0b34a698015034e090200ac013032e01c434e8317059a534c0fb831504e61a6c0608015044e00740ca856f03c50076000810b0a620e5c0f44015802600040cb80710d3a0c5c16694d3003a02440608f33168252347ce81d9002a4d5a00ec3a10001005611d85310eea042a009c00101220e94038869d002a004c1528094802b00041d280710d3a024400a8dc303fa0254ac0823c802b07540f2400b819200269c388670f66081c05b4001827e094400a80090002008c18e8189073a077c064800b00323be422f845b1cae3bf477f40198e86086a00ac0010319003601580c880130444004400b8002077c0c6803d060e3b9a004c1d503060e6400081d5030606242c6813f031a0064004800b001a0b247a2400d827e094400a80f4801700040ef8023031a13cc53f8ef903e63b9a004c1d5030606242c6813f00020634012810104a20024a9c801d0756002c1b782b3001a008200ec00904a2183405180b5003a1052010c68b0b2e119460c86db053e00e44f38fff01350076128813f1cce00040ea818302e61a6c0c681331b06) (ReplayFast.packedGroup 6 0x19c03c8375005a00ac003845907320e8c31e8001014a573c9738017001d0006033802b000e048c016801101560dbc01389df1cce0e8c1bb83990d1e116411283750b1a21bc0148001001e01dc573818d010a1c5430689f3052200e475f400180ce00ac003837708b221bc0148011044a0bc4000899080533fcc1789166804f019c01680110056001c055837708b2089408b82f30556056c000803104b6459a003c45500f20ddc0148139005a0044055822506ea009c003807b056e17041764027805a00440558e670052019c016801101560dbc4ef868f00f20dd422a817d06ee03b411280071fda0fac03b8ae7031a06b4013402980f20dd422a817d00ce00b400880ab06ee0dbc112858d05e603f497b82e7045a00ac02c860d00521f0402f803900664452018c86f06de0dd44c887150bcd00a601480c8805b019c016402980e6276a008c36f03d6079c038804906ea032401b8011006a00a4149818d05a60b8c2758031009a1324025810f037a05540e9847500ae3c1c0a4814304a6370c6d7404d83ce00a416981eb05c613ac0db403183d6079c0248bf3171a327c64881530e8212cc323818b08ea33d4aa34029802200d4014401183d603445b1801118b900a601b8029036e07ac0f38049006204940434031806e00a40db80c903ce0124264804b02aa11d40278030809700dc0f3804900220c345bb403783d6262c0d1801113b500a6064837500fa07ac0f380710092399c0148123028643440d680db04121f0201ac1e7044e00da018c07d009211d42618f868023079c3538031006a012c32c8375139e35c40088c7f0d56062c23a926a80970dd46254035806217a40118375192a312c01a8ae7070a366a01ac64703ce1a9c34589cf1ae20044ad18c7e8063032403e81e700921a2c29e81d300ba00c42f48023006a089c0258051133e2f7c5f5818b08ea0134a2c8eaa809701f4038869b1b363c6486d40318d1603240e9805d0a7a00c40308ae71b360fac703804b038101860f3868b0192074c02e8031044e02cc05180a900c22f7c6588b65106d018634580c903a60174323869d03ce012411489c9056a0c0c25682cd2a9e06dc43e805e80bb079c5e48b150baa0ad2018c0c903a600c401bc07d03ce012401b9041100100d634585e9004600d42ea8050806b2fac01b803480a301f40f38049056a0c0c11884b3095a321c014804d143d00c601a85d5006100d634e81e700921a9c4cf8bdf031611d426181ae80631a740f386a70d160ad4ab484ad036d008e0118031006a16342f785f10d1606240648051131625fc0d189cf18be1b5c03682590f9e13ec17f819880a300c401a80c9031200640ef818d004601f402e812d025e0144573836f00c237d47538105029e04f2030c035031200c40118051054604b4064858d05fa242c03a405d8b9a014601880350192062400c81df031a008c2c6812d025e049c0288e551bea4314753405180320bf493887e90ee20b0c020ca41021d008e0188023006a019c2aa85e9031203240c681df00323bc416c8e5f00821a8c00040419cbe01fc96d80851e0a171c4e38e590f82022c08f830504ea37e40a782388063008c01a807d04cd008e01a85eb0d1616345c280c9033e1a9c4ea8555031200e40208b2303a601f4018858905861df43b687e504ee1a546cd836f02e23094532805d00460ce2018c0350bd61a2c2c68b850192067c35389d50aaa062401c8041164600c40778a6500870be417340418f9e04a414140318bd600d406482fb170a191c03e858d0aaa1a9c345819f13aa062401c825916460bc40208c250fba01840184041806a17ac353819f00fa019c345836f1d7231545f689ad0796048c0288a64806b02042f585e9008200d40218b848083020402085550d4e17a483680439082176c29593eb28f642fc02180fb0836077201ac081013e155435385e9006a41a44e489b7011221041b88221216500d601a804108ca02042aa86a7011a0ce46228f0102dd017602e80448103032404a8591010102560208035183607545be824b139e119463f808d831611ec02281150d524a32040c097019201040408b771392074c0694081819200d4345804108ca0694040808d13162b345aa818b08f61b8c70b8aa2811b032401a868b008211940d281d30dae02349218c5e811b0234022924315e901160c5847b008a3912046c6a90986403c60081b50ef9020602080c9006a17ac2aa86a7007230940ea89e7049627540e980f3067216240c5847b0efa1f54722805d8d52403a020c0c90bd61554353868b014201741ba836f2486279c01c833900822fb2039c68b139e262c4e481bb133d017601a868b014203241ba836f01222b9c02e8b7d139e2c6463f80110c8e517a02ec0c90032077c57385550b22029c1748f09162a0b6423a82d4806b03242f585ef0be21a9c2f481d50496067c08781a302aa00d40f7869b00ba0dd41b780d1037a130c23a859103a63e1c7848285028501760ea81ef0d3a092c0aa81c9034603cc91e82ce806b05540d1846b012203440e4846501e200d4aaa81c6808316440dd40358186140c93692670196058408e805c805b00b4091836f06ee0da41ba8037011a025411383fd006a00ac1704035835200d40ba954e806b1164091822705821b140d482ab127204ec182836f05ee)) (q (ReplayFast.packedGroup 6 0x91c8fe86b100d50036006818d2362010a006c005019208640018e09005e003496d807f1da5005600b80f308e200140648219002a006404782751c1200bc10392cb1bf1006600a801700561964002821900060c6c12289ed003e04340494005800600ac011803118a20064002800b18fa0064011801701322ab2002c00b0986005c0228004803300cc011801b003200940c5802c8063000c4e9402b800600ac65240138062004a000c001050100ce000814c8053000491240278002033a012c001182d008e0008464804300c4117401f8002112a00ec0012919006e00081c880330004187401580020412004c0310279001e0008c22800b005c0de80070192001400080310392163412b81f9038d001e00081bd0392005c13480c9004e020a001c003000e002c0de40078002005c06480030056002c00c800708ca005400d8c1b19060024627401b803e006c23d8c7e803700040118465022a20d4aaa92b4802b00040038019001600ac00a8017000629540728a5f15da290a003c0190016075400a8017000e000c52d803105f209ac010801b003900860188170803700c4009801b210a007e0008c1a803700ac64d86470ffa01a464b883516b500660058028802b000409d800500ce006c001800b139e005463f847b018d00560008003002e04ec00589cf003603dc32380250041001e0008007002a002c0008007007a005c00189f701ee059c17e818d020a25f401081a92bb1001e00180070056002c64f40078192002c00f80070006005c17e802901e60062014c003139d0066002818d03be005c00c82c304fe1da4075401f8016007a013c0f30345007e00181bc800f00040e48023008e555407340038002005c00f8003000e03242c881d3004e00cc0148bba804f000400f80030046005c06481d30b22001c013801b14320bc42ea923d0765009e000801f000e009c2e785d524862ee2013c001003e000c00b80c903a616440038063004e1f7c1358f930fe200a401d8bb88053175401195550765001e018801f03f2001a001c031003e001c0fc8017003e032400080031859009e000846500a5000e00081d30b22000c23290c300a5007e0188017003e00ac079802928ca009c0fc89a0804f005c06481d30b2212dc01340298062005c00f80f301921644345802903f21f744cf403180fa0012014c017003e03dc0798960804f1754029401f802e03242c8890a803b000460d8c9f000619dc63f40178192005c0058b7c802f000400f801d002e196c0c6853d03be043c03a800500fa019c2c68019171a33f40378279014d007e002807d00ce09e40008005021e005c29e8019159a1a2c32d807d0b1a2e0c05387cf08ca05fc0554017802e14f400f80290002001403e858d004e05c42ff8064805300045aa80050b1a2d0c25b8d7f004e2e1200fc001000a16349218b851afe007c2ff40278bd2008c1c28b82803f00142c688c3041e46ea00ec00116a9003e0cb800480170624002c0970002003c005802b000a262c23289db0d1600744bf80c9002a0bcc06c837121650076000800b000a00ac4ed89c91352490c4ea8371174202244db400f800a068a005c001005600144c589db1352273c108800b133e12dc062400b800200144e7898b0056276c10881d50d16002c0c78c5f05d204dc23282b48017000400289cf131600ac00589db04221a2c2f2830908ca492407692431ad63702005c0051316003c00580f71c621df40008005034604140ea80c9049606a40a4832d052635b2005c961000b0754125800100161a2c00e800501e60724323846501be062c064801f15ea015409890dd06e2306a00fc001000a398c00e80f30392037c0c5800b01da009c00f8c1a804f0004232868b0392191c013955522bd009e00082f90b9e430c6128dd505ea0c14113805a80170004005801d80020014731955500020014015809708ca2ddc5c68b5508f62d8c281811d24d9005e0158b8c800b00040ea800516aa00ac5c6801704962ddc9338b62802f0bec9bd8005002e010406440178002005c0c680c9003a383404e80191de900760648017000a00ac00e800108ca2b345c6810f16fa2ddc3458130803b075409b401780020014015809f16ee2e345aa810f0316391c5b140058002005c0e480d1086611c40648005004e055a002c0010192005c00281c901a211c4219801d037a178c0f3815c803b00040e481d302d100160008017039200a40648005037a074c00e40058002005c0e4802908f611940088031000a0dc41344031a7d6072c228402982aa005e04b8035007200dc04b80350062005c345802b007e0dc4014403f988a00042e6846508e219640b78115039620d41f582f1007e35e474940378002025c23280350062005c345802b006e2c4c01c9095188a11c432c816f022a072c41a83eb0a320bc401fc2e7067251ca01cc00108ca26d201bc7030192073c05d4035800200c404b8c168067000400a803c8063005c018800109de11940c5847b022a1df4ad2900f05260becaa780c9020a06a46b640318002062c2778465007e3004089802daaaa49b2014c00108ca2aac83f8dc0802f0004005c02b185a005c01580970015009e0e781688017317400084650016324200bc02b02a5004612786270c524bf2007c00101c5001e08980018002024400883108003) (q (ReplayFast.packedGroup 1 0x5c0798015000209140098011096e2faa000c00b000a005c0648219001a007401380290042053c00485cd002212ac00082e51cbd0006000818d2362) (ReplayFast.packedGroup 0 0xf0006001c4e9800318a2002c002800308e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34822 : (runProg 6 (evenMask 217) (s34822,get4 s34822 0) p34822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h77 h84 h90 h91 h93 h98 h100 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4941 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2007 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7105,Z2863,Z2863⟩⟩,⟨⟨Z294,(R Z4138 u84 84),Z294,Z294⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2263 u36 36),Z5841,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3118,Z7288,Z3118,Z3118⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4584,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5283 u107 107),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2477 u64 64),Z6366,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3385,(R Z7529 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z770,(R Z4783 u76 76),Z770,Z770⟩,⟨(R u98 Z1763 98),(R Z5407 u90 90),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2660,Z6898,Z2660,Z2660⟩,⟨Z3618,Z7843,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1058 93),Z5006,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u100 Z2057 100),Z5779,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2940 57),Z7155,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4187 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R (R Z5158 u84 84) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5863 u56 56) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u126 Z3206 126),(R (R Z7360 u28 28) u77 77),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z550,Z4627,Z550,Z550⟩,⟨(R u91 Z1598 91),(R (R Z5304 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2507,Z6442,Z2507,Z2507⟩,⟨Z3447,(R Z7592 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z800,(R Z4858 u76 76),Z800,Z800⟩,⟨(R u100 (R u98 Z1855 98) 100),Z5632,(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨(R u100 Z2706 100),Z6942,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3971,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R Z5022 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5797 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7191,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4279 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1312 u28 28),(R Z5197 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨(R Z3259 u125 125),(R Z7446 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z657,(R (R Z4711 u56 56) u120 120),Z657,Z657⟩,⟨Z1646,(R Z5369 u90 90),Z1646,Z1646⟩,⟨(R Z2581 u34 34),(R Z6555 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4879 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,(R Z5717 u107 107),Z1914,Z1914⟩,⟨Z2764,Z7020,Z2764,Z2764⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4047 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,Z5047,Z1125,Z1125⟩,⟨Z2204,Z5818,Z2204,Z2204⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7224,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4520 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5261,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2443,(R Z6194 u28 28),Z2443,Z2443⟩,⟨Z3328,Z7501,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6694,Z2640,Z2640⟩,⟨Z3546,(R Z7755 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z913 u84 84),(R Z4910 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1962 98),Z5736,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u126 Z2815 126),Z7068,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,(R Z4945 u90 90),Z983,Z983⟩,⟨(R u71 Z2016 71),Z5763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z7124,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4154 u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,(R (R Z5847 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3123,(R (R Z7297 u28 28) u77 77),Z3123,Z3123⟩⟩,⟨⟨(R Z491 u90 90),(R Z4594 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1581 93),Z5288,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2487,Z6386,Z2487,Z2487⟩,⟨Z3413,Z7562,Z3413,Z3413⟩⟩,⟨⟨Z774,(R (R Z4793 u76 76) u90 90),Z774,Z774⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5414 u90 90),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2664,Z6904,Z2664,Z2664⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z5010,Z1072,Z1072⟩,⟨(R u100 Z2069 100),Z5785,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2944 57),Z7163,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4219 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨(R u62 Z2351 62),(R (R Z5869 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3231,(R Z7401 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4640 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5310 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6494 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3454,(R Z7596 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 (R Z1869 u68 68) 100),(R (R Z5647 u56 56) u120 120),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨Z2740,Z6957,Z2740,Z2740⟩,Z3707⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3986 u76 76) u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1106,Z1106⟩,⟨(R Z2157 u34 34),(R Z5803 u107 107),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7198,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R Z5201 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2413,Z6110,Z2413,Z2413⟩,⟨(R u126 Z3293 126),(R Z7450 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4724 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1654,(R (R Z5373 u90 90) u107 107),Z1654,Z1654⟩,⟨(R Z2586 u34 34),Z6594,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3517,(R Z7696 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1922,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1922,Z1922⟩,⟨(R Z2770 u125 125),Z7038,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4079,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5054 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2213,Z5824,Z2213,Z2213⟩,⟨Z3071,Z7244,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 (R Z1497 u77 77) 93) u125 125),Z5266,(R (R u93 (R Z1497 u77 77) 93) u125 125),(R (R u93 (R Z1497 u77 77) 93) u125 125)⟩,⟨Z2451,Z6294,Z2451,Z2451⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z5391 u90 90),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2645,(R Z6885 u77 77),Z2645,Z2645⟩,⟨Z3564,(R Z7759 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z924,(R (R (R Z4918 u56 56) u84 84) u120 120),Z924,Z924⟩,⟨(R Z1974 u110 110),Z5741,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2825,Z7077,Z2825,Z2825⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),(R Z4950 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2022 71),Z5767,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2874 u120 120),(R Z7130 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4170 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5146 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R (R Z5851 u56 56) u120 120),Z2295,Z2295⟩,⟨(R u62 Z3181 62),(R (R Z7322 u28 28) u77 77),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z500,(R Z4607 u107 107),Z500,Z500⟩,⟨Z1588,Z5294,Z1588,Z1588⟩,⟨Z2498,Z6406,Z2498,Z2498⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩,⟨⟨Z782,(R Z4832 u76 76),Z782,Z782⟩,⟨(R u100 Z1797 100),(R (R Z5605 u56 56) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2670,(R Z6919 u77 77),Z2670,Z2670⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5014,Z1082,Z1082⟩,⟨Z2083,(R Z5789 u107 107),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R Z7175 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4231,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R Z5176 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2360 62),Z6029,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3235 u64 64),(R Z7413 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4662 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1637,(R Z5344 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z6514,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3469,Z7639,Z3469,Z3469⟩⟩,⟨⟨Z811,(R (R Z4870 u76 76) u107 107),Z811,Z811⟩,⟨Z1894,(R Z5708 u107 107),Z1894,Z1894⟩,⟨Z2745,Z6980,Z2745,Z2745⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,Z5032,Z1112,Z1112⟩,⟨(R Z2162 u34 34),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z3019 57),Z7202,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4434 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),(R Z5207 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2425,Z6126,Z2425,Z2425⟩,⟨(R u126 Z3306 126),Z7484,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z692,Z4730,Z692,Z692⟩,⟨Z1659,(R Z5377 u90 90),Z1659,Z1659⟩,⟨(R u98 Z2602 98),Z6646,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3524,(R Z7736 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z877,(R Z4893 u76 76),Z877,Z877⟩,⟨Z1939,Z5727,Z1939,Z1939⟩,⟨(R u62 Z2780 62),(R Z7043 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3757⟩⟩,⟨⟨⟨Z268,(R (R Z4111 u56 56) u120 120),Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5065 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,(R (R Z5832 u56 56) u120 120),Z2246,Z2246⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7254 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z453,(R Z4554 u107 107),Z453,Z453⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5271,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2455,Z6322,Z2455,Z2455⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z5396 u90 90),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,⟨Z3570,(R Z7764 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z4927,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u7 Z1986 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2843,Z7082,Z2843,Z2843⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1051 93),Z5002,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2052 u36 36),Z5772,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2933 57),(R Z7134 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1187,(R Z5153 u84 84),Z1187,Z1187⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨(R u126 Z3200 126),(R (R Z7353 u28 28) u77 77),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4616 u107 107),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5300 u56 56) u120 120),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2502 u110 110),Z6422,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3441,Z7587,Z3441,Z3441⟩⟩,⟨⟨Z788,(R (R Z4850 u76 76) u107 107),Z788,Z788⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z5614 u56 56) u120 120),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R (R Z2691 u36 36) u56 56),(R Z6926 u77 77),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1095,(R (R Z5018 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2115 121),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),(R Z7184 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4262 u90 90),Z334,Z334⟩,⟨(R u57 Z1245 57),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2367 62),Z6058,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3255,Z7421,Z3255,Z3255⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4682 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1641,(R (R Z5364 u90 90) u107 107),Z1641,Z1641⟩,⟨(R u121 Z2551 121),Z6530,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3475,(R Z7650 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4874 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1900,Z5713,Z1900,Z1900⟩,⟨Z2755,(R Z6994 u28 28),Z2755,Z2755⟩,Z3725⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u36 36),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R u4 (R Z165 u3 3) 4) u36 36),(R (R u4 (R Z165 u3 3) 4) u36 36)⟩,⟨Z1119,Z5040,Z1119,Z1119⟩,⟨(R Z2185 u110 110),(R Z5813 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3030 57),Z7211,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4466,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5244 u56 56) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2431,Z6162,Z2431,Z2431⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z4742 u76 76) u107 107),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5381 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2620,Z6666,Z2620,Z2620⟩,⟨Z3531,(R Z7750 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z897,(R (R (R Z4901 u56 56) u76 76) u120 120),Z897,Z897⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z7050,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3762⟩⟩,⟨⟨⟨Z288,(R Z4123 u84 84),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5072 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R (R Z5836 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3106,Z7279,Z3106,Z3106⟩⟩,⟨⟨Z461,Z4575,Z461,Z461⟩,⟨(R u126 Z1546 126),(R Z5277 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2465,Z6350,Z2465,Z2465⟩,⟨Z3376,(R Z7524 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R Z4774 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 (R u98 Z1754 98) 100),(R Z5401 u90 90),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2656,Z6894,Z2656,Z2656⟩,⟨Z3613,(R Z7768 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u91 Z961 91),Z4932,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1993 7),(R Z5754 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u56 56),Z7091,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R Z4942 u90 90),Z977,Z977⟩,⟨(R u71 Z2010 71),(R Z5759 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z7107,Z2864,Z2864⟩⟩,⟨⟨Z295,(R Z4147 u84 84),Z295,Z295⟩,⟨(R u71 Z1163 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2264 u36 36),Z5842,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3119,Z7289,Z3119,Z3119⟩⟩,⟨⟨(R Z488 u76 76),Z4586,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1578 u27 27),(R Z5284 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2479 u64 64),Z6374,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3386,(R Z7530 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z771,(R (R Z4788 u76 76) u90 90),Z771,Z771⟩,⟨Z1765,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨Z2661,Z6899,Z2661,Z2661⟩,⟨Z3619,Z7844,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1060 93),Z5007,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2058,(R (R Z5780 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z2941 57),Z7156,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R (R Z5161 u84 84) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R Z5866 u56 56) u120 120),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨(R u126 Z3208 126),(R Z7392 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u4 Z551 4),Z4635,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1606,(R (R Z5307 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6446,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3449,(R Z7593 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z804,(R Z4860 u76 76),Z804,Z804⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R Z5635 u56 56) u120 120),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6946,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3974 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5023 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2131 u107 107),(R Z5798 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4286 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5198 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2407,Z6086,Z2407,Z2407⟩,⟨(R Z3260 u125 125),(R Z7447 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z663,Z4716,Z663,Z663⟩,⟨Z1649,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1649,Z1649⟩,⟨Z2582,(R Z6562 u28 28),Z2582,Z2582⟩,⟨Z3503,(R Z7693 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z5718 u107 107),Z1919,Z1919⟩,⟨(R Z2766 u125 125),Z7031,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4054,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5048 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2207,Z5819,Z2207,Z2207⟩,⟨(R u121 Z3055 121),Z7227,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1475 93),Z5262,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2448 u107 107),Z6206,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3337,Z7508,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4749 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6702,Z2642,Z2642⟩,⟨Z3547,(R Z7756 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4911 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1963 98),Z5737,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 Z2816 126),Z7069,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z4946 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u71 Z2018 71),Z5764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,Z7125,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z305 7),(R Z4162 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5138 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2282 100),Z5848,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7303 u77 77),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4598 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1583 93),(R (R Z5289 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2488,Z6390,Z2488,Z2488⟩,⟨Z3422,Z7563,Z3422,Z3422⟩⟩,⟨⟨Z777,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z777,Z777⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2665,Z6905,Z2665,Z2665⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨Z2071,(R (R Z5786 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z7165,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4220 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5172 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2354 62),(R (R Z5870 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3232 u64 64),Z7407,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z559,Z4646,Z559,Z559⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5311 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z6498,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3455,Z7615,Z3455,Z3455⟩⟩,⟨⟨Z808,(R Z4866 u76 76),Z808,Z808⟩,⟨Z1871,(R (R Z5650 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2741,(R Z6961 u28 28),Z2741,Z2741⟩,Z3708⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4010 u76 76),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,(R Z5027 u107 107),Z1108,Z1108⟩,⟨Z2159,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2159,Z2159⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7199,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4306 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R Z5204 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,Z6111,Z2415,Z2415⟩,⟨(R u126 Z3294 126),Z7471,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4726 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1655,(R Z5374 u90 90),Z1655,Z1655⟩,⟨(R u98 Z2589 98),Z6630,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z4887 u76 76),Z864,Z864⟩,⟨Z1923,(R Z5723 u107 107),Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z7039,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4082,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R (R Z5825 u56 56) u120 120),Z2242,Z2242⟩,⟨(R Z3092 u64 64),Z7245,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z436 u77 77) u89 89),(R (R Z4543 u56 56) u120 120),(R (R Z436 u77 77) u89 89),(R (R Z436 u77 77) u89 89)⟩,⟨(R (R u93 (R (R Z1498 u77 77) u89 89) 93) u125 125),Z5267,(R (R u93 (R (R Z1498 u77 77) u89 89) 93) u125 125),(R (R u93 (R (R Z1498 u77 77) u89 89) 93) u125 125)⟩,⟨(R Z2452 u107 107),Z6295,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3353,Z7515,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4757 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z5393 u90 90),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩,⟨Z3566,(R Z7760 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z4919 u84 84),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1977,(R (R Z5744 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2836,Z7078,Z2836,Z2836⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R Z4951 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2875 u120 120),(R Z7131 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5148 u84 84) u107 107),Z1182,Z1182⟩,⟨Z2310,Z5852,Z2310,Z2310⟩,⟨(R u62 Z3182 62),(R Z7326 u77 77),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1589,(R (R Z5295 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2499,(R Z6409 u28 28),Z2499,Z2499⟩,⟨Z3428,Z7582,Z3428,Z3428⟩⟩,⟨⟨Z783,(R (R (R Z4835 u56 56) u76 76) u120 120),Z783,Z783⟩,⟨(R Z1817 u107 107),Z5607,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,(R Z6920 u77 77),Z2675,Z2675⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5790 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),(R Z7177 u77 77),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4242 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),Z6030,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3245,Z7418,Z3245,Z3245⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4663 u56 56) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z6518,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3470,Z7641,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4871 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z5709,Z1897,Z1897⟩,⟨Z2748,Z6988,Z2748,Z2748⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4022 u76 76),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1114,(R (R Z5033 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u98 Z2164 98),(R Z5810 u107 107),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z3020 57),Z7203,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4458 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1387 91),Z5236,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2426,Z6127,Z2426,Z2426⟩,⟨(R Z3315 u120 120),Z7485,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R Z4733 u76 76) u84 84),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5378 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,Z6650,Z2608,Z2608⟩,⟨Z3527,(R Z7737 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z879,(R (R (R Z4895 u56 56) u76 76) u120 120),Z879,Z879⟩,⟨Z1940,Z5728,Z1940,Z1940⟩,⟨(R u62 Z2781 62),Z7047,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3758⟩⟩,⟨⟨⟨Z269,(R (R Z4112 u56 56) u120 120),Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨Z3102,(R Z7255 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z456,Z4559,Z456,Z456⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5273,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2459,Z6326,Z2459,Z2459⟩,⟨Z3372,Z7519,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4767 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 (R u98 Z1751 98) 100),(R Z5397 u90 90),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,⟨Z3609,(R Z7765 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z4929,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1987 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2846 u56 56),Z7083,(R Z2846 u56 56),(R Z2846 u56 56)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R Z5003 u107 107),Z1053,Z1053⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5776 u56 56) u120 120),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z2935 57),(R Z7135 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2320,Z5859,Z2320,Z2320⟩,⟨(R u126 Z3201 126),(R (R Z7356 u28 28) u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4618 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1594 93),Z5301,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2503 u110 110),Z6426,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3443,(R Z7588 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z794,(R Z4852 u76 76),Z794,Z794⟩,⟨(R u100 Z1849 100),Z5616,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2694,(R Z6928 u77 77),Z2694,Z2694⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1097 u30 30),Z5019,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5794 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),(R Z7186 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4274 u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1296,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1296,Z1296⟩,⟨(R u62 Z2368 62),Z6059,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3256,(R Z7434 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z652,(R (R Z4683 u56 56) u120 120),Z652,Z652⟩,⟨Z1642,(R Z5365 u90 90),Z1642,Z1642⟩,⟨Z2556,(R Z6542 u28 28),Z2556,Z2556⟩,⟨Z3495,(R Z7688 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4875 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R (R Z5714 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2757,(R Z6996 u28 28),Z2757,Z2757⟩,Z3729⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1121,(R (R Z5044 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2194,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z7216,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4467,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5258,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u110 110),(R Z4744 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5382 u90 90) u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2623,Z6669,Z2623,Z2623⟩,⟨Z3533,(R Z7751 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z909,(R (R (R Z4902 u56 56) u76 76) u120 120),Z909,Z909⟩,⟨(R u98 Z1956 98),Z5732,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u126 Z2803 126),Z7051,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3763⟩⟩,⟨⟨⟨Z289,(R Z4124 u84 84),Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z5837,Z2255,Z2255⟩,⟨Z3115,Z7283,Z3115,Z3115⟩⟩,⟨⟨Z462,(R (R Z4579 u56 56) u120 120),Z462,Z462⟩,⟨Z1553,(R Z5279 u107 107),Z1553,Z1553⟩,⟨Z2467,Z6358,Z2467,Z2467⟩,⟨Z3380,(R Z7526 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4775 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1755 98),(R Z5402 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2657,Z6895,Z2657,Z2657⟩,⟨Z3614,Z7824,Z3614,Z3614⟩⟩,⟨⟨(R Z966 u84 84),Z4933,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5755 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u56 56),Z7096,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z980 4),(R (R Z4943 u90 90) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u71 Z2012 71),(R Z5760 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2865,(R Z7108 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z296,(R Z4150 u84 84),Z296,Z296⟩,⟨(R u71 Z1165 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u36 36),Z5843,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3120,Z7291,Z3120,Z3120⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4587,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5285,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2485,Z6378,Z2485,Z2485⟩,⟨Z3388,Z7535,Z3388,Z3388⟩⟩,⟨⟨Z772,(R (R (R Z4790 u76 76) u90 90) u107 107),Z772,Z772⟩,⟨Z1779,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1779,Z1779⟩,⟨Z2662,Z6900,Z2662,Z2662⟩,⟨Z3620,Z7847,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1064 93),Z5008,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u100 Z2061 100),(R (R Z5783 u56 56) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2942 57),Z7159,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4211,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1208 u56 56),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R Z5867 u56 56) u120 120),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7398,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z553,(R (R Z4638 u56 56) u120 120),Z553,Z553⟩,⟨Z1614,Z5308,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6466,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3451,(R Z7594 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z805 u76 76),(R Z4862 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R (R Z5640 u56 56) u120 120),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2719,Z6948,Z2719,Z2719⟩,Z3694⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z3978 u76 76) u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,(R Z5024 u107 107),Z1103,Z1103⟩,⟨Z2136,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7193,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1372 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2408,Z6094,Z2408,Z2408⟩,⟨(R Z3263 u125 125),(R Z7448 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z667,(R (R Z4722 u56 56) u120 120),Z667,Z667⟩,⟨Z1650,(R Z5371 u90 90),Z1650,Z1650⟩,⟨(R Z2584 u34 34),(R Z6566 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3505,(R Z7694 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4882 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,(R Z5720 u107 107),Z1920,Z1920⟩,⟨(R Z2767 u125 125),Z7035,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4055,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5051 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2210,(R (R Z5820 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7238 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4524,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5264,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R Z2449 u107 107),Z6226,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3341,Z7510,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4750 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6710,Z2643,Z2643⟩,⟨Z3550,(R Z7757 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4912 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1966,Z5739,Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z7071,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4947 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u71 Z2019 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u120 120),Z7126,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4163 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5141 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2285 100),Z5849,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7309 u77 77),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,(R Z4599 u107 107),Z493,Z493⟩,⟨(R u91 Z1584 91),Z5290,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2489,Z6394,Z2489,Z2489⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z779,(R (R Z4797 u76 76) u90 90),Z779,Z779⟩,⟨(R Z1791 u3 3),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2666,Z6906,Z2666,Z2666⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5012 u107 107),Z1077,Z1077⟩,⟨(R u100 Z2074 100),(R (R Z5787 u56 56) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2946 57),Z7167,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4223,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5173 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z5871,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3233 u64 64),Z7409,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4647,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6506,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3456,Z7627,Z3456,Z3456⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4868 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1879,(R (R Z5651 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2743,Z6969,Z2743,Z2743⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4014 u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R Z5028 u107 107),Z1109,Z1109⟩,⟨(R Z2160 u34 34),(R Z5805 u107 107),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7200,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4310 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1376 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2420,Z6114,Z2420,Z2420⟩,⟨(R u126 Z3302 126),Z7481,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z689,(R (R Z4727 u56 56) u120 120),Z689,Z689⟩,⟨Z1656,(R Z5375 u90 90),Z1656,Z1656⟩,⟨(R u98 Z2592 98),Z6638,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨Z866,(R Z4888 u76 76),Z866,Z866⟩,⟨Z1924,(R Z5724 u107 107),Z1924,Z1924⟩,⟨Z2772,Z7040,Z2772,Z2772⟩,Z3754⟩⟩,⟨⟨⟨Z247,Z4083,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z5827,Z2243,Z2243⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7252 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4544 u56 56) u120 120),Z440,Z440⟩,⟨(R (R u93 (R (R Z1499 u77 77) u89 89) 93) u125 125),(R Z5268 u107 107),(R (R u93 (R (R Z1499 u77 77) u89 89) 93) u125 125),(R (R u93 (R (R Z1499 u77 77) u89 89) 93) u125 125)⟩,⟨(R Z2453 u107 107),Z6306,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4758 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1746 98),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩,⟨Z3568,(R Z7761 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z940 u3 3),(R Z4921 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1981 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z7079,Z2839,Z2839⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3860,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1047 u29 29),Z4985,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2024,Z5769,Z2024,Z2024⟩,⟨(R Z2876 u120 120),(R Z7132 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4176 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1183,(R Z5149 u84 84),Z1183,Z1183⟩,⟨Z2316,(R (R Z5854 u56 56) u120 120),Z2316,Z2316⟩,⟨(R u62 Z3191 62),(R Z7337 u77 77),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5297,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2500,(R Z6410 u28 28),Z2500,Z2500⟩,⟨Z3430,Z7584,Z3430,Z3430⟩⟩,⟨⟨Z784,(R Z4837 u76 76),Z784,Z784⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z5608 u107 107),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2681,(R (R Z6922 u28 28) u77 77),Z2681,Z2681⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1089,Z5016,Z1089,Z1089⟩,⟨(R u57 Z2089 57),(R Z5791 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),(R (R Z7178 u28 28) u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4243 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5181 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),Z6031,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3247,Z7419,Z3247,Z3247⟩⟩,⟨⟨Z621,(R (R Z4664 u56 56) u120 120),Z621,Z621⟩,⟨Z1639,(R Z5351 u90 90),Z1639,Z1639⟩,⟨(R u121 Z2548 121),Z6522,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3471,(R Z7648 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4872 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z5710,Z1898,Z1898⟩,⟨Z2749,Z6989,Z2749,Z2749⟩,Z3716⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),(R Z4026 u76 76),(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨Z1115,Z5036,Z1115,Z1115⟩,⟨(R u98 Z2171 98),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3021 57),Z7204,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4459 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5241,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2429,(R Z6130 u28 28),Z2429,Z2429⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),(R Z4734 u76 76),(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2613,Z6654,Z2613,Z2613⟩,⟨Z3528,(R Z7738 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z882,(R (R (R Z4898 u56 56) u76 76) u120 120),Z882,Z882⟩,⟨(R Z1949 u34 34),(R (R Z5729 u56 56) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u62 Z2789 62),Z7048,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3759⟩⟩,⟨⟨⟨Z270,Z4114,Z270,Z270⟩,⟨(R u7 Z1143 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z5834,Z2249,Z2249⟩,⟨Z3104,(R Z7256 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z457,Z4562,Z457,Z457⟩,⟨(R u126 Z1541 126),(R (R Z5274 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6335,Z2461,Z2461⟩,⟨Z3373,Z7520,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4768 u76 76) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 (R u98 Z1752 98) 100),(R Z5399 u90 90),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,⟨Z3610,(R Z7766 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u91 Z954 91),Z4930,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1990 7),Z5752,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2847 u56 56),Z7084,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1054 93),Z5004,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5777,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z2938 57),(R Z7136 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1196,(R Z5155 u84 84),Z1196,Z1196⟩,⟨Z2321,(R (R Z5860 u56 56) u120 120),Z2321,Z2321⟩,⟨(R u126 Z3203 126),(R (R Z7357 u28 28) u77 77),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,(R Z4619 u107 107),Z547,Z547⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2504 u110 110),Z6430,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3445,(R Z7590 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z798,(R Z4855 u76 76),Z798,Z798⟩,⟨(R u100 Z1850 100),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2695 100),(R Z6931 u77 77),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),Z5020,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5795 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z7188,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4275 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R Z6062 u28 28),Z2401,Z2401⟩,⟨Z3257,Z7440,Z3257,Z3257⟩⟩,⟨⟨Z653,(R (R Z4699 u56 56) u120 120),Z653,Z653⟩,⟨Z1643,(R Z5366 u90 90),Z1643,Z1643⟩,⟨Z2560,(R Z6550 u28 28),Z2560,Z2560⟩,⟨Z3498,(R Z7690 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R Z4876 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,⟨Z2758,(R Z6998 u28 28),Z2758,Z2758⟩,Z3733⟩⟩,⟨⟨⟨Z194,(R Z4042 u76 76),Z194,Z194⟩,⟨Z1123,Z5045,Z1123,Z1123⟩,⟨Z2196,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2196,Z2196⟩,⟨(R u121 Z3045 121),(R Z7217 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,Z4515,Z387,Z387⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5259 u107 107),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2437,Z6182,Z2437,Z2437⟩,⟨Z3322,Z7497,Z3322,Z3322⟩⟩,⟨⟨Z705,(R Z4745 u76 76),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6670,Z2632,Z2632⟩,⟨Z3534,(R Z7752 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4903 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1957 98),Z5734,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 Z2806 126),(R (R Z7058 u28 28) u77 77),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3764⟩⟩,⟨⟨⟨Z290,(R (R Z4126 u84 84) u90 90),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,Z5838,Z2258,Z2258⟩,⟨Z3116,Z7284,Z3116,Z3116⟩⟩,⟨⟨Z473,(R (R Z4580 u56 56) u120 120),Z473,Z473⟩,⟨Z1562,(R Z5281 u107 107),Z1562,Z1562⟩,⟨Z2472,Z6359,Z2472,Z2472⟩,⟨Z3382,(R Z7527 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4778 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1757 98),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2658,Z6896,Z2658,Z2658⟩,⟨Z3615,Z7827,Z3615,Z3615⟩⟩,⟨⟨Z971,(R (R Z4934 u56 56) u120 120),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z5756 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,(R Z7097 u28 28),Z2851,Z2851⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R Z4944 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2013 71),Z5761,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,(R Z7118 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z298,(R Z4151 u84 84),Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z5117 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2279 100),(R (R Z5844 u56 56) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3121,(R Z7294 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4590 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5286,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2486,Z6382,Z2486,Z2486⟩,⟨Z3390,Z7561,Z3390,Z3390⟩⟩,⟨⟨Z773,(R (R Z4791 u76 76) u90 90),Z773,Z773⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5413 u90 90),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2663,Z6903,Z2663,Z2663⟩,⟨Z3642,Z7849,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1067 93),(R (R Z5009 u56 56) u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2067 100),Z5784,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2943 57),Z7161,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4215,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R (R Z5163 u84 84) u107 107),Z1210,Z1210⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z5868,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨Z3211,Z7400,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4639 u56 56) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5309,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6486,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3452,(R Z7595 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z806 u76 76),(R Z4864 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1861 100),(R (R Z5644 u56 56) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2735,Z6955,Z2735,Z2735⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3979 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5025 u107 107),Z1105,Z1105⟩,⟨Z2149,(R Z5800 u107 107),Z2149,Z2149⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7195,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1373 91),(R Z5200 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2411,Z6102,Z2411,Z2411⟩,⟨(R u126 Z3291 126),(R Z7449 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4723 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1652,(R Z5372 u90 90),Z1652,Z1652⟩,⟨(R Z2585 u34 34),Z6574,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3506,(R Z7695 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R Z4883 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,(R Z5721 u107 107),Z1921,Z1921⟩,⟨(R Z2769 u125 125),(R Z7037 u77 77),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,Z5053,Z1128,Z1128⟩,⟨Z2212,Z5821,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7241,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4528,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 (R (R Z1496 u77 77) u89 89) 93) u125 125),(R (R Z5265 u56 56) u120 120),(R (R u93 (R (R Z1496 u77 77) u89 89) 93) u125 125),(R (R u93 (R (R Z1496 u77 77) u89 89) 93) u125 125)⟩,⟨(R Z2450 u107 107),(R Z6286 u77 77),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4751 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 (R u98 Z1739 98) 100),(R (R Z5389 u90 90) u107 107),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨Z2644,Z6884,Z2644,Z2644⟩,⟨Z3551,(R Z7758 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4914 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1969 98),(R (R Z5740 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2821 u120 120),(R Z7072 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z5766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2873 u120 120),(R Z7128 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4167 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5850 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7314 u77 77),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z497,(R Z4602 u107 107),Z497,Z497⟩,⟨(R u91 Z1586 91),Z5292,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2490,Z6398,Z2490,Z2490⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z780,(R (R Z4798 u76 76) u90 90),Z780,Z780⟩,⟨(R u100 Z1794 100),(R Z5417 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2668,Z6915,Z2668,Z2668⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5013,Z1079,Z1079⟩,⟨(R Z2080 u120 120),Z5788,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2947 57),Z7171,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4230,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),(R (R Z5872 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3234 u64 64),Z7412,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4650,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1633,(R Z5341 u90 90),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z6510,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3458,Z7628,Z3458,Z3458⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4869 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1893,Z5652,Z1893,Z1893⟩,⟨Z2744,Z6978,Z2744,Z2744⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4016 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z5030,Z1110,Z1110⟩,⟨(R Z2161 u34 34),(R Z5806 u107 107),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4430,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1377 91),(R Z5206 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2423,Z6118,Z2423,Z2423⟩,⟨(R u126 Z3303 126),Z7483,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z690,(R (R Z4728 u56 56) u120 120),Z690,Z690⟩,⟨Z1658,(R Z5376 u90 90),Z1658,Z1658⟩,⟨(R u98 Z2596 98),Z6642,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3522,(R Z7734 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z875,(R (R (R Z4891 u56 56) u76 76) u120 120),Z875,Z875⟩,⟨Z1928,Z5725,Z1928,Z1928⟩,⟨(R u62 Z2777 62),Z7042,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3756⟩⟩,⟨⟨⟨Z267,Z4098,Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R (R Z5829 u56 56) u120 120),Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z452,Z4548,Z452,Z452⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5269,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2454,(R Z6310 u28 28),Z2454,Z2454⟩,⟨Z3357,Z7517,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4760 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R Z5395 u90 90),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3569,(R Z7763 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z4926,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u7 Z1984 7),Z5748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2842,Z7080,Z2842,Z2842⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),(R (R Z4988 u56 56) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2030,(R (R Z5771 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2877,(R Z7133 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1184,(R Z5150 u84 84),Z1184,Z1184⟩,⟨Z2318,(R (R Z5857 u56 56) u120 120),Z2318,Z2318⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7347 u77 77),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4614 u107 107),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5299,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2501 u110 110),(R Z6411 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3437,Z7586,Z3437,Z3437⟩⟩,⟨⟨Z787,(R Z4849 u76 76),Z787,Z787⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5613,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z6925 u77 77),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1092,Z5017,Z1092,Z1092⟩,⟨(R u57 Z2095 57),(R Z5792 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z7179 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4244 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),(R Z5182 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2365 62),Z6046,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3254,Z7420,Z3254,Z3254⟩⟩,⟨⟨(R Z623 u29 29),Z4670,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1640,(R Z5363 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2550 121),Z6526,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3472,(R Z7649 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨Z2751,Z6990,Z2751,Z2751⟩,Z3722⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨Z1118,(R (R Z5039 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u98 Z2177 98),(R Z5812 u107 107),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3029 57),(R Z7205 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4462,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5243,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2430,Z6142,Z2430,Z2430⟩,⟨Z3318,(R Z7491 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),(R Z4741 u76 76),(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5380 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2619,Z6658,Z2619,Z2619⟩,⟨Z3530,(R Z7748 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z887,(R Z4900 u76 76),Z887,Z887⟩,⟨(R u98 Z1951 98),Z5730,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 Z2790 62),Z7049,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3760⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R (R Z5835 u56 56) u120 120),Z2252,Z2252⟩,⟨Z3105,Z7261,Z3105,Z3105⟩⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨(R u126 Z1542 126),Z5275,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z6342,Z2463,Z2463⟩,⟨Z3375,Z7521,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R Z4771 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 (R u98 Z1753 98) 100),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,⟨Z3611,(R Z7767 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u91 Z958 91),Z4931,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1992 7),(R Z5753 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u56 56),(R Z7085 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,Z5005,Z1056,Z1056⟩,⟨(R (R Z2056 u36 36) u56 56),Z5778,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z2939 57),Z7143,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4186 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5156 u84 84),Z1203,Z1203⟩,⟨Z2332,(R (R Z5861 u56 56) u120 120),Z2332,Z2332⟩,⟨(R u126 Z3204 126),(R (R Z7359 u28 28) u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u4 Z548 4),Z4624,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1597 91),Z5303,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2506 u110 110),Z6434,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3446,(R Z7591 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z799,(R (R (R Z4856 u56 56) u76 76) u120 120),Z799,Z799⟩,⟨(R u100 Z1852 100),(R (R Z5629 u56 56) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2700 100),(R Z6936 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3903 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R Z5021 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5796 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7189,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4278 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨(R Z3258 u125 125),Z7443,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z654,Z4706,Z654,Z654⟩,⟨Z1644,(R Z5368 u90 90),Z1644,Z1644⟩,⟨Z2573,(R Z6554 u28 28),Z2573,Z2573⟩,⟨Z3500,(R Z7691 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R Z4877 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,Z5716,Z1911,Z1911⟩,⟨Z2761,(R Z6999 u28 28),Z2761,Z2761⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,Z5046,Z1124,Z1124⟩,⟨Z2198,(R Z5816 u107 107),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z7223,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4518 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1427 91),Z5260,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2441,Z6190,Z2441,Z2441⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4747 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6682,Z2634,Z2634⟩,⟨Z3545,(R Z7753 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1960,(R (R Z5735 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u126 Z2807 126),(R Z7064 u77 77),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3775⟩⟩,⟨⟨⟨Z293,(R (R Z4127 u84 84) u90 90),Z293,Z293⟩,⟨(R u71 Z1158 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,(R (R Z5840 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3117,Z7287,Z3117,Z3117⟩⟩,⟨⟨Z484,Z4582,Z484,Z484⟩,⟨Z1563,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1563,Z1563⟩,⟨(R Z2475 u64 64),(R Z6362 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3384,(R Z7528 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R (R Z4781 u56 56) u76 76) u120 120),Z758,Z758⟩,⟨(R u98 Z1758 98),(R Z5406 u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2659,Z6897,Z2659,Z2659⟩,⟨Z3616,Z7841,Z3616,Z3616⟩⟩,⟨⟨(R u4 Z973 4),Z4935,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1997 7),(R Z5757 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z7103,Z2862,Z2862⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34822 ok34822)
