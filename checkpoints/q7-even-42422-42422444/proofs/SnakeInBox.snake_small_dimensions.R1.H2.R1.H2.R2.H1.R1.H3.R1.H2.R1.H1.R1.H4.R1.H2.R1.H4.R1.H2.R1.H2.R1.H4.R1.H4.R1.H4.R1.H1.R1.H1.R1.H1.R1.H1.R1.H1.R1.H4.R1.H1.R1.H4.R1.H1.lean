import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s20420 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125359358771296) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 101166076166180) (lf 97318390292621) (lf 97318390292621)) (lf 680003) (lf 140203773386943)) (node (node (lf 10805715085) (lf 1103509466550960216) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 936859785516154954) (lf 12819161239) (lf 12819161239)) (lf 1144037465621381278) (lf 3375413)) (node (node (lf 102265051635858) (lf 8781370836397368541204) (lf 102265051635858) (lf 102265051635858)) (lf 9445602264933595545760) (lf 135805324288167) (lf 3424633)) (node (node (lf 15100813457) (lf 1071939182068793366) (lf 15100813457) (lf 15100813457)) (lf 1679437) (lf 974947) (lf 9371900858127027437632))) (node (node (node (lf 4630683653) (lf 1103472078591655956) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 972878685722574886) (lf 3288719399) (lf 3288719399)) (lf 53332287332425) (lf 3285391)) (node (node (lf 14161191059) (lf 8191020978444014092300) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559963) (lf 7969930293024530235454) (lf 105016045559963) (lf 105016045559963)) (lf 141302345490649) (lf 3178821)) (node (node (lf 121506840682637) (lf 891794094777991188) (lf 121506840682637) (lf 121506840682637)) (lf 55531042054213) (lf 66527500755045) (lf 3441023)) (node (node (lf 12013887651) (lf 7674566195271317061658) (lf 12013887651) (lf 12013887651)) (lf 990906280989769868) (lf 1108019663920054450) (lf 9150539933640156676168))) (node (node (node (lf 95118293082253) (lf 134700912377888) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1044936280431722544) (lf 12819226791) (lf 12819226791)) (lf 6375956507) (lf 3178773)) (node (node (lf 954848892909928580) (lf 828752500785184780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 8781623065464292442182) (lf 69823350956063) (lf 69823350956063)) (lf 1876195) (lf 3178833)) (node (node (lf 4228112407) (lf 6493974572352735019030) (lf 4228112407) (lf 4228112407)) (lf 127007486173379) (lf 136355080093896) (lf 8412724189696705167388)) (node (node (lf 1324114368627269666) (lf 909828290536620064) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14027448523) (lf 206716307161192) (lf 9371900864724097204300))) (node (node (node (lf 1216014783430770704) (lf 134704134553680) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 417827) (lf 972881985465417790) (lf 417827) (lf 417827)) (lf 15101305045) (lf 3211553)) (node (node (lf 12416458901) (lf 972854491232108556) (lf 12416458901) (lf 12416458901)) (lf 17114325167) (lf 1099005867797004452) (lf 3490139)) (node (node (lf 53330676293649) (lf 8781442895090918227990) (lf 53330676293649) (lf 53330676293649)) (lf 119311039013063) (lf 1941733) (lf 136350985551916)) (node (node (lf 11745468587) (lf 7969885240535582031904) (lf 11745468587) (lf 11745468587)) (lf 12396644407632502259728) (lf 2105533) (lf 9371981933915436531796)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1044936279626416164) (lf 97318390243469) (lf 97318390243469)) (lf 116562394103954) (lf 1148553160883421374)) (node (node (lf 1450129) (lf 5903624713299868942348) (lf 1450129) (lf 1450129)) (node (lf 1107989974287270038) (lf 1071967774337515594) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 53332690018385) (lf 3506485)) (node (node (lf 18143888236557) (lf 828759098391920660) (lf 18143888236557) (lf 18143888236557)) (lf 1597507) (lf 127008828350631) (lf 3539321)) (node (node (lf 1335331) (lf 7674755344256643710998) (lf 1335331) (lf 1335331)) (lf 42336231399437) (lf 811059) (lf 1572928))) (node (node (node (lf 1351813) (lf 1103490770289606676) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 828759099868315690) (lf 4228243499) (lf 4228243499)) (lf 1549291054346960968) (lf 3383707)) (node (node (lf 14161240211) (lf 6493929530858903093260) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 8781623061066245931070) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709890961617) (lf 3342661)) (node (node (lf 8117414157133615939732) (lf 7969885233938512265236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926681115941660810297348) (lf 8121032807) (lf 9150449837458353291292)) (node (node (lf 6778298403) (lf 8191210137324945391642) (lf 6778298403) (lf 6778298403)) (lf 1062970472298815628) (lf 2023543) (lf 136352864600136))) (node (node (node (lf 112710479093893) (lf 1103503965234642976) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 7969849220534656024624) (lf 4362477615) (lf 4362477615)) (lf 1558297153620230170) (lf 3162391)) (node (node (lf 18656452626) (lf 828759097855049740) (lf 18656452626) (lf 18656452626)) (node (lf 106115691405487) (lf 8560262142076933308496) (lf 106115691405487) (lf 106115691405487)) (lf 15504007363) (lf 3293521)) (node (node (lf 10805829783) (lf 7969714098252183502870) (lf 10805829783) (lf 10805829783)) (lf 126457663258823) (lf 16040878283) (lf 136349911810076)) (node (node (lf 126455515504802) (lf 1044936279357980704) (lf 126455515504802) (lf 126455515504802)) (lf 13893198023) (lf 141303956185305) (lf 126457528238156))) (node (node (node (lf 1433759) (lf 134706147819630) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 111063023042628) (lf 1466515) (lf 1466515)) (lf 14832803997) (lf 3227943)) (node (node (lf 1777825) (lf 8781541968785162420236) (lf 1777825) (lf 1777825)) (lf 35738356162593) (lf 61029942616135) (lf 3490145)) (node (node (lf 10625756967207516209168) (lf 972878684648833046) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 15638012103) (lf 15906676909) (lf 116560715481146)) (node (node (lf 11745452195) (lf 8191291205416773091360) (lf 11745452195) (lf 11745452195)) (lf 123709085556937) (lf 1941725) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 8560226089090658467876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12544200349672429731908) (lf 17249018081)) (node (node (lf 14027202705) (lf 6493920523659648335884) (lf 14027202705) (lf 14027202705)) (node (lf 1581241) (lf 999917876880851032) (lf 1581241) (lf 1581241)) (lf 53332287299617) (lf 3522875)) (node (node (lf 88521223397525) (lf 7969786154746709934100) (lf 88521223397525) (lf 88521223397525)) (lf 5033746499) (lf 135805189808295) (lf 3391869)) (node (node (lf 3422871587) (lf 8191291199919214952470) (lf 3422871587) (lf 3422871587)) (lf 121510062301387) (lf 2007251) (lf 136352327729216))) (node (node (node (lf 1187973) (lf 1103472078725873686) (lf 1187973) (lf 1187973)) (node (lf 7449600047) (lf 8781541985277836836906) (lf 7449600047) (lf 7449600047)) (lf 123709622493385) (lf 3260685)) (node (node (lf 5704491029) (lf 7674521151578461880332) (lf 5704491029) (lf 5704491029)) (node (lf 12685107373) (lf 1071971067906097220) (lf 12685107373) (lf 12685107373)) (lf 9445746397716005191888) (lf 3260743)) (node (node (lf 1302559) (lf 8781587009179482718228) (lf 1302559) (lf 1302559)) (lf 43435608825923) (lf 8121032777) (lf 7822338307344378200092)) (node (node (lf 125905692565667) (lf 828753601639006240) (lf 125905692565667) (lf 125905692565667)) (lf 6376005711) (lf 17114800375) (lf 125357748158536))) (node (node (node (lf 918820095555379332) (lf 1103500666968145956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 7969885249331675054128) (lf 106114751766673) (lf 106114751766673)) (lf 761933) (lf 3293463)) (node (node (lf 10805764245) (lf 7969786150348663422988) (lf 10805764245) (lf 10805764245)) (node (lf 12953575583) (lf 8560289168072744091736) (lf 12953575583) (lf 12953575583)) (lf 1876069) (lf 3539285)) (node (node (lf 12819095707) (lf 8560027923010472411158) (lf 12819095707) (lf 12819095707)) (lf 48933166964805) (lf 130857723248810) (lf 112161729380396)) (node (node (lf 7046832165) (lf 7969849211738563002400) (lf 7046832165) (lf 7046832165)) (lf 16040714439) (lf 9445854497302812229816) (lf 1736788))) (node (node (node (lf 1187857) (lf 134705744511044) (lf 1187857) (lf 1187857)) (node (lf 20669939732) (lf 127555697705028) (lf 20669939732) (lf 20669939732)) (lf 8523620447) (lf 3457321)) (node (node (lf 3959660571) (lf 8560289126291302236172) (lf 3959660571) (lf 3959660571)) (lf 106115691389105) (lf 61029808136231) (lf 3506533)) (node (node (lf 12953329823) (lf 7969849206241004863510) (lf 12953329823) (lf 12953329823)) (lf 15638143177) (lf 13503584176538181550126) (lf 125356808634426)) (node (node (lf 1417261) (lf 8560262115688654241824) (lf 1417261) (lf 1417261)) (lf 1008921229322191048) (lf 2089087) (lf 139653010145376)))) (node (node (node (node (lf 1409392645) (lf 1103472078054785036) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 101166210383910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1098997070630109332) (lf 3162371)) (node (node (lf 1812127763) (lf 7305577262904345001996) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1071978769453793374) (lf 1531963) (lf 1531963)) (lf 123710025212121) (lf 3350935)) (node (node (lf 103914386186381) (lf 936849887495585812) (lf 103914386186381) (lf 103914386186381)) (lf 14161633475) (lf 9076843046387410583718) (lf 3539325)) (node (node (lf 15235063971) (lf 8560289131788860375062) (lf 15235063971) (lf 15235063971)) (lf 130305886871693) (lf 2023603) (lf 112163608428616))) (node (node (node (lf 9887652997286160605188) (lf 1103500666028621846) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040468655) (lf 909828291610361904) (lf 16040468655) (lf 16040468655)) (lf 15101272265) (lf 3244303)) (node (node (lf 117108525670547) (lf 828750301761896460) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 7674755370644922777670) (lf 12684992669) (lf 12684992669)) (lf 9445746397715736690848) (lf 3195211)) (node (node (lf 6375612447) (lf 7010456384819777716246) (lf 6375612447) (lf 6375612447)) (lf 1468229558850879559) (lf 136904835899593) (lf 8412670146501176623132)) (node (node (lf 1026915284114751620) (lf 7305703374689027883040) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449731147) (lf 2089207) (lf 139651399532616))) (node (node (node (lf 647185) (lf 134702523875376) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 8781623053369664536624) (lf 105564995960976) (lf 105564995960976)) (lf 6510321693) (lf 3244315)) (node (node (lf 14563942551) (lf 936849886958714892) (lf 14563942551) (lf 14563942551)) (lf 12819325103) (lf 13134568226422340206628) (lf 3342681)) (node (node (lf 14966841503) (lf 792716002353086486) (lf 14966841503) (lf 14966841503)) (lf 57730333745223) (lf 1941613) (lf 8412724198492798189612)) (node (node (lf 10994520702001000833058) (lf 972865486348386336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 53331750395977) (lf 25502253148) (lf 9371954912317672259668))) (node (node (node (lf 3288604689) (lf 1103500669920936016) (lf 3288604689) (lf 3288604689)) (node (lf 12819308711) (lf 972886383511928902) (lf 12819308711) (lf 12819308711)) (lf 140202833862815) (lf 3391789)) (node (node (lf 102815008776339) (lf 720657308803399700) (lf 102815008776339) (lf 102815008776339)) (lf 106115288670369) (lf 135805726957799) (lf 3482023)) (node (node (lf 15100813469) (lf 909809593067536406) (lf 15100813469) (lf 15100813469)) (lf 13893214411) (lf 17114718415) (lf 109964048269376)) (node (node (lf 26941055082509) (lf 828755800930730020) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229322158224) (lf 1720444884563509310) (lf 139653412798566))))) (node (node (node (node (node (lf 548883) (lf 9150612004428334268512) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 936849888569327652) (lf 130304007577771) (lf 130304007577771)) (lf 679955) (lf 1153061708850118878)) (node (node (lf 11879456909) (lf 1103512765085892696) (lf 11879456909) (lf 11879456909)) (node (lf 16577454231) (lf 972888582535184458) (lf 16577454231) (lf 16577454231)) (lf 1144037465621381278) (lf 3391797)) (node (node (lf 102265185853586) (lf 828752501322055700) (lf 102265185853586) (lf 102265185853586)) (lf 9445602264933595480224) (lf 128108608413863) (lf 3449251)) (node (node (lf 15101075617) (lf 7674737329858134196246) (lf 15101075617) (lf 15101075617)) (lf 44535388921925) (lf 974931) (lf 123158187999296))) (node (node (node (lf 4630814725) (lf 1103473178103300116) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 999900283486847014) (lf 4228259887) (lf 4228259887)) (lf 66526963769429) (lf 3318163)) (node (node (lf 10403111059) (lf 8559955859918876213260) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8191291221909447508030) (lf 105015911211163) (lf 105015911211163)) (lf 141302345490641) (lf 3195205)) (node (node (lf 103914386137229) (lf 972858889278619668) (lf 103914386137229) (lf 103914386137229)) (lf 55531042086981) (lf 57731273498697) (lf 8412490002516081475612)) (node (node (lf 15235113123) (lf 828753601236353050) (lf 15235113123) (lf 15235113123)) (lf 1062963875027697804) (lf 2040053) (lf 9371900862525073948744))) (node (node (node (lf 112710479126669) (lf 1103490771094913056) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1071957878195994672) (lf 16040452263) (lf 16040452263)) (lf 1558297154291384394) (lf 3195157)) (node (node (lf 1237015) (lf 8560027917512914272268) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935505438) (lf 8781650087062056714310) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15369789635) (lf 3211601)) (node (node (lf 6375596055) (lf 720658408315027478) (lf 6375596055) (lf 6375596055)) (lf 113263121064130) (lf 136355080077512) (lf 123155772080156)) (node (node (lf 11745419427) (lf 936849888300892192) (lf 11745419427) (lf 11745419427)) (lf 14027448519) (lf 206716307161176) (lf 1671244))) (node (node (node (lf 1302673) (lf 134704671424600) (lf 1302673) (lf 1302673)) (node (lf 417811) (lf 999903583229689918) (lf 417811) (lf 417811)) (lf 15101305037) (lf 3244321)) (node (node (lf 1515669) (lf 1071933684510654476) (lf 1515669) (lf 1515669)) (lf 17114325151) (lf 1099008066820260004) (lf 3277151)) (node (node (lf 10625612834976808796176) (lf 101165136642070) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 128107132035271) (lf 1941709) (lf 105565599039546)) (node (node (lf 102815948431523) (lf 8191246169420499304480) (lf 102815948431523) (lf 102815948431523)) (lf 12396644407632368042000) (lf 2007277) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 1071957877390688292) (lf 130304007577741) (lf 130304007577741)) (lf 1744981) (lf 17249067257)) (node (node (lf 1712273) (lf 6051198665889813790732) (lf 1712273) (lf 1712273)) (node (lf 1107986675349635222) (lf 972891881070067792) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 53332690018337) (lf 3522869)) (node (node (lf 15944730714125) (lf 7010555462912068419604) (lf 15944730714125) (lf 15944730714125)) (lf 4765294659) (lf 135805726941383) (lf 3187075)) (node (node (lf 2617548835) (lf 8560199059796312801302) (lf 2617548835) (lf 2617548835)) (lf 44535388872717) (lf 679987) (lf 123158187999296))) (node (node (node (lf 10000375941) (lf 1103500665894404116) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 7305703380186586021930) (lf 7449468971) (lf 7449468971)) (lf 1549304248486494280) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 675616914483101708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846779546229620890) (lf 8560289153779092930622) (lf 846779546229620890) (lf 846779546229620890)) (lf 123709890896033) (lf 3162439)) (node (node (lf 8117414157133615939724) (lf 8781541973183208931348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 97926681115943859833552900) (lf 66527500738633) (lf 9371810766343270563868)) (node (node (lf 368677) (lf 828752502127362080) (lf 368677) (lf 368677)) (lf 1695823) (lf 8523817079) (lf 123158724870216))) (node (node (node (lf 112711552835717) (lf 1103509462792863776) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 891809487940780080) (lf 4362477613) (lf 4362477613)) (lf 1810525) (lf 3211543)) (node (node (lf 18656509975) (lf 7010555458514021908492) (lf 18656509975) (lf 18656509975)) (node (lf 106115691405471) (lf 8781623070961850581072) (lf 106115691405471) (lf 106115691405471)) (lf 15504007331) (lf 3342673)) (node (node (lf 12819112095) (lf 8191075027137100775446) (lf 12819112095) (lf 12819112095)) (lf 126457663250626) (lf 16040878251) (lf 102266124582956)) (node (node (lf 3288653861) (lf 855771894694527008) (lf 3288653861) (lf 3288653861)) (lf 14966972619) (lf 141303956185273) (lf 139651667968076))) (node (node (node (lf 1695903) (lf 1103500668712976446) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 114361557975108) (lf 12550824099) (lf 12550824099)) (lf 14832738461) (lf 3260711)) (node (node (lf 1777849) (lf 7969930265536739541004) (lf 1777849) (lf 1777849)) (lf 175926223028272) (lf 61029942616103) (lf 3514795)) (node (node (lf 10805829789) (lf 1044936278686892054) (lf 10805829789) (lf 10805829789)) (lf 128107668971721) (lf 15906480301) (lf 123157785346106)) (node (node (lf 12550791339) (lf 8560226086891635212320) (lf 12550791339) (lf 12550791339)) (lf 114912724066449) (lf 1941693) (lf 126458870415456)))) (node (node (node (node (lf 1597603) (lf 136354877866086) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 828755801064947750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12544200349672429731860) (lf 17249018049)) (node (node (lf 1204243) (lf 828743704692031500) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 1044953873154637912) (lf 16711688377) (lf 16711688377)) (lf 12986944728738600517712) (lf 3244351)) (node (node (lf 88521223397517) (lf 855785094202769428) (lf 88521223397517) (lf 88521223397517)) (lf 13624729795) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 11208532131) (lf 8781587010278994346006) (lf 11208532131) (lf 11208532131)) (lf 130306155323595) (lf 2007219) (lf 7822338331533634011208))) (node (node (node (lf 1646737) (lf 134702523662358) (lf 1646737) (lf 1646737)) (node (lf 11879702699) (lf 855785096081817648) (lf 11879702699) (lf 11879702699)) (lf 15101272277) (lf 3326221)) (node (node (lf 10182981046450943836164) (lf 8781325796003048243212) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 999917870841004100) (lf 12685107357) (lf 12685107357)) (lf 8302034753247350751392) (lf 3293511)) (node (node (lf 2214846491) (lf 8191327227616722354196) (lf 2214846491) (lf 2214846491)) (lf 1468216364308684866) (lf 136904835916005) (lf 8265060165114212745244)) (node (node (lf 125905692565637) (lf 828759099197227040) (lf 125905692565637) (lf 125905692565637)) (lf 7449747535) (lf 16712130791) (lf 9150611991234194735176))) (node (node (node (lf 918828891648401540) (lf 1103509463061299236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 864788446912544912) (lf 8781541988576371720240) (lf 864788446912544912) (lf 864788446912544912)) (lf 761885) (lf 3326231)) (node (node (lf 1237141) (lf 101164465553420) (lf 1237141) (lf 1237141)) (node (lf 17114341567) (lf 8781695132953935151192) (lf 17114341567) (lf 17114341567)) (lf 57731139018789) (lf 3178841)) (node (node (lf 14966579355) (lf 828753600967917590) (lf 14966579355) (lf 14966579355)) (lf 57729259987013) (lf 130857723052202) (lf 116559775957036)) (node (node (lf 1333122667527847972) (lf 8191210140623480274976) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 16040845519) (lf 9187586568371679461560) (lf 136353669906516))) (node (node (node (lf 2214731789) (lf 1103496271203270726) (lf 2214731789) (lf 2214731789)) (node (lf 169328146415636) (lf 130854232637508) (lf 169328146415636) (lf 169328146415636)) (lf 6510338079) (lf 3162411)) (node (node (lf 10404224882845128286226) (lf 6493929535256949604372) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691323553) (lf 108203214782563847118798918) (lf 3457383)) (node (node (lf 15100813471) (lf 8191210135125922136086) (lf 15100813471) (lf 15100813471)) (lf 1044953874766045382) (lf 17114718439) (lf 126456320278586)) (node (node (lf 26941055131685) (lf 8781623044573571514400) (lf 26941055131685) (lf 26941055131685)) (lf 8265082710607389065360) (lf 69826438225983) (lf 1867876)))) (node (node (node (node (lf 2483134469) (lf 134702523580428) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 891813892429758502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269653364884) (lf 3187075)) (node (node (lf 10134659219) (lf 7453151215494289850380) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1071984267011932264) (lf 34638576050203) (lf 34638576050203)) (lf 123710025212113) (lf 3408193)) (node (node (lf 121506572230797) (lf 999900282278887444) (lf 121506572230797) (lf 121506572230797)) (lf 15235375299) (lf 9076870068535266164902) (lf 3359103)) (node (node (lf 11476983971) (lf 828750302701420570) (lf 11476983971) (lf 11476983971)) (lf 121510062301325) (lf 1859795) (lf 116561655005256))) (node (node (node (lf 9887797112474236461060) (lf 1103509462121775126) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11745452199) (lf 936849889374634032) (lf 11745452199) (lf 11745452199)) (lf 16711950553) (lf 3260687)) (node (node (lf 10537312389) (lf 7305631306099873546252) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 7969930297422576746566) (lf 1564735) (lf 1564735)) (lf 9445746396616225063072) (lf 3244363)) (node (node (lf 2080595991) (lf 7674539171474529533974) (lf 2080595991) (lf 2080595991)) (lf 1468229558850871362) (lf 136355080093924) (lf 116558702215196)) (node (node (lf 125355399856260) (lf 7969786161343779700768) (lf 125355399856260) (lf 125355399856260)) (lf 6375989319) (lf 2023655) (lf 9372062992111659581512))) (node (node (node (lf 385055) (lf 1103500667773452336) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 8560289146082511536176) (lf 105564995944592) (lf 105564995944592)) (lf 6241820749) (lf 3277083)) (node (node (lf 1515671) (lf 972878683977744396) (lf 1515671) (lf 1515671)) (lf 12819325087) (lf 13134550210374361710628) (lf 3359067)) (node (node (lf 1318945) (lf 7305703369191469744150) (lf 1318945) (lf 1318945)) (lf 48933703852101) (lf 7315693645) (lf 123156845821996)) (node (node (lf 1342097980676988962) (lf 999887084515262496) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 101553310987325458780586000) (lf 2105589) (lf 125358553464916))) (node (node (node (lf 5436088337) (lf 1103503968455868496) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 999907981276201030) (lf 12416508055) (lf 12416508055)) (lf 139653010940110) (lf 3457325)) (node (node (lf 837756402579759250) (lf 7305631310497920057364) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197630113) (lf 131407277777095) (lf 3252619)) (node (node (lf 106113677893777) (lf 936831191234412566) (lf 106113677893777) (lf 106113677893777)) (lf 13758980291) (lf 17114718383) (lf 8412634137495366893632)) (node (node (lf 11068532859376786292772) (lf 828759099465662500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1008921229187940496) (lf 141304358953199) (lf 2031736))))) (node (node (node (node (node (lf 548899) (lf 9371972933313251541088) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 972878685588357156) (lf 95119232770189) (lf 95119232770189)) (lf 14295916739) (lf 1153061708850118846)) (node (node (lf 14026940557) (lf 5534689831825006821388) (lf 14026940557) (lf 14026940557)) (node (lf 855785096216887446) (lf 999910180299456586) (lf 855785096216887446) (lf 855785096216887446)) (lf 139652943691934) (lf 3424565)) (node (node (lf 1286173) (lf 8560027921910960783380) (lf 1286173) (lf 1286173)) (lf 9445602264933327044768) (lf 131407143526599) (lf 3473785)) (node (node (lf 123708011454609) (lf 7969885235038023893014) (lf 123708011454609) (lf 123708011454609)) (lf 59928820162635) (lf 974899) (lf 125357211287616))) (node (node (node (lf 1155205) (lf 1103478675661520916) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 1044936279760633894) (lf 7449485359) (lf 7449485359)) (lf 66526426865737) (lf 3326211)) (node (node (lf 14161207443) (lf 8781316788803793485836) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 8191327250706466537534) (lf 102816351084699) (lf 102816351084699)) (lf 123710025113761) (lf 3227973)) (node (node (lf 6936696433977169445004) (lf 1071938082557165588) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 97926090784102505085681668) (lf 7047274597) (lf 102265050841116)) (node (node (lf 8338730055520019054755) (lf 999900282681540634) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707854109071898132620) (lf 2007269) (lf 123158724870216))) (node (node (node (lf 112711552868493) (lf 1103496268653133856) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 7305766433879904206896) (lf 16040583343) (lf 16040583343)) (lf 1558297154291384346) (lf 3227925)) (node (node (lf 152834129715218) (lf 828753600296828940) (lf 152834129715218) (lf 152834129715218)) (node (lf 11732696719070832476190) (lf 8781587038866296668234) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15369789603) (lf 3244369)) (node (node (lf 6375858207) (lf 7305631311597431685142) (lf 6375858207) (lf 6375858207)) (lf 1035941177416278210) (lf 16040960203) (lf 9371954881531346681884)) (node (node (lf 15503515811) (lf 972878685319921696) (lf 15503515811) (lf 15503515811)) (lf 14966989007) (lf 206716307046488) (lf 123158993305676))) (node (node (node (lf 1433745) (lf 134705074077790) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 1071961177267748926) (lf 1532083) (lf 1532083)) (lf 15101304989) (lf 3277089)) (node (node (lf 1777813) (lf 7674737324360576057356) (lf 1777813) (lf 1777813)) (lf 9371810785588751483038) (lf 1099008067021611172) (lf 3318163)) (node (node (lf 10625756950164884652048) (lf 891813891356016662) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14027399367) (lf 1941677) (lf 109963645616186)) (node (node (lf 11611234467) (lf 8781541979780278698016) (lf 11611234467) (lf 11611234467)) (lf 114912858317001) (lf 2007261) (lf 139652204838996)))) (node (node (node (node (lf 1597573) (lf 9372063005305799114848) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 7969849213937586257956) (lf 103915460010125) (lf 103915460010125)) (lf 51133264076869) (lf 17249067233)) (node (node (lf 11879587985) (lf 6124985642184786214924) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287171734) (lf 999913478834339920) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 53332689952801) (lf 3391803)) (node (node (lf 18143888187405) (lf 792714902841458708) (lf 18143888187405) (lf 18143888187405)) (lf 5033730115) (lf 135805726941351) (lf 3219847)) (node (node (lf 2885984291) (lf 8781559988681230073878) (lf 2885984291) (lf 2885984291)) (lf 59928551661581) (lf 2023669) (lf 125357211287616))) (node (node (node (lf 11074117765) (lf 1103509461987557396) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 999900283755282474) (lf 4228243495) (lf 4228243495)) (lf 1549304248956297288) (lf 3195149)) (node (node (lf 1220629) (lf 7305586270103599759372) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 1071965570347876420) (lf 855786745484361882) (lf 855786745484361882)) (lf 141302345441489) (lf 3211591)) (node (node (lf 8117414155484147122316) (lf 7674755343157132083220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 97926681115943860034904068) (lf 8121032805) (lf 7822320292945868685340)) (node (node (lf 827429) (lf 7969732118148251156512) (lf 827429) (lf 827429)) (lf 5436465227) (lf 8121147495) (lf 9371954905720602493000))) (node (node (node (lf 112711552966797) (lf 134702523777060) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 936845484885573680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 794717) (lf 3227927)) (node (node (lf 1237139) (lf 792710504794947596) (lf 1237139) (lf 1237139)) (node (lf 140200686117051) (lf 8560289163674697580624) (lf 140200686117051) (lf 140200686117051)) (lf 1859779) (lf 3391829)) (node (node (lf 14966595743) (lf 8560009908611962896406) (lf 14966595743) (lf 14966595743)) (lf 1646665) (lf 16040681643) (lf 7527136367765052981292)) (node (node (lf 7046750245) (lf 7305766425083811184672) (lf 7046750245) (lf 7046750245)) (lf 16040714443) (lf 136904835801273) (lf 123159530176596))) (node (node (node (lf 1695919) (lf 134704133701700) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 118759604551748) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3309863)) (node (node (lf 972878685320429716) (lf 8781587004781436207116) (lf 972878685320429716) (lf 972878685320429716)) (lf 175926223028256) (lf 57731273252903) (lf 3391845)) (node (node (lf 106113677910173) (lf 1071957876451164182) (lf 106113677910173) (lf 106113677910173)) (lf 14564335817) (lf 1957999) (lf 1523770)) (node (node (lf 12550758563) (lf 8781587015776552484896) (lf 12550758563) (lf 12550758563)) (lf 123709085556881) (lf 1810621) (lf 1835104)))) (node (node (node (node (lf 106663500726404) (lf 139654620758136) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 828759099599880230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12544200348022960848916) (lf 17248821441)) (node (node (lf 1543675923) (lf 7010429357724455305228) (lf 1543675923) (lf 1543675923)) (node (lf 2039993) (lf 1071975470918910040) (lf 2039993) (lf 2039993)) (lf 12986944728738600452128) (lf 3277119)) (node (node (lf 86322065875085) (lf 101165002424340) (lf 86322065875085) (lf 86322065875085)) (lf 14161600707) (lf 9076870068535266394278) (lf 3441021)) (node (node (lf 11476967587) (lf 8560262110191096102934) (lf 11476967587) (lf 11476967587)) (lf 114912724082829) (lf 2023651) (lf 8265060189303468556360))) (node (node (node (lf 13422952580) (lf 134700241289238) (lf 13422952580) (lf 13422952580)) (node (lf 11879702695) (lf 101166881472560) (lf 11879702695) (lf 11879702695)) (lf 14564368585) (lf 3162383)) (node (node (lf 10537312403) (lf 828747003226963980) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 1044953867785797700) (lf 12953559213) (lf 12953559213)) (lf 9445746397716005191840) (lf 3342663)) (node (node (lf 2214846487) (lf 8560262109091584475156) (lf 2214846487) (lf 2214846487)) (lf 12027736546106405347394) (lf 128108608659657) (lf 112160655638556)) (node (node (lf 94569074278532) (lf 7010555469509138186272) (lf 94569074278532) (lf 94569074278532)) (lf 5302214727) (lf 2040055) (lf 126457259802696))) (node (node (node (lf 253969) (lf 134702523793446) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 7969930285327948841008) (lf 105564995961004) (lf 105564995961004)) (lf 6510321749) (lf 3162395)) (node (node (lf 1319063) (lf 891813890684928012) (lf 1319063) (lf 1319063)) (lf 140200686117039) (lf 59930162274341) (lf 3211609)) (node (node (lf 12819095703) (lf 828759098526138390) (lf 12819095703) (lf 12819095703)) (lf 48933703852103) (lf 129757540335786) (lf 1409068)) (node (node (lf 162734700625956) (lf 891800691847757856) (lf 162734700625956) (lf 162734700625956)) (lf 8781650092566125297862) (lf 9445854496202495295672) (lf 139652204838996))) (node (node (node (lf 3288473613) (lf 1103500669249847366) (lf 3288473613) (lf 3288473613)) (node (lf 20669825044) (lf 909835988728627270) (lf 20669825044) (lf 20669825044)) (lf 12913288357932668928030) (lf 3195179)) (node (node (lf 102815008792731) (lf 828747003763834900) (lf 102815008792731) (lf 102815008792731)) (lf 106115557171377) (lf 128108608643271) (lf 3285391)) (node (node (lf 10805813393) (lf 8781505945485701529622) (lf 10805813393) (lf 10805813393)) (lf 1663051) (lf 16040911055) (lf 136351925076026)) (node (node (lf 26941055131661) (lf 8560289137286418513952) (lf 26941055131661) (lf 26941055131661)) (lf 941365585509941392) (lf 1720444884563640414) (lf 136354743648356)))) (node (node (node (node (lf 4630618117) (lf 1103500665357533196) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 909828290939273254) (lf 1433647) (lf 1433647)) (lf 1098999269854716052) (lf 3195139)) (node (node (lf 10403094675) (lf 7674512144379207122956) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 891817184522174526) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025212065) (lf 3522881)) (node (node (lf 88521223348365) (lf 1044936278552674324) (lf 88521223348365) (lf 88521223348365)) (lf 1017928978064261315) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 12013854883) (lf 720660607338283034) (lf 12013854883) (lf 12013854883)) (lf 130306155323533) (lf 1859763) (lf 8412670170690432434248))) (node (node (node (lf 9887797121270329483268) (lf 1103472079396962336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819226795) (lf 972878686393663536) (lf 12819226795) (lf 12819226795)) (lf 16711885001) (lf 3293455)) (node (node (lf 14295474325) (lf 8191075021639542636556) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956091) (lf 8191291226307494019142) (lf 69823350956091) (lf 69823350956091)) (lf 6913040483) (lf 3342667)) (node (node (lf 4228112411) (lf 8191048005539336503318) (lf 4228112411) (lf 4228112411)) (lf 113812943986883) (lf 128108541542600) (lf 126454307012636)) (node (node (lf 125355869642884) (lf 101165807730720) (lf 125355869642884) (lf 125355869642884)) (lf 7449731143) (lf 2039929) (lf 8265096220299510841420))) (node (node (node (lf 647199) (lf 16443179076) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 104465953226814) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 3375389)) (node (node (lf 1777815) (lf 1044936278015803404) (lf 1777815) (lf 1777815)) (lf 17114325179) (lf 130307766132901) (lf 3391835)) (node (node (lf 35736342732817) (lf 7674638250666331865110) (lf 35736342732817) (lf 35736342732817)) (lf 57729796874309) (lf 7315693613) (lf 125355869110316)) (node (node (lf 1342104577880973346) (lf 1071944679626932256) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 12396576851988690042896) (lf 2105581) (lf 9150611997831264501844))) (node (node (node (lf 5436219409) (lf 1103509466014089296) (lf 5436219409) (lf 5436219409)) (node (lf 12819259559) (lf 1044943977549987910) (lf 12819259559) (lf 12819259559)) (lf 123160269275294) (lf 3522861)) (node (node (lf 86871888846994) (lf 7674566191972782178324) (lf 86871888846994) (lf 86871888846994)) (lf 7121298999747529801888) (lf 131407277777063) (lf 3375481)) (node (node (lf 123705863938193) (lf 972859988790247446) (lf 123705863938193) (lf 123705863938193)) (lf 13893198019) (lf 140203773452463) (lf 116561118134336)) (node (node (lf 11068532859376786243596) (lf 7969786163542802956324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1728595) (lf 141304358887647) (lf 2080894))))) (node (node (node (node (node (lf 1161964990027153412) (lf 126458870415456) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130303739125925) (lf 999900283352629284) (lf 130303739125925) (lf 130303739125925)) (lf 14295916691) (lf 1153061708849987774)) (node (node (lf 1319057) (lf 5682263784414951669772) (lf 1319057) (lf 1319057)) (node (lf 1107989974287270054) (lf 1044946176573243466) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1843297) (lf 3473717)) (node (node (lf 18143888236565) (lf 828753600833699860) (lf 18143888236565) (lf 18143888236565)) (lf 9445602263833815416992) (lf 131407143526567) (lf 3506553)) (node (node (lf 8265006124671624773776) (lf 8781541974282720559126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 44535388921869) (lf 811091) (lf 126456722931776))) (node (node (node (lf 1220741) (lf 134702523645972) (lf 1220741) (lf 1220741)) (node (lf 3154468903) (lf 1071957877524906022) (lf 3154468903) (lf 3154468903)) (lf 66526963769417) (lf 3350935)) (node (node (lf 12013756563) (lf 5903633720499123699724) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221098) (lf 8560262132181328658494) (lf 855787295844221098) (lf 855787295844221098)) (lf 141302345490593) (lf 3260741)) (node (node (lf 8117288054694580748428) (lf 7674737328758622568468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 97926681079912863791333380) (lf 66527500755017) (lf 105563585773596)) (node (node (lf 1351717) (lf 1044936278955327514) (lf 1351717) (lf 1351717)) (lf 1062970472097464460) (lf 2007253) (lf 1638472))) (node (node (node (lf 95118293049477) (lf 1103500666699710496) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 7674701315354766327856) (lf 1450033) (lf 1450033)) (lf 1558296054108602394) (lf 3326229)) (node (node (lf 152834129715218) (lf 828755799320117260) (lf 152834129715218) (lf 152834129715218)) (node (lf 12953575611) (lf 8560262138778398425162) (lf 12953575611) (lf 12953575611)) (lf 1892579) (lf 3260753)) (node (node (lf 10805829787) (lf 7674566193072293806102) (lf 10805829787) (lf 10805829787)) (lf 126457260597442) (lf 15906463915) (lf 125354795368476)) (node (node (lf 15503581351) (lf 999900283084193824) (lf 15503581351) (lf 15503581351)) (lf 16040730831) (lf 141303956300009) (lf 125358016593996))) (node (node (node (lf 1695889) (lf 134705745166440) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 108863999754308) (lf 1466531) (lf 1466531)) (lf 14832804045) (lf 3326241)) (node (node (lf 1515681) (lf 7969885229540465754124) (lf 1515681) (lf 1515681)) (lf 1581121) (lf 1892455) (lf 3408225)) (node (node (lf 10625756967207516225552) (lf 936849887629803542) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14564270279) (lf 15906676941) (lf 112162668904506)) (node (node (lf 12550774955) (lf 7969930276531855818784) (lf 12550774955) (lf 12550774955)) (lf 123709085573321) (lf 2007229) (lf 9372062998708729348180)))) (node (node (node (node (lf 1335443) (lf 126459138850916) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8560199067492894195748) (lf 130303739076749) (lf 130303739076749)) (lf 48933972254741) (lf 17249067201)) (node (node (lf 14027071633) (lf 6272559594774731063308) (lf 14027071633) (lf 14027071633)) (node (lf 1107989973884518550) (lf 1044949475108126800) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 53332555800657) (lf 3506491)) (node (node (lf 10478164982626875817996) (lf 7305703368091958116372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 5570601027) (lf 131407143297191) (lf 3375485)) (node (node (lf 2886000675) (lf 7969930271034297679894) (lf 2886000675) (lf 2886000675)) (lf 100344237589254090412032012) (lf 2007267) (lf 126456722931776))) (node (node (node (lf 11074183301) (lf 1103469879702585366) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1044936280029069354) (lf 7449468967) (lf 7449468967)) (lf 12691900407449987481672) (lf 3244301)) (node (node (lf 1946329093) (lf 7453160222693544607756) (lf 1946329093) (lf 1946329093)) (node (lf 12953559227) (lf 972891874627551300) (lf 12953559227) (lf 12953559227)) (lf 141302345375905) (lf 3227975)) (node (node (lf 8117414157133615890572) (lf 7969930269934786052116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1630279) (lf 7047258185) (lf 9150485866255372320796)) (node (node (lf 6778363941) (lf 8560027928508030550048) (lf 6778363941) (lf 6778363941)) (lf 5436465223) (lf 8523800679) (lf 8486529204579442917448))) (node (node (node (lf 774704907479523460) (lf 1103496268921569316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106114751783085) (lf 972874282441408560) (lf 106114751783085) (lf 106114751783085)) (lf 761941) (lf 3277079)) (node (node (lf 1302679) (lf 7305703363693911605260) (lf 1302679) (lf 1302679)) (node (lf 12953575599) (lf 8781650092559614853200) (lf 12953575599) (lf 12953575599)) (lf 1859747) (lf 3490133)) (node (node (lf 10671579287) (lf 828752501456273430) (lf 10671579287) (lf 10671579287)) (lf 44535120453701) (lf 130857723248842) (lf 8265006130714777223212)) (node (node (lf 7046832167) (lf 7674701306558673305632) (lf 7046832167) (lf 7046832167)) (lf 14966972615) (lf 9445854497302812360888) (lf 125358553464916))) (node (node (node (lf 113261375897744) (lf 134704670638148) (lf 113261375897744) (lf 113261375897744)) (node (lf 20669939748) (lf 122058139484228) (lf 20669939748) (lf 20669939748)) (lf 6510338127) (lf 3408169)) (node (node (lf 1269787) (lf 8560262104693537964044) (lf 1269787) (lf 1269787)) (lf 175926222913568) (lf 56631493189671) (lf 3457381)) (node (node (lf 123705863954589) (lf 7674701301061115166742) (lf 123705863954589) (lf 123705863954589)) (lf 15638077641) (lf 1648378493358686254) (lf 123157785346106)) (node (node (lf 837765199746654370) (lf 8191327234213792120864) (lf 837765199746654370) (lf 837765199746654370)) (lf 123709085524113) (lf 1153055660864929980) (lf 136354475212896)))) (node (node (node (node (lf 1089541) (lf 1103463281961631756) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 855785095410728998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1098999269854716114) (lf 1157564758855778496)) (node (node (lf 1812111379) (lf 666609715228344332) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1044957171689521246) (lf 16711688377) (lf 16711688377)) (lf 12986944727638820388896) (lf 3309887)) (node (node (lf 103914386186389) (lf 891813891221798932) (lf 103914386186389) (lf 103914386186389)) (lf 15235342531) (lf 8781695141208057757862) (lf 3473789)) (node (node (lf 12013838499) (lf 8781623039076013375510) (lf 12013838499) (lf 12013838499)) (lf 121509793849485) (lf 2023635) (lf 8412634141893413404744))) (node (node (node (lf 1155085) (lf 1103496267982045206) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 891813893100847152) (lf 12819243183) (lf 12819243183)) (lf 16711885013) (lf 3211535)) (node (node (lf 14295408787) (lf 6493974566855176880140) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 1044957166320730180) (lf 12953559197) (lf 12953559197)) (lf 9445746397716005126304) (lf 3162443)) (node (node (lf 4228128799) (lf 8560289130689348747284) (lf 4228128799) (lf 4228128799)) (lf 1468229558448218178) (lf 136904835915977) (lf 8265096193911231774748)) (node (node (lf 125355869642914) (lf 792721499911225376) (lf 125355869642914) (lf 125355869642914)) (lf 6375989323) (lf 17114783975) (lf 136352864600136))) (node (node (node (lf 385041) (lf 1103500667102363686) (lf 385041) (lf 385041)) (node (lf 97318457409680) (lf 8191327243009885143088) (lf 97318457409680) (lf 97318457409680)) (lf 6510321741) (lf 3195163)) (node (node (lf 12416458903) (lf 909828289194442764) (lf 12416458903) (lf 12416458903)) (lf 140200686117023) (lf 13134568226422340206660) (lf 3277145)) (node (node (lf 14966579351) (lf 7010555464011580047382) (lf 14966579351) (lf 14966579351)) (lf 57729796874311) (lf 130857051963562) (lf 136350985551916)) (node (node (lf 1400875) (lf 936836688792551456) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 893021) (lf 123159530176596))) (node (node (node (lf 5435957261) (lf 1103509465343000646) (lf 5435957261) (lf 5435957261)) (node (lf 12416606375) (lf 936857586492899398) (lf 12416606375) (lf 12416606375)) (lf 140202833862863) (lf 3326251)) (node (node (lf 102814874558611) (lf 828750302298767380) (lf 102814874558611) (lf 102814874558611)) (lf 106115557105825) (lf 128108608643239) (lf 3309935)) (node (node (lf 12953329821) (lf 891795194289618966) (lf 12953329821) (lf 12953329821)) (lf 1486230763086635074) (lf 16040911023) (lf 139650460008506)) (node (node (lf 24741897609229) (lf 828753601907441700) (lf 24741897609229) (lf 24741897609229)) (lf 1008921229322190992) (lf 1720444884563640382) (lf 1884262)))) (node (node (node (node (lf 2483200005) (lf 1103509461450686476) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 936849888703545382) (lf 3288719403) (lf 3288719403)) (lf 1777753) (lf 3260675)) (node (node (lf 12013707411) (lf 7969660049559096819724) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 7969885257028256448574) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025179345) (lf 3547567)) (node (node (lf 103914654638221) (lf 1071957876316946452) (lf 103914654638221) (lf 103914654638221)) (lf 46734412161093) (lf 1908841) (lf 3408255)) (node (node (lf 15235080355) (lf 7305631313796454940698) (lf 15235080355) (lf 15235080355)) (lf 1062970472298815690) (lf 1728691) (lf 116561655005256))) (node (node (node (lf 9887797121271134789636) (lf 134702523744288) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16040452267) (lf 999900284157935664) (lf 16040452267) (lf 16040452267)) (lf 1117015867454554312) (lf 3326223)) (node (node (lf 14295408773) (lf 8781370831999322030092) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956079) (lf 8781587036667273412678) (lf 69823350956079) (lf 69823350956079)) (lf 15504023779) (lf 3457357)) (node (node (lf 6375596059) (lf 8559982887014198624278) (lf 6375596059) (lf 6375596059)) (lf 127007486189767) (lf 1117020816129425608) (lf 1277980)) (node (node (lf 6912598055) (lf 891813892027105312) (lf 6912598055) (lf 6912598055)) (lf 7449862223) (lf 1693419988264484952) (lf 116561923440716))) (node (node (node (lf 647215) (lf 134703463465030) (lf 647215) (lf 647215)) (node (lf 483379) (lf 891817192172601406) (lf 483379) (lf 483379)) (lf 6241755165) (lf 3178785)) (node (node (lf 1319061) (lf 891789696731480076) (lf 1319061) (lf 1319061)) (lf 140200551866543) (lf 1099008067021611234) (lf 3440987)) (node (node (lf 53330676293661) (lf 7969786155846221561878) (lf 53330676293661) (lf 53330676293661)) (lf 57730333745221) (lf 7315497005) (lf 9150611975841031946284)) (node (node (lf 102816082665643) (lf 7674737335355692335136) (lf 102816082665643) (lf 102816082665643)) (lf 12396644407632502292496) (lf 2105565) (lf 126458065109076))) (node (node (node (lf 1187981) (lf 1103503968992739416) (lf 1187981) (lf 1187981)) (node (lf 12013854871) (lf 1071965575314260038) (lf 12013854871) (lf 12013854871)) (lf 139653010940062) (lf 3309873)) (node (node (lf 102265185861787) (lf 7969714097152671875092) (lf 102265185861787) (lf 102265185861787)) (lf 9445602264933595545776) (lf 135805324288199) (lf 3408249)) (node (node (lf 123708011454621) (lf 999881586957123606) (lf 123708011454621) (lf 123708011454621)) (lf 113263389532354) (lf 1144045712428351662) (lf 9150539929242110165056)) (node (node (lf 97318390292645) (lf 8560081973902582349860) (lf 97318390292645) (lf 97318390292645)) (lf 696403) (lf 140204310388959) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p20420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0a5e4c38b00752bde0458af6978f0f0c1a14bc5892205925c5c0c70c3f13fc30f4b8587860fca106c20f041a17ba5b9c48b02ca2dcc0634b3f8d6e2cfa5a5c2450afd2bce20780b28e33056423e471789da1c4e1858334842b0e740294211842a17ac10847118ac617ba386c62f0c9a0312385c565042d0bb62ec869d05d91bee1d983dc8df3182c579440186d218ea146c64d16910a16142859905190fee20083fa8def0ec45c246f5876e2d2a379c13517811bae38987108cf31c4c33c46458df6191235bc70b1715186638586188d3f1c2c35b469d8d3e1a72348c69f0d211a2e34f868a8cfb1a7c33e46e98dd61ba2370c6eb0dc11b3e37586ce8ddf1be437946bf8df21afa36cc6f90ddd1a6634c86d88d971a6436546a98d321aa2372c6e50ded1b8e37a86e28daf1bd436b46658dea199230ec70d0c391a8e38686a28bb31c642ec47118e22176238ac7170bb1189638a85d8800f1894003461f8c3e001a30ec61d000d186630c8006969302645a44add82662b72588c5a3162117562d185d495fb168c57e4aff8b462bfa572c08b15c92bc60478af089bf169426f44e58b4a1392270c5a509c1138e2d284e2883b169c20e44198b4e106220bc5a7082d106e2d3841a8b9f168c2e745d38b46174a2e8c5a30ba12c1e1898b06978700a4576467f811619fa5bbc60d0bdd2c8e1228b5e9607159c2f74add812e041c0794127899a0052092c1270bda049235ec615056a2b7234bc13d16ed1a4e2528b028cd31b9434b43058cd21bec34942fd860a178417e46558d321af231ac70b0ca9186e03c8b230922186c31a4bc1812a03125dfc089046a2eda5dec2191777020c12c4bb981222ede1488258976b06b43764bb3832606ea5d8c19303712ebe0318067090919d633a81dc8c7700a401a40618c7601825d6c0db051d2c8e1d68b22975710e425d4ba986d200d25d3c091078601ba5d2c091078a01ba5d1cb5300792e8611c8258973f0ba40b14b2180c22c8431a4b9d87020fd25cdcb7302cd2e660488b968d731c3435c4b97846601ba5cac083172708d40374b9180ce01b412b4b8f87a6121206bc28f01ae0a1a5c6c06704b118fe31f80608d2b018c03482568587018431d86f50d2a0b0a5c5c63500c12e2614d82c4970f055c1474b85891a0f825c1c2e704b12d0e0038061168618725c0c06d07f12de624683b116f12dfe36083e08d4b1bec3524b7d832a085a35ac6990d692d4e5a9806096f706540da46378c6e018232bc29b00c2195c0794aeb80c22bac1ed4b7980c20f84575caeb0c692dde04c80c483b30a6c0ec4b7180d22dc25bac24b05dd1a36389868c96e719343314b7180c609625b7c08d04b12db636586990c652dae11a825896af020c1048b5696d3060c25d46278c4e1b2a5b3c20904ad2d962e08b638bb21bfc38987108ce31be433847038b56170236ec7130db91c0638187008c7b18f403046cd8e261b32592c25f04e11c7612f826e8e371c7438d8b2496c302643104b5f878e01ba5aec3d309012d4603f8b5096b7064c0da467580c22d0c33a46738e1619ca5acc6fb0cd12c8e03e80608c5b09bc59185c08c531c3431645f98c5217e25abc02d009d2d56386867496a718d4385862a96a300940274b4f8d6a189e03086270c7d18e631c8060969b018419a86390d5f1bec3574b4b86220cea33fc02915ed196e1e0806e8c47188c03046218c420182326c6fb0c99188e32686fb0c711886310863a849b018431e824d0c4619fa324c70b0c91193e37a865a8c43188432780c4969304ec0624b478a6a06ea5a2c3cb09091aae38586aa8caf195c5a1c70d0c6d2d0617982e48c37186c59fc65f02c919ae32786f50cd519b633086438e1a190a0dec6230cd906de0db800b03792cf605181029677090459cc19303912cde006801303692cd62fb86298e3618a4387c70f0bb12cce044825696630f3c2424b2f80d60b92596c5a708ce105a595c19d033e1682594c5a70bdd2c9e02183a8964b16ac2fc4b238dfe1a0e38986829643186c36083dc963f056417286db80da120a24ac5d9092a1b6c3884b1d8b6a168c30982930ba11b9e0cb80148927124c36686db8e261b9a342c271033317640cc86848cbb1b6c38e865c963716c43024b198dc21bac3474b178e3a1b6a58ac7030d09100e15b85ee87f70ffc2018325000e1a84385861887e30fc403383fa9627169426f85e9082d2c4630585ce961f0f3c58044ab862612aa3b9c5290ee5175630885d4961b0ac41554b0b80ce11f2584c6b109ff1bd432744f5868a13d427f85a083331c0c38a4197832e06642d04b0787920d0a582c3d300dd2c0e1e28b01829a11f257fc6130ba92bf62d985d295f711c424a4af988c60ea257bc36f00692bd62d185d495e7168c2d885d095e31294577c3c507f12bb6044803495d71c2c36044af847215fa255c3c906fd128e25784ab0bdd11fe251849b0bdd11ee23f806b08f52b961e18ae495d30f0c1b2834495cf0f0c1b2834295cb0d941fc469b8bb20bac38887130d352b8e23585ee95c3110c2ec86db0e3a1c3a56fc19b03dd1bb62e084d90dfe19ee38986ec83f707ec2ec867b0df21c5a56ec56b08c617ba1f7c59f0b2e053c0a8828887cf0f9c1f7806e95b717dc37e8ad98e3a1c6a56bc0a901f92b563f684230fa1101e20284070029) (ReplayFast.packedGroup 6 0xdae1b583610a2d1ea621084230f51212664c848909222122209c8ff125e123449942718826162c1384c99908e123443f40f188ca03c25f9c07317e52dce09c8b728caf04f432b42fb827a0bea01cc07900712f5e0398bd698a30f146284475876211d237ac1430de92e261148b888a0b0f442824c818aca326263ec0971901006e00d8c7c989b0ef462647b58a421ed25e4c0771791300e00c8c0283b308a40ec46f780f61bda57dc44d15f5326e0a98c9a9967054c07e4c838032320a638c46b18e1319e2b28c6698a70214629420b810a082a5d4c089175132b63078cac982715846094c9d82a6327214ec02505392c6e0a98ad695bf182c58d423b84762b7a658c3d3195f08fc03742cd859a1812656c2d30d1d32ae0078009037532a61bf8bce994f167c1454b5b80522d6a652c30b066d16a60c785a8994718343034ca1805e030261cc5bb097e144a3d9c08904b11ebe3d98c390f5d2c1603f8b04993f00941b7829c97f301fc5fc46e189f61b8264ec0a90205326e1e584808e4706ac0d687229933079c1094c9782ee0adc3078300992b08d40e444d78ab6135a1c7c457071d324e235812e8073043401c4c9182260142208c44f07fe10425ebc01917ad323e1c3870c895b127c23e44a987f212a42564c8d8d720dda645c13500f21882256c4ad0bdd24f6039893c99132c2419d470d8032025409a870d1905321e0a180c6807307e401c411f823e17ba641c10d19053216102804e990701cc01d4c818032042c0594bd7821a2f5a5e6c01900e62f3263fc4ff019531f60fc803c98f712fc26f4c79856603f217ac2f517cd31de2278c588a371a0c13a45178a36165428b4bcd821a2f3263ac5ab0be931ce116862298e315ac02683a896c304ec5b04c6f8dfe31b6341826e98c306b438e4bcd80762f340594b118b622c422fcc44d0bf1308e2da829318c1308662e826e965329ec2788a9896330ae46104ae386160d44199470f801a004c20384188d771a9435d46e187a20d12348c575098e144a101c23b0406095a347c5b90c0918061598ae286370c6c2d045a9844e070214ec07f006903c615c812b17f6027408140438b5a1fdc30685850b52160c61182bb05c20b8c16e876d008603c42368601098e1a3c37085590bb21c3c3488b17053a110c0eb83750aad1b8626385850b062ffc2a8837503ae110c58c829c8d1f112c228844f0f861f442b18b2881e318342d480f08087183402180f18ae6180a021c5ed0bd60aec23684770c0201bc2638bff0aa20dd40eb829d0d1e1b84224844301e2114439f87c300860fb41d44c238b5216b43fb860d0ae6181232ec2af1845043e32e810e98d716dc30146d18b06161436846858b720b4c3424c698b5616fa29ac4bf0a69319e26081e10aa10e962ef85dd06f20e92632c44d08e2110a631c2b90ad6013410b4c618c26173a517ca2f11ba07d452048c78876174229ac53509bd22c60fc88c6915731844588383115531861c3838912f52d0e1888b4298bf1b3c20848f591ee23d4084889298bb1b64343419983321c7262dc6ff0d061c7262cc3ff08251b4620982710d161b42342c60f0c0d097e12f868498af08ec0cd81c898ab08d459c41a18342068c2d04c5398320ae40284c518906313e03183f6989b13c419c4475891211d2559cab3091212444ed4ab3956612344ec4c4b8106080402945f78b5e17da624c14b00dd311e0468c45829a01ba621c3d1069131061198256987f0f0c1fa4c3d832a07ba61dc8dd003224723dac52b0f6930e629385210f611c6e38d86fc986f0e1c1c1889695e700845794c35847a01ba619c4ab1863158c2a84c2f812a02644434c2d814e040a615c4c90b761682614c21f031a07cc0ed4c27877a13a419a4c2580da019c0e4800b0069306e1e48c1a8c4704d431180ca84b7020c029425584b6019412a4c23858e09941534c2188d601340974c1f860e2e9425d4c1d87a615fa60dc313068930660428052982f1b3433d84d70b0e104260ac1e71619304e260854e982305fc1804c0f8b56170a262c4c509860052606c423082602b409783a902b60f5c24b417d856217ba0b7c17d02de01ba605c1e70aa130260f382a6853f097c14f49a987721ada4b9c009036924f60b18bd5007124e649c813b12e524e649e8939028626a249ec141027a051449e4973827e04f44b94c078c521ab2465c2250462232a37ac6f51612031a602c01900e6300c37986490c55300e0868038980316940dd4bff898e153a161c22305d20b0a5fec0750712007401e4bfb88ca04ba5fcc02500a12fde0a780a301f52fd62b583a6897310e4259c4b90bbe12ca5f9c03917aa05925f8caff0baa061a5f7c077003a0e2c01e4bcf8ac22f3a285c02906e200d2093c4cf024d1416008809f01420d2c282850b0b412fb623485ee8ceb0c5c18a85a08caf08a432b42fb84520a6c33a42f785f60bdc2f74beb87860d1210ac3c506da0fe2105c20b04292fa61ff844297cf024412c4be582aa01ba5f1c4c109bd2f8611c82528c6b0a6c11486350ce62f8400081dc97c30a6c09e80f297bf099415542cb859601ba5d2c23702b22e925eec15916092f6e24883da97b30c2c1994b2382aa2c8a5ebc16500762f56314866097a70f3c1a54b05848a2c125e8c3cf06912f3e2608554979b19143174bcb879e)) (q (ReplayFast.packedGroup 6 0xfca697c08507820e540288cf7801a0dfa66bc4c10aa1335621e86f8998b0ebc3104cc188ae1baa177c07d05dd320615982a898d30dd42a74c098562302262dcc0b03ce33da605c5651815311e28785c29713184c6624039803200e209ec13d17110e3e026838e980715ac48d4b0582b22c125e4c2b11901006e03a801a974301cc60143a38b6a184414a88c6858704dc16143a1874617a41d0424f84a2093c0374aaf89920d0a2bec5b70afa1812555c239188d0b5e16b82d500dd1c6e38d8c68954b03341454a618b2e16640554a5b80fe014a261c4c309bd295e00c81371279143628685a094ab05641724a29802a03dc55049f98bc204ba458ca29116227e2516c455092d269603689a493df08cc11c8550938b29544dd49a580ce094a4b9c01d179120560a88102901b003c4b94809891617cc24489ec8fcf0c641bf4273898209ca3ddc24103911ee64f78aa505d2295a3d6ca61152217cc54a47a38b7617dc2d0479f8356074a36fc1ab0e391afe14580a50b411a1e032806305c917de13385f684e709cc2a845f784d200521f9c3c507e5170e12181c88b5716ac2e145c994b62aac17489f482d704bc096816b0205108621085c90f45173607281248b97167c14344218f761f9c210880c8b93109421187ac89f3298451e82e9138912060ab828488971ee41ec87ca8823027c05085a082eb05d466a438f88d62fd215ecc5b0e0509ce2b284c109be15945d0851f19ae13042b28555079a0af463d85770a6a13e461585a50aca0ae430b85ef08d613042aa837f00220c642d0837504ba11a422581a7071e082412c8063011a040c09280ad04e61a04345879b162e1c242e288151a5e33fc221438f8572159417dc29d042d0af626085650aaa0f342bf8cd7098215942aa83cd0ada01940348239048609142b28c6307ee13042aa8c2b06fe12040088319020613042b2855518c612ac15c8217006e069c28f83751856169440485b50a72168412e82fb089611a42e485cb057a1efc3b38cc10dbe1c7215ec41104de1a1c34086bf15b22c5c2e683d9071e0c7c3b487df057a17da2e6ccc10f3d10463bc84110ef9172e14a8d368b93202c3dc87e50f962abc18f83d90b9a29aa17dc5ef0b92172c20b8aaf1a6e11c45318a7b151a288c4d28a2d147e0ebc03e818f05f534de3d5878b0f8a1f5c3b7831f057a2972557c80b0f721f943e583d9155d104623884109013069c69b881510121dd440984710e3a16bc69d4cd78982159426f8565174230ac0d3851f0aca0ae42328cd71a6e1fea078c16f00de01040784cfb8b821c0c67d4d379a6e170437f86831a7b1c743b64ba1857208641098041174134ee340868b15b21c242fa85c110292abe18f8421155d30ae2d284c10aca079c2a88555079a34ec1bf8319185534ee16584c10aca079c2aa855105720134235891b18c60dec10c823903620964046801501ee04aa390c72118e930ae0f382b904ca340c6158b4b054d0b2e0f3865c85930b2416547c1889e1f0269cc17907d212e21c9c3930bdd34de2d587fc9a6b165c20b45238a46204a228c4510f7d34ce22787e29a630fa45d54d2f87fe1f4a2c2c58509b134b603d8b209a572db41ed4d29889e1f5a024c049192533661e5847c95b70f9466c45c395b6170a693c3d308f9124e32186ac88230c7c1ec842109261042692c4210f4d348e14a85ce9a43159c26f4d1f852a174a68ec00f002610223ecc0670905138625f84e08f5311ac2b38cfc8f471f6421387a285d7092c175479b95461ea43cd87d29a372b244f8848d15a1334613682a695471f3466887ee954309b415449d395422a8c24889d29543122c24489ce94ab123452a49d193a22a842468aa484db09ac13680149a3302cc33681649a2f14cc2e94d1588d202f4689c4350839344612e826e9a1f06ac1374d0d8a3214541e883429a17159c29a4d09832e06d2683c0ef088d341613282dd0551340e13282dd054d31b621e8afc9843159c27145b18c1616c2376c6ed0dfe162463645858b0a3082680c02b009d33fe23887ee99fb01241d44cfb8b5a1fe267cccab17bd33de2ce82a699eb099416c82a699e7092c34d47c188a21f02674c5a304ca16d42d04c5f848e33a2378cc5f0de12c9e2358b268237046c10c4cf18dca1aca677c68b0b0a09ba676c58d0b1e144a675c2650b760a2a674c15b05dd16c62d8860286370c6418d4ccb88461fa23dec3cd00dd1cde1578265058e0aa2399c0b119951cc639987bd0e62115c39b47bd88b2117c3de473388b6115422e873299cf00b40284ccb8da2332a672c2dd0b72181a671c26518552f7e07e8bde99c30b6c1534cdf854e054407e4cdd880e105a66dc23d02a20b9214fc0ef053d30362118c0d0b8933661f5806e99af168c30885ee99ab05ac0374c0d88d61bfc38386cd0dd2303265dc5b70a391c8665d872099a710943d34cd1884a1eaa667c289199b053c05180fc9997170c138c6ff0d061b341384cc9811e0fe2637cc6f0b8931ee2998c7a998f28ec4d9848d147d33160b8829706011e6e213879a9987146c37f4cc187fe31925dac07d16412c562968bb48dbf2c5436f4cbf801a06ea65ec2bd0ed9246e0d984e29227244c48f85f3123532ee380870299731d2405887e2996f051c0374cb58dd61bfc3814c998466096247fc6ff0b7d) (q (ReplayFast.packedGroup 6 0x2bae6ca83ad00f60da401a8897186e003437088a5068a2234117889301d6036c44f888509220d6c09a8aea868b0da42818c25068936ee044806e9b7304dc11186b69b6f08a431c4b998442089c4488b99111d36d633a8ae69b670c4c5734dad80fa0d3c3628b0c970707645c18dad11212e0e03d8311075a022461b8db311422e0c09b8135112a221406e889f17ba2f6c45286c50d5e0cd4278828111192e0e61b80891b3601ec1d6849117b61b0436386b70cca08745c181669b6730dc03d83ad091a0f6c6d8c6c50d5e350a6d6cdad026a36be6c788849b5b359c1d6807b1b2f1adc3608d9900f634fc44f4d67843a087c1108225111e22346b388a483b30d546cd419d8336064c108889d075e07c46ce888900f636b415a82190bd204bc0ce82f1112506760cd888f033a06240078895054e365c11480fb0c6e07644434dad8336064c5b582109b57222c6d4c1d11121369e03380891122369c1b481d11145369e00983429b4b0d0c03380349b4701f41f04d97826e05046cb4da1819e0a226cfc2791125367607388929b23073c0e588a31116364433f889c9b2313c41de807d112603ac073889f111234fc1aa8d910d89366e44f8d9981d6224a6cbc88501aa2222364c6e50d913656583889a9b270acc6494d918d5e0cd418588969b1f036c449433b89e20c2c1de833a92970ae4020812e91eb22d447a484f928e12244a5477f8562213a394c77f01621ca26c6c46b073d24b66c6892d071222726c6c38b0706226a6c5c30b184d35ee2d28bb29ab304d40654d3f875e12441aa83e09a4700341a24cc3812a18820eccb5503b12dde01580c096870e0c5868b15991a1b0a586c3831ab120a643a80071051246e1e8834a90e72db41ee486d8c422d3c429c0030665213e5868151054d05ce0b984b49097054c07f4085810a0e6c1f9479d89a61e72422c5b51a45210e14a8284908311945bb443188c210c420e483d8a2a204a2ccc5990b3a144a41dc3b5168520de44584d3112d20d6084816490631abc19a482f8a5a06b46618702903314b46bd473988b2115439c4759879a0dfa391c5691235187e1008b5085f70f345a540d981b20a22003c2fb000e168c3fd4007800e108c69f40c9812a03220c8c18b032209ba25ec1ad03561d6219bc58904dd0bee2d387d0800f2c54003840f10e2001c207884101660dbc42e886d01b620d437981350c9a02c433189d2816716942d18542803f04343914007800e16942d381ad0f9d001e00f8b15000e0bec429884d01b620c404a86f30c96194c3218699066e0a7440c8019021a02ca19bc34d06de10a4248884e85f72c5440f834d05f6219c06d883b0de6192c32986a30d6a1a64214849110fa0d944388877061612f419b42fb903e169401481bb032a06240db867f05f6187a40fc5a5005206ec0ca81b70bce178c14e8bc3042d187e1a6861f01b62174430885f09220ebc2148ae30f9b1aac369461f8b4e1f34248886d10e620dc010830b012a187c37940078b4a20fc425883d01b606dc33f8029105e21140dd80950312065417d8843108200846a2830b000d0bee2f385e306d22ea417d401f962a107c2f285db090e12ec00f881f109619fc41e481f8116363431d829d006a213440c801701b601cc0868d191061007e20f85e50bb612ec2438b150b4a168c00f8d8b1b1a0a742a18867103e036c039810d1a3220ea6c6cb15069a0dbc21488670da6036c32486f31075362e2d285a310960dbc2a145858aba16126c4c17f0969361e3148c8290f7107c424887b1089361635586a090f7122c248887a9a7f1fb40bc80b10e7d2c562d187fb0b4a1f4e29687f2897b168c2d3840f00420c2c1948d3f0fa612f42ad85ad162906060c084ba9b07008469f4d818aca131c2a84d7f8ae6154260bc09d19652fb62d382b917d9104620880148b0b06bc2c248ff982e23fa6bec5a104fa14726bdc1ad0b0935e62b98cac95570f4c5554d778ae616c26bac5b70ae6145263ac47118e9346604a81351a3135c62f485ed042d33762348cdc8d770c341bb86bb064d296e0128a5a933700b460c48b59ae2266c45a4d738bce17940944d71821a22d22e5c5970b9535be6b78a091482072c5124d6f9ade07440e68a149adf27ec0e789f685af183c16b86069adb119c20e4cbd8f1232f43fe48b9801a00d245ac8b9020e22d26b5c351081e1cb24cdc10b1335204e40985290a5a203a684c0291a11204e408852510252f56297881082d301cc0868c8317aa05a26b4c57703d215420d0c1a103dd359e0cd84fd0391359604980fc9ac716f42a14d6180c601ac1fa4d5f88c2357a13dc28104f60bf26afc433097535761d983bd11c92e6e09a8b9b0189356e3548632978b00a40dd81b50ad2137a4e9c07b178927464e989d096d702245b54cf187920c4c1a54cd784722e342574bdb86aa2f6a2b7ccf10add1bb62b08cd68b0b1bb42c085848ddb1bb42e04d59875a0f7263dc5dd18f5355e1e5837e9aab119c1d44d5382e20b4417e4d51852205dc17e4ac5876e0ec41df8ac49a9f13c42758a7c9a9b051c047865a9a97051c07d411f8242047a5a0c14b1681001e35a80068bab17541fc4d4982862f026a3c3bb15c535161d78ae29a870ed41888332834707bc0d1854e9a83028c6594d3f86160d4469dc40f064934de1b6808b093e) (ReplayFast.packedGroup 6 0xa0c1ab83350622226c09e85f1090902ae53085990a26166c055450d8a1a0f3c4508d8f110a0eac0a183c3113a1a5c58ac0930cd7015c310450d80220d0c28686530d960d346ce836506ce222444e8897113e12446b08ce28a1b363c442850d026a3222286cd8f110a024c06245078cd616a217ac131039e0bd2178c13100e21a5c03783c711390b9628485110b410a0e045889c80af0a0c45282e51132015c02f80930262205c13482f109ce13f42b98575044e228c0528885090a228464386f50ca6226c35a854d0672223c1ab8b1511390bc602b821d001e0722141c23105062252172c0571b9a015c00882311b9e2292141cd9f00ad089e283850c80af22341108891026208746dd888d17322274113888f044222441168895045e229402b821d012604c440b83d31142370c6e48b4105ca09a444482e705e2152c24686bf05062e6c4424dc9845e22941e6889b07a62284113888f045a22541518441110d370e117857911492e6611788a502620f1c5cc4b159b96089c446492d87660f5c44d892d19c60c3458a4dbf82722de21b1c363178d36de1d982310c71366644c834d1b3213c44468dc30ded366644c830b075e0d3419a86af0d8a1bda6b2c89711320c2c1d7834d0d2e04c41e58d65114a367444480891b762e4c5cb8237111a223c44a84f1026e20c46db4d6582620f2c6264d618d2e358469f88989ac30d34248869707c60e042554ce38d2e0f5c44d892d075a0f6a639c3d10262313611c8dba976f0ec434b83d11b3a22240988c73112a091417a861b82720ec434b81310442186c5b08621020a3594443433b86de02440988b5f114a2edc4468d9d11121c5c450813906752d7e11c8b5e985f072c0e7888b0cfe228a429c853190d22e664e8d7c83b708ac0ed47179b361c5c45c88911146022c31d8b8983a2222a45cc3c5011604c44518b930316223238bc08b078a367444481310e2e22440378b93174a08e44468895114a04dc19dcd8f0676221238bc67f01160f1423a88990262225c185835100de224c6b38d9d111201e444580db110a04d435e83bd114a090c0e5888c8d7b2d3c19944759796003423a88a315ee0c560068ba91122359c6ce888900f20c4c44d8897062a004440b889d125a0eb46cc889f09220d6c1ed86c10d6e36e40998895110e2f44671881488eb2f2c189889708ea0e84496889d06ba1e6223acbcb011622e21a2c131043a089417acdbb1121062e0e681cf11162f0c4484149837a16a2098c1310316227444980eb113e0d6c44b41318316227409883ad11360bd444c8149113e05461b38b068293062c44e8131076222840ac889502ae22140a6888902a630bc34b849117122e6a098c18b113a04c40a48889068a22540aa815102b2221461788a1018e1af432943458316227434b8475029222241a2888d026208b403086650e2e22140ab88a1091a059c5c4c06300d20b9c174825911211c5e1a2888d0316227434b8131045a36fa35ec6cb0ded05260c5889d0d2e0d1444681310292051c0a586bd11091a5e03d8c8888eb139c17a8899031622746ce888908ea0d9c44b889f09220bd444c8cf10316227444d892d061a2c541ed447585ea22640358348827b153409e42f585ea221423a80dd0d2d1b8e1a78bd88d2f062c44e82f5110a052444481571142123444f84b306aa1e9223ac18b113a0ebc17a888502620d144468149111201ec0aa8895045a018437186390d5e055c450806b00d20d3434b889f08ea0ce462685f109ce15fc45246bd912a30bc11686208d2f0d341b888a30e2e225a17acd9b191237240c5c345111a018c6ce88890316228c0e68893111618ec06d82f5110a1ac427f8d5885eb062c4518345111a0d341b28899112e13b4652418b9b3a22241a2888d102e0bd4448822100f2062a17ac36f00d6018c034825717ce0fe435e8d6083170dbc0c588a105ea37620c5c18b02ae22120c5c153110e056444a86970cd6062a17ac3bb1ba622620c5c345111a19fc445818b06de01a40e081cb09ce224c44882f517ce2e242a04dd98262018427f8d8f110a36744448345111a3764617815118e622526ecc131018d375e075889e9ba70efc1db88a511360c4c3704daf80f232266ce8888868b0d146d74bb98ca61ad419c4345868a139c6eb84fd0a06229444c83bd112e367444480691bb222741b78c89112a374c03c8893177222426ecc3bd061601ec1a78dd3066a2254358815102b213fc6178c871141375e0e288a3176e22440e8888b1bab00a40dd84bf178937266e4889c868b018c0348b390392222c0058013006a0d144518bbf83a2224c5df8890868b36744448371068a0dbc44f8897113222746ac8b091a8904f609e888e9ba708c46e8c3bd0c4507fe0ff82569b9f143c48d4dcd9b3e22526e5c21f045622444528091078e2e4a6e4c07b1ab234fc3658652976f022411a8bb71125371e1d68dc5861a0dda6e1c30b00f60ebc36286cb0d5e0cd42738c57111e08ac575863e991309040458d9d111204d401a889700160c2c0e484e71912032a574c36511722ba26e0c1411b7f18e43108b59000207026dec21d046a22340c781c10cd62d22575c135110a04dc14088948677225c045803515d6226419d8c7f98fe1ac2575c0291116072c44888930112039c44481cd114600345758ae71139)))) (q (q (ReplayFast.packedGroup 6 0x2240458891113a0ebc1ab81cd111a074444588930052064c13b8015044e0c2418c8897066a226c3578dac839b02ac17a88a2833b02ac451819d111a073417ac06500ce0bd20e6c18f113202ac451819d111a13b40c588a51b3a22240988317039a224218bc88d0156073c4514259831e22640c588a50156228c6ce88890262073602b82390a0e096444e806f11360b9c34b83af06ae0f4c18888a1066a04e424686b10cca059a0cec18f1132062c4528d9d111204c41218c570b862ce4575888f0016222c0e6806f006a0f1c1a6819d1b3a22240c588a5078e22741e988a1091a1a5c1d583e116f21b1c10f86651122059c17389a4839b02ac45180891b51063e0c7818b114a07341e880330691063e05588a30316229463988910a1e063a141c35d161907fe0148b7a839b062c4528c7311220f4405588a3026206f60378243031f073c446418b8156228c02a818b09ce13ac274888d1132063c44e869707660734445802903262ce400a806506120c4c0de889711360d345a141cd8156228c0c584e9113213ac44684e7039a01946d381c8839b02ac451818b09ce13a444c818f113a13ac4468d9d111204c40de834d06ce225c44f8491125a0f245c98da8837b00d46128d22831f022c574418b831e22740c58899077a02ac451889706a60c2c19a86b3037a0a0c446808b0156228c2d481cf039a223c448888b046607fa141c317031622641de80ab1146225c1a9830b066a1ad46ce888918ae223c1158aeb0c7e36bc4488c5505050c5e0c580ab0ada015428b83170052064c00a84c90b76144a18bc56d0156062c28b88a3177e222a18ac2250c710a0e05588a3031e2274445818b11320ef444b835306160cd43568b550116223c6d5818d046a095c0f881da831f366c0c588990156228c1ab8697077a36744448d3f0d8a1abc19c418b8156228c0c783c30792227444d82831122062c19f8bc3112e0e8461b84e1106e0d743cb418b831e02ac45183c3113a367444483cf1142123440384b306ce062c612888c8507063c123806700da02ac45181cf03a222344458283067e18ea0c7c0ab114601540c78891039e0744446888b0052064c00a83171789063e05588a3068a3674444813101122e5c6dd8b93111e08dc446818f112a062c09b8365113a070434b8b591b6d02ae055889d1b1e221423a88a50a1a22641b484fb0dc2306c00983151136311c450888d176e366a286c50d1122359c6c78885015622746ce88890d2e366c2ffc3af026a0d5443644758a1a22446b380ab113a1a5c6ce88891b1e221409a83b308ea365c44c447586d211d44498599111a0da46ca850d112202ac44e8d8f110a3674444861b1bad16661b48503184a0d22286c599114a14344494599815622746ce8889026231cc28388991706226a286c50d112e02ac44e8d9d11120da444c8d99170622846b2889a8a1b225c075850c88eb11d4450450d8156227444f835b1b3a222424883b30d2e363c44281350f4a12cc23a889917060c2c35e889b07960d12055c6691ace36bc28f80ab114a0dbc6c788851b3a222438b88a1077e188a283c3cd18990cee1d7834f0e2507666ce8889075e0f4c45081d9091a368a141c8910392064c5c44149875a2d0a09ec4c109c502ae04580ab11220f1c098813d185e223209ec24300dd02ae19d88a28127159410d405781222d7a02ac8170022143444c80ab110e029c054805507560ef41dd83b5075e2294450889b113a0dfc2a485a10bfe326c1f4871680ab322402a813d11420a0c6c7888500ae024c28340558b32223428688991b1e221402b80550c7a22942788dc1112a08dc6c8889080ab1664446850d1132363c442809300aa36bc44882390466031c452888f0ca213c40a4463d9b1e221402b8093048a22540a086208b33166411a88911b5e363c4428241112a050458a4599827a22841418d8f110a015c0498d9d1112141e09a862085e30f2c5804283826201c434b806f078a227209ec13d111a003c1418daf112208d431e84e703910a0e0498d8f110a050c335413d827a224428688990506229427882f11b1e22140a186f485e3363c44280930466223c2838c86850704f44488d8f110a050c02b809304720bc4310413d9b1e22140a18057012636bc31040ab827a02ac4528d8f110a04ec286889900ae024c098823905e20a0c0378091198a2272141c0ab114a363c442813b0a1a226402b83ab079a0f1c31f889b113a1ad418881d9066504f644885991b5e04f4286889902620a0a2cccdaf015622942868899026201b409e83bb114215ec24240ab815622446d78598815729842868899015622342788d8f110a08cc6de888e8b3314342cc889894c3143444c83bd015622342788d8f110a04ec37ac0570126188431ec50d1132363c4428093026201c434b806f113a0f141e088a10dea226a055c00f015618f46d78c95112118f631e813c895b0f14256463d8a1a226409883ab077a0ebc452889d0486022c03740ab9b3e02ac451863d0d2e36bc44e86698676224231ec0ab114613f42868899114a16661de813d9b1e221409d8b1481572254077850d1132363c098851f0156090c09e828387560ebc141806e827b363c28680ef0a3e02ac12182f109ce221409d889900ae024c098863d0c7e018433486b509fe321c45083d300de) (q (ReplayFast.packedGroup 6 0xd40328b3903262e0c529820703e213dc2dd8bc30b120a746bd88cb04fa242c4ba88d0921700a445580350326019459c8b8314a613dc2dd8d7b1afa101c103808b00ce0a740dd8533087e2be43f3854e9197089411888cb136a292460280e512150cd645581f100b62f0c19a8231044a25844ab828101ba29224abc029115600d40328b3903262e0c27b85bb1786162414e8d7b12be255c4a088a901ca35f40dd88f3080e14cc00c810d087e121c5f94961866a08941188029115600d40328b3903262e0c529820703e213dc2dd8bc30b1235ec20f896112ae09e413e80ed12eb0c642a74961844a08c402d88ab005200d40458bc30b120a7414080d31196291c4da890b092200640868bf2866b22ac5e1833512c2036c521433583e2017c1118aa9066a0a0406d8a64866b265c01488ab006a019459c8193170613dc2dd84e7011601c42c4829d1af6264c459897506aa09e413e80ed08220c64184898d0e2e0cd45fe898095530374075896c932f265c1408aa894a700a4455803500ca360459c4a319292101c515c4b30f35087e10f8a53045628aa10fc21f044a28c24bcc14318fe25e24e7c1350282273a18cc5a1063210425c9c3cb0fcd2ab6556838b11d12e264ee838b117d0fbe1f7869696db0ecc09d80991686188403d89b8927b269c53889c911ba04ec49e46c987c21b242b8493d803a042449e4571876608942b84989957e329455848ab832622ac4c4476b89121fbc3b582bd0fe12b4e1258760958f0eb41c383db007b2db401e4a0f91de2b4c5538935158e01dc1188a0e969b2e2439d4b4788c21072508c40708352446185899891a323444dd8c05122125c64b88a10915722ac49f4999877a2d324c5c40f0de922ae0c988ab1313170c62b80290dda06ea4a4cb9308f90ca62078021065122ae01488aa909f11b44a4848b109d25264c7848d129124fe0c98dd4915f24fc4cc8441131522ae0c98b468e2f22ac38b88af0716262219ac62f0c661abc365833507b62614248894497370ba45af4a0f8032283a5cccc05121d2e4e242860d0c090936174824c92e30ba44b84b89889e117c3df4b83832630e40dd4b79877a2ee40654b5f8f1a14b43c843e187660f825acc1f116b52b4601481ba959b14e418a4aab89822aac3e641d98c1a328c25a81d909612ade12c83cd181527e601681ba93eb2b543fd470b8aca133c0f285508a1b0ac40f3870a855b1434156445993f21cd422c87c4850701f414149eb980e2fba4a6c06300d60fe249bc13902862532478c8f113d6122468d4411804e1042478c48b1a3505a649b8ad1156e27d44788acd09220e2c0b44b4f9536353c5124b4387662ed240ac81502492d065848b48967b15742ad8750962b10d46b64b0d8bda2bbe2f583a88b13021c31d44f38b1213ca294c5ad0a521702575ca05147a072c5104ae98392315c11a8210955715dc5ff4a61851a198a514c3570482225a508c0db1291283e1c383ad174527e622b845f0e851c562ce87148e531cac6078728935f1da40588724845308b41148a128e671d1c3ed87331021269605b80bf002920d60998834906f131c41b41d9811e07624bcc3bb067117fe03d85fe91170e0c6e3409181222212371c6151115126e1d786e2810b126c042495181222f82496c4c71ae924162658d6891ff0a446a9466b822219aa461c14f167922961598a288d7f09a435f42c380f20b0a451c4631a6122862a7855507a232ba040c08119211b9e01786e6906b01cc41a489f82e20bf244ec4630976226e2ee839e91330d4c6c548978b2e329a44ac36f18e1224e33f8a8a9123115c191842311fd0bfe30782fe911f1ad419d488d838a069219fc61508ca0adc60f833e911711946c448898ad605f20ecc3c703b1221e29b8c6c910b0f1c1fc478184ca029c6a5472b8f0202c439548378ae620c65ff8557102f159411d47cd8aaa153c3dec23f0afd1ed60f681a48e2b0a24145824101550a6e509829b142d0bfe17f86068c03158c300413d8ac204f219bc1ad066d1b661d783dc89b300741928d5b00750cde38a85d90db21a2c19b41af8aba06bc33d8683066f0cdc26c47af920a26bc4618951141e323c508462d826a0592290c5210b5a18b217fc60f06020bfc55586048f2f0ee46e24717915625e2389c03703ea22c233ac67506851bd61dd848b06661f3421446c787820dfa336c9d30cda2bca35ec06b189d1a5e04e80fc8cd70274293c14701f9148e0158050833b0674291852b0a4e203a291c523102116a60d685a904e919a66c583bd169d19461518c9c8c7f003c00481b88c7b15940f382b10431186e2ef83a882530ae409445a998ba136a289c4610975143663c82a68a0f090c3de44c987963112157c2af060111d60a98cd886af165c2cf8288868b170c2a8433f8c2a0adc60843178ad60fd218ac56117c50bd60ac848284b315940f38554844f16742ca828683b3091462441cd80f20c520dec5df13f106763d787b50f6d063e2bf83cd0aa9020e04182011881062e1a68b068263127c57740ab9656072202ac19d09ce01540558259112102ae02a818b114a02ac4518131031e22741e381bc831f01540ce84e7031e22640c588a50156228c09883af06ae0c5c121806f079a076444d86c5062220c202ac19d09ce063c44c818b114a02ac4518055102e) (ReplayFast.packedGroup 6 0x162414e8d7b170613dc02d80c5019a081c02f8355043e09fc13d8959128612443648dbf0be212144bf427b86aa0cec13d86af114e1b1424883e084ff22cc13d8980843f0ebc1aa85ff12f20ce435786c5043e0f6c1f08b88843f107c243847d117a09ec559405f8b76139c038806700c6087c4a389d713da0c2c1a883bd12f226645b089e9139e268423e8d7d0746017c64e421f8b76139c038806700c609fc10f847d0746017c18c8d590ca61ad46e88ab106a2262218cc4e7132625ec1a88911026e04cc4b788b91275087e20f84b3043e0eec3d283510c4625ea13fc487091611f410fc9911ba22b3a103c029115600d40458207157e019459c8b83018a107c27b85bb00ce018c10f83bf07722af455c83191291087e01488ab006a019459c8b83018a03340458207130616244ef805b00e2188a103c029115600d40328b3917060314066829d00b6022c0388589040e22b445d88e911be04d42488d5d06b6189c1f04207805222ac01a806516722e0c06280cd1786016c2c4820712ee0d6c1c58945130e087c2488b4304fd033620f80291156064c01a8065167216ec045806700c6162414080d3019a06ec00a853312921c3c515427f92b6292c069838b17ae243a10fc207005222ac0c9803500ca2ce45c181bb0a66137410f80c5005222ac01a80651672064c5c184f70b76022c03380630b1235ec4a2828104fe0cd210fc207018a00a4455829d006a022c2488137043e25dc1408a9c843f0d6c1c5879915f21eaa103c0c5083e00a44558bc3006a019459c85bb170613dc02d80710b1235ec061820713ca27541d9835b071600741ee8b2116da1b0c0a0899f0c52273401d82791afa04141f780ec840f00a4455829d006a016c0388327040e24ac0718a7e840f22ac14e8029006a01c402d8327018a124409a83b30d6e18ac360820712420d6c1f0420781c62d6c0f88bef14cd0316062820701c6039453c4207818a22ac14e820711ce03ac46a4207843e0314103805b005222ac01a806516722e0c27b85bb00e216246bd84f911f6279404a83b30c4204ec0a08143133e273430489e289f3087c0628207005222ac14e803500b601c409a8327125624841d9838b003a2d645d14327826a0254386862107662ab210fc0c5040e00a445580350116162414e88e51576277c072892716b23012062c207005222ac14e8193006a019459c8b8301161624062821f064e03ac4f388eb125e06d60da81f118090c9e01488ab006a019459c8b831af61624038808b0b7613dc02d8207018a087c19388fd13da02541de86210276050c4e789a10c1227a2193c8ab0b1200a401a808b00e20a7419383bd16b22342193c1350c42025448c421f81c6039444940c5840e016c01488ab006a019459c81931706139c0388bc30b120a7410f832709f20d3c19d89790d621acc27f86e5018a038c07288da818b147c27381bb00aa14cc04a86f3018a22fc0a085710e361eda27cc32711560a7447080eb11a50c9e45580290b1200d403880651672139c02d8207075e2e0c27b85bb1af609ec19380e501d613e447c80950c4204ec0a08143133a272c4ed86099afa194464e8baf0542340a27cc3af026a188404a8914864f0ebc4ec81350c42025449180e314d909ee19d83270d5a13443148bb103e22fba10fc029043e039452c89bb149e04d41a78910843f06ec268821f00aa22dc466888f0de5087e1d78327136e243409a8cc2840f00a4455803500ca2ce45c184e701162f0c2c4829d040e087c13d8941115225744af80e511e604344ac8973180e0cea193c38b003a0d3c185833b1b0a0c9a13dc029115600d40328b391706081c13d80eb043e022c4b38207005222ac01a80651672064c5c1827b037614cc075821f0a3e16ec0d384f905120974304834f12c5182663787b689f300a4455803500ca2ce40c98b83037613742998207043e13dc2dd808b00ce0a746bd8d7d080e10fc57c87e70e2e1f0a13dc21f005222ac01a808b0b12263c13d80e312d109ee0768279052225c44be834f0ef1087e01488ab006a019459c85bb0116019c0318bc30b120a0406d80dd04f613e44a484b311261de43c5834f1565081e5ac8207130a03ac4b2420791562f0c2c4829d0502034c06d80dd09f224a44738a9f13c2043452b405b91562f0c2c4829d00b62d6c0f88207043e232c14080dd153e088c528421f843e08944748ac113ca3014072892a843f29444dc88cf01ca2e62103c8ab1786016c10f8029006a019459c8193170613dc5ad82070a3e16ec045806700c616246bd81a7083e2ecc299805f0a9e0c644a484b30c121dac118822514891dae55f876b1585232e4c3822512b50cd620f8a310b410c660c98029115600d40328b390b7616246bd828104f209f418c80ec80bf107c033806304ca1684203879b09662ebc16e894880b72d6c02d8029115600d40328b3909ce022c2c4829d03e20cd4465805f11a2238c4f980e5120202544ee888f0189238e455829d0b1200a401a808b03e223440328b3909ce238c07180e51529238e4768c050de6238c447c88f0ca523b602a892513d60cea468cacb13da23b40728c051261017e02f805b0196194c35a833915c60d5455848cb866a00a4455803500ca2ce402d84e701162f0c11288cb16f20d541a88a4c9197089419a80291156))) (q (ReplayFast.packedGroup 6 0x158c23383a689d71ec427584ed14fd1ec650d84e9144d1ebe5478a71071623723d5c00d068d1e960c785508b3b049c2a8450f8a1e310a238c4710fd90c762ce831c8f332f4462185b088e311c43fe4781811e0fda3bcc4530e75114622784508b0f0a7410d44158b0e10521f0cc77015a0f82155c0bd0562269413581e305561dfc34b476b82a62d1213fc24b0ea9023613f808d07b91d9603d8d18843f108c10f441b80f6106a289c6150a251a4630686908e27115460644c3844a2d0a123c2470e2511a603c8db888370ebc5ed42738aca09ca05cc51f08d2130c20d80b900291ce62ee85e10425096e104825a8e6714b43ed4731887218545b447298c2a060c451436b86d634d428a471b8faa108c3f840f9856200440048cd11542077c07c806e8e2f332c3e746f188e21faa10bc21704251b9e1718da089c326bc13a43038b7213820c2c24f030a0ad418146e5889e2d32052c0a505111386148828683b30ad4270417382e611dc0ec440388ca185420146e381a6225a364c435082d1ace032806d07ed0c563e9851f0629106e00486b30a3e130c2d284df0b36165420d434598ae0d12168c29105a2033c142421799ce085a359c51f09c9061e033806b030d1a462dc82e308f2181a328c55b198106e6009800d0371189e62b8b39042502ae1ab80aa8347068c2a945138866060c289462380c61f62170cbad050d0b6e170806e85b30b6416d806e8c130a1c14582d917c917e6233841708ce172620289a50839145e28b8515079e2aba2c8c21313f2085a2c1c009008e205220dc6e7083515de1e1867487cf1a141e98cac864f09942bb418185220c9a0b9c4390c1a05cc1f38180855f0b1c157458184d22a920ecc60d03b1138616984e0817302e45084577858e333c39b457585a201ba2b8c7db0aea15c440045758e7211743a045718b7a108c39945598562316a1f7c46b07dd04ae026846b02550cfe23885f882ff05fc19f86e287c311ac1f045118aea15dc03745098aea1a441e48bfe89f3085c0cb89f882e711e40b9410f821e111a17ec2d3195a0a4402b82fc89c316e414882fe8303060403741d983b2180a1c3c4e109f20e1c1c188d289f329a41c588d689c32364540838914d5135e0d380ad09ad13762fb828a828b02f40a244d79632317c13f442183ca15521eec2b907b910665de821288230ac42084413824e302a208c1e71a050fbe0268b1918e20e3c6a6812c843f116c191821f0b02160c37884d687c30ae4026838f025a0dd4683425780d2018c12b88fe87bf158c6bf43dd8ad6013410c4339898e15cc2ab4335824e1682193c2d3192d0c662b285ee85e7131c2b985510bba31aa172c5bb069502360468c98858729e451084f115290aa62b28550854b0ebc199427f857201342b5821a843f156c4484207898e15cc65d41f383da0aaa0d0c5a1054a06820b4c54f0aaa08fc0d0414b8eca0f643b3414588d2107207dcc9308d62bba02fc027006900f602f85090a1e016c2cc84e1053a071c01e808916d6095c01a82e7184607c400480270406051406e80e9068601ac1e483cf02960b1c40a80fb127a22ba0a5c2b503e60c020a2c2b503e2017c1a1859918460b9c288850f07860f241e7814b02d203b425988f105020c042ef841d0f362b2455389f111de2ad449a838b028a2f5a0a5cc2301aa0bcc0c1817705120d5c3c0841912721e6c103403d838e0a7402f850f00b61664270803d0502087c04380df01d2052c57e820300de0eac1e183cf1536290448e896b00ea2a5c11280950286188210fc1c500be1424288805b0b32138410f80e508222bf413bc20310cd087e01e829d00be166402d8bc70502087c13b8a4111ba24744b589c903f2301213bcb070f5d087e287850909c2080c4228b0703e501d603a88d900fa232203ac07500ee28ea01ec5090a1e1664583803d108a07ce2ee854e807b016c1a18067006a009c00b83cf07562b9c14e8b07043e166428785110a12017c270820303e600f406e828904ca08ec2ab403d84ee23c45388a0914822374547807d03f200f20f9c29d00b607cc049427b91ba04344e4421f80be0354288828904ca143c2848b071061081e5078ac8819b176c2f3830680bf09e407580db01ce038c148829500be0a7402d859909c22dac1018211053a2c1c1a18ae7079e09dc3d784b304f5017e287805f0bd603320f9c5eb03e5017e1038da50062017c28785e90199017e14a829104f20a7407580db01ce038c287805b0b32017c2ee80cc8407080c29685310f61080e5ea87b6807b0e2c01e405f8b2217bc40b85910bde080c28785110c0a04bc20e84e10b3e0a641548b1b096a087c02f850d0406158c2a38b85158a09fc16184bd141a26b45cd89fc858727444278413138a050404a82230586188403e89e684ff1084551880913a1017e25a855900be158c2a38b850f5e09ee47884bc80bf12d40f8888900be2e14398842111e232d419b8802843f12d420e82030ab2158c39886eb0dfe087a13bc5c902d1087e3cd89330f721ca2103c20704ee0b92103c5e303e7143c066cb0717fd03160f988c080b700a40c988ab006a019459c805b0b32375202fc99513e223bc6028934807b00f41ef405b915600a401a805b00ca2ce427e893e80b7064c01488ab006a019459c84e7011601c403380631786) (q (ReplayFast.packedGroup 6 0x2fc0728363098a1b8c5894363944a204c496847b08e2288a068c491091226c45878a22817b01c40688a19017a2e140728a1b07c6288205eca1906c6287418680d1081601c41a680bd0a46231400e8389064a1a8435583651a86286a1b1c0d1069701c41e083f681a303940688a1b078619a4233807110aa2cb42cb859b0b3e15dc1a5836309460daa068c0e50cd2288420580d1136228641a8830b0dea115451183e508fa056424044d99692268a068c0e514422864349866b01a2288c4d189531682351a251c8971646172a22acbc714360f8e1a887a68367037c4d8417580ee21cc01d416f87161362084c38b1a5625ca038c06300fe021c46289b100e20414086810902de241a038c07f118a022c50f8a19071605d45108087136212440d9807112e618cc1d2c6cb07c50e3e04c82fd81a6254a0bac08b143e01c417e8a1b00fe231404389b114320e2c00e86d90d8618a40388063190605d401d42fd83660bde1b387a6855f153451341b38116287c0d9829f94420d6c50c417582ea241a0d9c08b143e06cc512835d143106ce14f834d0da2289c0458a1f07660a7c1a68071160e286450e838301d2022403f80dd1362285446289530366089409a8b52853f022c50f8a1b069e28620fac0dd12a506ce64180e5120d05ee1c48a1882eb0414084816f8d2e268a0b6ccb3134505ae0fa854d1425051e41685ee825b2cdc40684088153092c0d585d70dfe1c2433c8683015207f2095c5a505f902d609681d7053d02a6687827504c61a741758b75026e2f3422a8bd6811b0ae4095808d016a05ea046c2b908d60134096814702de13042d28711185605b4046861702d630b405485a10bf62114633837902e905be23585a505721c440b6804d0ad221042518273074a07840b7408d82da2b342c4808c82db0ae40b6812b963204ac04e817b827a0abc0d9416d88d615a42d282f702f605b463181e1071e196c638426d985609b210bc9ef042d105636784148807169420147a3951e30ec54388b911b919762a18276864f0d446a386b10dae10b2165c10911b90b1e1638291064e0b2c32e81eb04ae1e8a193cd51064d1e8e5c88dba8ebf06b40d5875e8eff184446345f38b66345a224c56d0be6304c1ba8448852717646778b6484db130460185a50562079c60582590f62334413682fb182a1dfc56b87a281b316d4309829301b22c72299c5b30a651e36473878c91df0ac40f38bde836706cc0d88014911b0ed431c461b8bba186a119c219043608cc3d948538bc2177412a8b71172e0862400c78d0e8e057c40047cd979e223461e43a1827a130468585670f9a2f3c609806707ca0cd41d0802d1909083e0168c531336083c23f468f8dfe1bf436e8ad90d1d1b4627d8c42868b315c36883448db30d3c36c43938c921aac1dd885287230e441c9427f84fe1e22476c06d17190c6e18d837e8fb316d43ec457f878e15fa475c371082d23a650d83bb144514ce29985ce91cf092c3ae48e5808a2be20f1c1e30995238e3dd85c315bd1c8e0d9813c880f166c391840691c30a741d040a5814a168246fc3ed164d100e2b0840291b713043d248a196762ce41218ade8e630f2445044dd83260d1217fc02901ba137217ec46b1605060e34882ff030617b417e87308e6f0954101854313fd0c9e39b85bb064d0ad615a82fe815716d42d180ab0509235e1f3847d0d09114e2298748855f0dec1c740d984ca0b1c06c82ae80930adc0bb804891ab099460448d1886e2c72467c379034514462888c30919b0a7431d808b0751232e57283a082f311940bc8baa916f11ac67e48a587d62c9a19ac56306f20f1c6c640bb880e0cd2024c0bb0091004e0098cbe8f6b22940f68cd08d1f31d445b8c64889b11342298742899f09ac2674477827a1ed43f942db8c1a0b6a0b9c60d0b7205cc03282db8d2216e42bc86030d1e11dc16d47b590321f0a3d1c4c70f45133e26787b487df0ae41f7488d8ac2232a265c4cb11190f7e26383de908b17744224669880a2cb2087c453021d0d4e1a9866882930c340a4430385a60c0a465c06d155523062128270917f06ac3ae48bd8a86219a40cc55b103122ee1598d02917301dc56348b78ada31a2459c48305ea1202457cb930a9d22b60368b2e8e2b166c38a47378cba1cdc62b8ccd05092236133888c8da3070c3d245bf8c2a0b4c65683e70d2206142bc42ff85a616e417f427181621b4413885be915717b410d48a982a601ba2bec5ef025e05e430b43398afa1d2a0d2c5a1034a101a179c2f317260ce2453c5730dd9228e17182da91271acc5f3479195a61e42448ccf11236154a2bcc57b0af201ba12dc02d04b5223e3df855f0ea515f62af876685ab183c16a857c901f1f242ad880e9113156c3b347ff8ffe2002373c5b90dcd05ce21c8172909f15542a7857b187921162ca85fb0a9d20c62a88553099a0dfa40bc8010ab61f123bcc44f0ef115763b8855d0e95116e3b3845b0ed120262268d2890070de41ea47cf8f9e1d823ffc55d0eb50e9e2f685eb07520e9c4a687f98116196a0c3c18719910c762cf831c8fe30194033857e8fcf0fa42b18af88fb318442e841ef83de1e923eac245031d1b1e1e5855286e71b1c25583728fa72cf43ae855f0f8d1bc637887f88f9f157440847b999fe1ffa3dbc5630f491ec61bd8bce89db) (ReplayFast.packedGroup 6 0x12ac3f38b0080ef01dc1d8811080bb286450d8a2100ba03544a98023120e0d440af812302db2bc4511405d94420d3409183d706de2864512805d02d703544a9405d94360c2c0118907081e056c00c8071012a057c511814d02d62b8c652805d09d62f045c58cb10c96194c1308a130d461a640c683290a4210aa0b5c40f00321ab435886a30dae0c942148457071a12520afcd491612351a091ca1b1442008c4838a1f000601dc082810b134603544a9815f05e2288c244812282bf0ebc0388855090e048c51184c9094e32cc24e884b043a00444368d5702821c441508a1682470ebc1c98b7e80bf008c4838a2100e604e4086848b000605943318a190d5e351c02f411d81aa26c208bc3550316286a08ac3d90f4d000e50f8023120e28644b9862f0c9a000c1ad8a2101d2037406589b08007287c50c8023120e00640018a21022a0bdc50d400392e618bc3228077081e2bcc001816e822b0ebc1c5834f02e90446011890700e202540a18621178208743258cb70c52320c4d84109999a364c46140c78046241c379864b0c5205ec641409d872a0274462862f0c5201cc3268109134636cc0634109969207d2063c0c702a612b2065c6f312a5031e011890700e2288c47481390c6e2f0410e8953029e196a050c3c100e20db41fa409f8046241c083809714422bcc50c409d8046241c1c083951906231204dc0710cb60f0401189070cb22b7404d8a15172e08dc14d409b826601c432d809b144e01e402c8165142e08f404e8a21013e286c18983611866131c5f5409f82660ef40e6409d890e0f04245847d1445026e11c8245142a016450b409982b6008c20f80ec80bf36cc50d405980f22e7a01dca190057351c2498af280470bf402c802b013a268c01d8a1b1432008c42a80df1362017c50f836300f6141451386fb051a1b1202fc059002200ec5738a1a8057028404f80110076286c50c80e5144221541a6835b06be00aa02cc03b14360394011805910aa037c4d880270182118420b85970b3e10143bf8db51abe12cc28985dd0c1a0f3c5e98b310cea14d4034815906d21ecc50b8a251736285201dca1901ca28840118059090e0d4401d840b08c2105c05080d312a610a4369864907262d240b68a228077008c01d88c500be026c4a9405f80be008c02c80e5144228641a887a707d2287c1b589a301be027465984b88077017c0728a2114320d4402c803b143e0fa43d3405f80e2008c29188c50076287c1978059090e034c4a9805f11d212944d883a514c220d202fc02301ca288450c835100b2121c5ec86b109fe1b5c5a4842d134611dc04e8ca0807703945108a1906a2008c02c8487075e0d8c03b83db0d8a1abc6a2402b943e28941e184f48047017c02c803b118a026450c8023143e04744d88115134604cc243810500f6059433186670d961abc32f841f06b612cc015849b143500ae01584ab07b60e0c50e402b87660eb4513802b1439026650c8023143e00ec462811d136204544d1813300b2121c082807b02ca199c365865f0702039451084b3113a0d6c1ed83b3144e00ae582854d142e18d450940238076231408a89a302460164038802307860d941fa88550055008e01d88c5022a268c091805910aa286c011802b872a0e7450e847f0882288a011ca1906160394510803b118a04744d88115134604cc091802b020a0164038885500a602641058209189611fc4fb8a131446008c0c68d470d5a0e3c30e4099890e01c442a8a1500f2059433186af1a8e288c10783c507ea0dbc6b7403b943200ec03981b2807700ec02fc0e5144100ee17e8059083e05fc00e810501321ac4318805f0076286c1c083890956287204cc10500b2121c27f8665169218b44d181111361017e1858351003a121c6a28d470666350c50f8a2300ba0ef450e84a5144e26c45f981f112a205ac50a405990aa0c9c1a680991432031c02f810501960e041ca88c5003a0dbc1b280d3144a286c4a9830b00b200ec317862b0d5e19341c98c271692288c51389a3022e326c2fe839080b30c9c04c805f0196031c1ca88c514320d9450d80e51442034c4a9805900e62b8c4d886b1022213fc26c40cb81320d2c063405f80e2017c06f89b1064e02640728a2106de289406383c107ee2b543fd888715fe174c2ca8d21019604243f5815f0e790426292880081971e1c2928784818f034c063409b81362dda063c953143a0c9c1a6809906ca286c6a186b109fe037c6ac89b08133026450c40c38d5619241998003018d02660728a21143e0c9c1a680c31446037c4d882fd027201ec1d884890196268c04c8b4916e6194c08286cb06c60f6a065c10906c60f6c362864d01950426082811502122312061c1b305fa115406183a5982e268a061c3a5143e03945108491106a231403d845506c60c9c061834d051a1b141ed83b3144e2c1414243a5943e11541b1832701ca2884248807b069a0e943334455826a287c0728a21020a274c33186610c9a18a44b988c5022a13621b5cb4109350d8e03883810716148c462432781ca288402f879b0df211ec51185bd1442037c4d88a1909160c9c50d8a1915ca287c05ec35b0f4d017e05e807100bd02f61b180bd06d2286a05eca19069a039451080bd143e102c24d86b10dae10a424881b286c703941b18af50ba6177c69a4363816e))))) (q (q (q (ReplayFast.packedGroup 6 0x197c1928381071223140128bf914b604140f8805915e628540008c4b03b6284a03bca2300e201dc5ee8a2680ef288c0ac807100ee0f1461a8053174a001450e8a13143201c450a809b06de19fc4fb8c290cee19545ce87968137284c1158a21143228941af809b14360d943d3409b913213a42b7407780a6287c03d829f000a28740a48a1880a7288c02980770133000c02e40779446014c03881308007008c483810d0005017e039805d853a2312029c43906da014c1b88a19000a287450f838300f60d3450d8a2500ba268c0a986d90d8a1abc19d8d2709d501760028a1d143e0e0c03d8023120e00841da8107000623146d8805d13ee134c35d405d800a28741c1807105061bec50a8a2704722d9a029c367079e0d0c00680710069001602e88c500a626c40118907021a000c002809d0141017602e8a1b02a2001202ec053136202644d1813300be01dc02e8395143e0e0450c8071013608740378159142e08c4157822881370d3c1d78d2c8133017c02e8399072e001442a8099023217bc2508474813301dc038805f02a601bc659884b0012013c07c82df0909017e02e8395143e28641a783af00a626c403d8381144612341ed805f0d8901de02e8395143e28641a783af00a626c403d83810046241c1e58a2300ee04e4246816507b6041408386c113460e4c666895280bb014c4d8805d143e01ec04d83cb0131026e04d84ab1435026e04d800510aa2fe452d82b9013e128424c8318813f296c0f88bf9020a009402e8a1f075e026c02989b100f6008c48384751346025c099847d02b2285c32b8a130a9a312c5138a150462093204dc0531362017450f807b0133288c09c848d00ee05940828bf880ef001403b8151143501de50c866300bf1abc24d405d81420012029c0e9000900ee1a783af006f321c32986b517b1001650c805d020a00ec18983c9000a268c0298a23027e008c4838097006e23145108af30c8219246a4895306fe0e5450f866d0239017601b88c5004a014c511800513462884011890700e201441ca8a1f14320d6c244840f0852008c48380970daa1b4c321864915e63524083805e807700dc46280251442008c4838071143600ec0288381072a287c03b8a188077014c5118a211436008c48380051346025c082803a80a7014c01b88c514320e5450f83811442008c483805d143601de6c186a10d56351202fc11d12a501760298037118a0174025804d0046241c5108a19081e00841ca8a1f06b635b41cc8381000a268c04b831300be27dc03b8af30e5a191c1b486a9144a134c19640779432288450f835b0702008c48381071362053406a8953027601dc1b48ba90dc228542618a2680ef008c4838107136227dc5108a19081e35b40388a2509ca2fc426983150fb9017e0298037118a01740268023120e28846b68397000a268c0388855041a100402f8107136205342538bf113e9017e01b88c500a601740268023120e026c510405d8046241c5108037118a014c50c840f00420e5450f835b070200144d1809700e20094027810515e6191c354832d09a206dc0118037118a014c6b68a1900e2241c00289a3012e0e041ca8a1f004a013c082805f13620e6442a811f094e20245108af300420d6c20786470d520c94187832d08da0dd44fb84d515c1014e1e58037118a01c402e8cf700a501761e58cf71432008c48380051346025c01b88c5144201c4028810515e6190402f89b10242017202fc023120e288400289a3012e2bcc32281330cda287c03b8157013101762b281050796268c0118071025213240f08a130c6a285c5ee8830800b00dc462807100be288c1e5815300de00140828cb301fe003c00480a700a2013c604839903be0ac45ee823718ce1642002c05d143e288401b88c500be288c1e58a1906b6008c483840f0042054c038806f013e254c04a8af30c82191c33986ab0d52351450d84ab07020c9400280a31096044c4d884910ec9028e10e829903d60774509409f806e231402f8a231a82044c4d881191186028c1e58a1902a601c4037805d143e2884012809f07020e6408481eb0f6a2f742ce410986b6008c483840f00420c24189832514361a94362841a813f00dc462802500be288c46180a302a601c452d84130af22e3a02fc05d143e00dc4628a210912017c04f8113136204e403d81650cce1b2c08b86f6813f017c01b88c51442008c4838bf9013728646b6840f0e75017e01b88c500ba287c0128a2109120ec4011890700e204145fc838114320084207835b00be0f6c36286af0c9a1a946a38d49064a286c4a9830907922fdc17285f70c11017e02e8a1f144200dc462810506ea2fe450c835b0046241c010838116a203bc03d807d142a08045ab8a1313ee06341fd810e80bb21540388037118a017451183950782288401189071a5e12ac1bf81131432286c18489b1081e0d4437a405d872a054c6ab8d2f0022003426681190206014c2b28c0b08fe15e45ae40379442008c4838071006e006402e89b100e6043402f80031446026c4d181530cb62864207809f12a634642438474813f350408488c305662fec359409b80ba26c402f8a230046241c0868003144202640ab80770c8a027a03bc6630135017602e831315ce017450c83c9006e008c4838a1f00060e2c08589a301aa254c58380771446) (ReplayFast.packedGroup 6 0x29c414e8105002e269c092809701d20354549896b15e619043248b48802f04140368035004e2474538863b1412005c14e88dd030629f40c28a8f02f60f0454b8a870712062c3178c83007e006c4e481f1148205dc129418b8d5e19346a38a9301ba35244b5418582de29c20c1c3ab14e223741e483c3150e2a3c3d7830d12e618ac34f837682ff04ec568417d8b6a347a0bdc3c51151008e056802282eb158c1bc83350a9d04360f380ed021905be1a787a682db10ec58e416b89fa170a0b3c4d102c316f400841598aca00420aac06d119d054618a8584829f0b3c2ba414980b6000209fc4f9042504ee5be821a826715443ac8554826328dc52f82e9137d04a62d685c10dfe1c1434186ef09e609ba091c8270bdd04860328b80823f06b445f40d181a21f0a08ec695113d046e148818282332c943b7411789f62f2c2d8411396e2015a088c1cb1401043e38e876e821b130415488db0fe2085a084c2b90bd2046a080c43519b903fe05681ad0a3503e605881ad04ea16a420a868881db104413640d18ab6115c19b40cb89823482061c43d1639016609b8058816b1654061408f8c2a02d2001c08f000503262278be8818f0f7c17940c38b1e1c5205ac0630309029e18f87a68147202446087d680570b6446a40258d9a1b7401240058ae616dc002802a814301b41bf409f870211da04ec8df05b5026e4d382cb139102662af8624810b2cdc5bd8ca8810313ac5a740798ebe213203bc45d04e101c62f385a080bf05841778a2c80570b54015405d862a1702029c3ff0d1d013e2b08534806f0b7413282ac805712fc2b088a7187a138a012c3ff07c1008e23582b9009a02d41ee40118fe61d540088585062a00463b08791036e1d7c39b80110f9e2d7c01184531a2a34ca011c5d903f633cc0cc869d0cfa1a2c0eb82bb0eea2dd40fe827504ca043415382b30e9100463af88110ec21e440d7866f03a9001630782cc800300045108025143e00440028a1d0046241c50c8021061a0d6c1c1840f064a1a9c36b802b06d2289418a842f090e0342015c023120e28640028a1d004a287c1c180011442103c1ad802b11c21e4a015ca19000a28740128a1f000228841ad8023070600446b68b4701a21e52000c00101d226c2012c001136203a400089b102d6288450c801106ca01c431d89f700ba008c4838095000a28741868021000226c4015861d0c960092015c005143a0c341c48023120e103c010802b03520caa015c023120e00044d886a10c9200966a4816c802300044d880d51436001450e8311076a00440128c8d0c9500964a980230192241a008c953000a287450d838114320e244628023120e02540028a1d076a00044d8802517f2020407481051346288409d835115e6030c3204003894a0fca000c00100060262000c0010006287c246807b000a28741db8023120e0d340088a1b14320084186838307b61b141b386a51a762882008c34d1432001450e83110002000c50f848d00f60edc1c183db0d8a1abc152400380560db40158a19000a28740118907000623141c48c83006e18ba001c02b0006000409c8005143a008c48380111436017c01b888c8023014c015807110aa2f1c0068011078601dc61f839b0952178408c810102fa013a03bc39d062e3062029c005143a01dc000405187122f5a01bc64d01ba032a015ca19144200ac3d3835114362b945108a19000a287401180010882268c0158051199a230c3d3835f144a0acc0ad8c9f17f500ae0028a1d143200040118907081e0c341a683650dea286a001c005143a286418680010046241c001834d06ca0db450d898b1441000e001895300a6285410e8a190046241c01580971346053c5d38a1b0f4e0d4404d402b8006254c038802b142608a411580368057000c4a98053142a087450c80010046241c03c8a270462285c0aa8ba714360214015809b81ba2882042c023120e0414086861f118901e60028a1d0002015c0a780778882268a029c0710446089401bca171646289a001c005143a286400080c7118a0a740118907012a001450e83b7069a0d9401b8a1a8003288c0298005143a00041da8a1b075a287c1dc8a2700062884011890706ca28642078bd1178e1b4457e870f144a0c543d040518046056c076400394420d3450c835f00a1000650c8001144e014c5108003069a0d441af8a1b00a31b4451240038002289c03b8a1700a6288c0ad802300e201e4001822900a232c203cca2300a6056c011807b00f2287c50a805700a3055c07640039446000451383d300ee285c09b80531442008c48380710c7218dc35b86a50c52197c00188c5004a0214082810700a2268c1c0815300de08e450a82e902ce121c2488a1f15ca286c6c18a18810b04dc31b86290d6e197c00188c50c721a9402c89d3142a287c64f8a2501362862001c1370046241c0868003174201640b181f1142a0b9c4a840019432001450e8077142e04dc1188023120e000404288c500e60e246c38636810b0d3414e400180a6288403b8a170046241c2078a23000201ec0398079143e231450a8025193e082c512809b0d421aac44c8a1b06ca2f0c04289f709ca10743ce409b800a28741868023120e103c0108329064a134c1c0825b13ed00060028a1d026e08c41868023120e103c01086390c6e26a432286a516aa)) (q (ReplayFast.packedGroup 6 0xa2c069800881e70a4405440ef9072211c43c885710d621d4415807b045a0ebc66140d78b46169c4fa40c990d609e443140a98f66163c2f189ee8147028c5b78237046a16342c980d681470be4030809f86e2037c004409d8b4a168c2d381ad012f1c5c3fa40798a32204a030c58f0bc627bc3d980790bc616942c685a300e6204c28485e70bb60a440308251049e053c0b8830080f30c54039c29110cd01c62d1874880c316942d181b700f1017e07280e9053a23d2023c46100e50106158810c804b010402388d504ca0b6460a8ab701ee049a00dc01b0049017605187408037006c02186ff0d0613042d285b9027a069c38e827504de09742d089af082204b2028c561098216f401bc54109bd009602186ff0d0600dc00d857102a21d542088023835a31844d7851a803b09ac0f9401b800a16f400d8411002222ec0f58411056634142dc85a5098205ec0d0401b80a2006c0468023000a13042b1803700861c2434e87070dd21c1433886ff0dba1a0c18a8105101217c427181a7109e043c38e826f06ea108c3b1874b0b16098c02f80c9088e11cc23780f30c9e092c3cf82eb003a06fc030402380861bfc34187530dbe1da200dc051000a006c3be802300861c2434e86ff0d061da438e84d71649008e3a981510fb5006e028856300861bfc3468683006e202400d81a700ba00943ff876f00460462012c0371012014402186ff08460094038401b80861bfc3418315021e0a4c02186ff0d061c7418a855d04de0ae4026801a80a3010c37f8683013e025c01b813d013a01442ad87f2813b027409e80430dfe1a0c38e81ad0f8d027609e876f0ece0c5410f8770812f00dc3eb80430dfe1a0c3b4871d034e04f43df86510fb501de212809680a3010c37f88090dd500de01b807708221a4402882da80ef00dc30680430dfe1b7403b8ce50566341423680ef013a11141ff87d0813b00dc03b82b3062a183422880fd0256161422787da80ef001403b809d070203f4021844f01521df207ec44f0ea50276228807780e201dc047c0430dfe1a0c18a813d034e047203bc0710ace027401b4071800a058201bc7d10e7e00dc18a846300ee05cc669403788ee023c30685b902361a4416e8605021609942dc863f037200dc07e84090a9601c4682410b811e11dc2dc811b04ca1694260810a82371b9408d411d83060a4a08dc08f02361bfc021411b88ee069c34181830dd5023e02186ff0822023c23b81a7023503160758002811f159416d83ed11c9005e4588017018a2322002c08f0b7e0012047c005011e35e4260813d0ad2183c26e81a700861bfc341815f11ad00160478005008632b437f857b027a1a0c0d38b391a220c0a047c1810316023c39482d311ae0a440ec811c811f010c656857b0dfe0f9c1638477031a023c0db418d88ee069c3418459031a1bac38e8888831b11dc0d386830e3a1dc20afcd1102bd062e6b183150522000a047c2d30d22023c0374185849e094423c82d683071c7419c416381d60bfa0afc5b905c62e1c303413785661ed202cc137044601643328060821704b42d0404f8216169425f85bb04ca16840af804f02c6101a027c04f0b76042c25f815f027a169413285a1080a15840ff8132809f013c0af8467027a159c466415f82be16ec08585a5097e09942d0817b825a04f20b1c1b103c5057e2dd84bf021609942d28ab704b203b418d414d8086052e37f811b8d061c74270410b827a03c602186ff01a31a0c04fc1a71a7901765b1804380ba0c542e2809f01a216b402187f70fe61fb402784270f4d034604f83150b8a107c02e85ad0b7a010c3fb89f50fda05442b987550e1617e4068409f862a1c0c3fe409b81321f2a04bc4270fad00260048862810f052c3b74073880e105a032c53b018614f2031c37b07410146032806701e100fe1f386850522046c15a825708f900760e9871d032208b416283050381006e2c58712802f22c412381f713f50026003882680070a7446e800300c6022c0448087151e2904018801701ca034c00489c912d62a4c24888dd0036041434b809a803704d45f9801d14e1005e00180310036021c4e4808901160a7446e891d002e00fc602896a807f2a3c06e8a9309222c1c538835b0f45006e53e80030116006a01cc3550f4d005e52088dd001307c40fc8a2f16f62822001c29d11ba00d431d8027141229c448e8003152e002453e83bb031618bc331801715260374074896b126e272413d809500e600e45d081630c4229040f882e7043a094a00bc30b081e0d440af86f512d603544e4400980062a5c01a802700120a7401f801714e22474549840f11ba014406a896b1a92192c3218c7d0a4e269a028ca71123a2a4c46e89c90272122c5eb8051070212ac543403f806a009c48e800d053a03a413d81830685005e01a800d002e0d0a001c035001a000c5e58a7c80070a7401a8009004e00fc0018a7110ce061454783e3152603a469b81bd024a18040a98102807f247446e810504f6042c0a680fd134d000e01a800d007e000c1a18a7c800700d400480031966269a001c29d11ba00d40058a71004e24740c28a8f0006272401f863b012e027c54980dd1a6e25ac1c0870c813f107c20783510baa2f3404f872e800703a40018a930bf235aa01fc3cf078a29f400dc185151d005e01a8027123a) (q (ReplayFast.packedGroup 6 0x107c2ed80e3000e12ec06b8008800f007c00480330bca16942f385db0b46178c1b7836519da204c003403b803e00cc2d285a300760dbc1b28ced00a900ee2ed85e3003e002420f85e50b4a179c2d185a701fa21740308179013e037c43381231972103c399401f8b4a168c059820300e201ca003c007028d00262d285a30012150c004801f06e2036c4314009803e002406e885b1102024400f80dd110200cc2d2858f0b1a168c02d883c803f16942d1801f00760164101888080b302cc01dc34d0066007c441800910b6089441c85a50b1e16342d1803b06d20dbc43a886f10f201f429d84e70a3a24440a080c88077007c2d188810b4a204c019800910b622042c7858d0a2a016c048401f8076007c0198ced0b4a168c07580559026219a01ec08b093e085201dc3710165007e00f858d0b260d9c5e880eb01ca00ec2cc828a8077007c019858d0a2e016c14e803c803f007c019800901d6039c02e888310b620e443f8847012a08941df8c8a803f00cc00f803b0b4a168c02a836d06ca01dc440405580ca007e01d808b06de19fc00485e50b4a179c2f1829d006a086c013803d01d6039c02e8851103a007c423403d8bc600242f3821b0bca16942ed8863109a048c40d80e9107e007e097801e807716942d18055007600f402c80330b4a168c1b3887700ef33b4409405580660cbc02a8ced00ee220c44084e90fed01de02a80eb00660024434883310ca2184433885d10b208940a1807d06a501662f285db0b46169c21f80e9096d01562d285a3007600f61b885428077176c2f284b110f21fb442480e710c500ce03c805501b603ac071803d00b20dbc1b488290066017441c887910de21fc04a803a806701e4075803d00aa01641b780e70bb6179425a80330b4621ec3f7405980b201e4038c5e30bce038c07585e50bb6042c0a340598a3e01e402c85a5036e038c00480e700b600cc2d185a70fc6025c03b8b1900e202c441181cf104900f603c85e30bce01642d281b700523004004813b01b601fc02d858d0b2600f204bc059005230040ca85e3015101de03c80590b4a0154075801306e5016603c80eb00b2001c03b803300b202b402a8079001216942f385a30bc62144440836f06d221e443a886f0ebe086c109807f01ce036c11f8847107204d404a803b10fe2f7407784fd0c4d01de004807710b602460e8885080ef001c02cc07900b20176075805c80b3015403c805906de039c0718061013a208202cc079001217942f385db0bc6038c410882503a2051a02ac0090bce178c40f8587053a01e407180eb0066016402a8077000e214203bc0330b4a168c3af40558012208441281f900a901662d18756806701e4073805900ee02b40488079052200cc06d80eb0ada11b418a872107a6169c00d858d0b262f74147824300de054c6b9872b000e0024435885b05d2211a048c7a70a6201dc0038079001216942d180eb10b6220429f881f09fa21440e5885680ef01e42f285a50bce176c2d185e300ee1e9c07580e3105610940488543028d02462d285a70a561f6a03bc31500ee01e4071882b00b211b42d3801b0ada17942f385db0bc6051c390836f09761c6a03bc0eb00f1016603c809100b203ac051405d81c620aa02cc0590bca179c056812f053a01e4075834d00b2041404885a7003615b400485a500ba01dc066885b108e21fc43c807d02720ec442487d702ca197c33386cb07b60c8c40284690b5501761b7810c80b3024403c805d01c601641b7836d012e043618a810b800e220204bc5e50b4a179c2ed85a30b4e178c41581470a5a025a02cc07901d601e404885a7003615b400480770146033442d884710fe21e403e83b110921f5c058874500b216aa066c5a7081e21ec3eb40a381c6169c00d85a50b4620ac04b882f0e3501de437887b0fd9017604885a700f21e9c03b80f301d621bc2d380770b4a21e4424835d0fae0c8402e409180f217942ed80eb096901e603c80a3019a03f41b38867001221642d2858f0b1a168c40980910a3103f6066886700122164431809d039e052442640cd90ba0dc4431836910be0dbc430800910b217942f385db0b4e178c04f883f019a12443eb840f0246034c41985ff04921e0a051c0790146219c07980fd0da2217a07ec8610f4e0d3c42e40f381162212051c0790b461e9c2d3885d06be10fc431407980f2218405187a701e60d7442e40f3814616942d188bc814701e42f285db0146219c1b8809f0975028e00488590b4a168c42e81cf0002016c42684d3062a204203cc5a50b1e16342d1807306de0d94433807900e60dbc433800910b2024602d81d1109901ce2d285a30cb901962d185a504ed01862f285db1755015e207840d04bd00f65ee828e8013019400485a50b46150c004803d00ae143c43b80730226018202bc0090b1e163402b80a31a1a00345764057807a00242d2858d0b46310c29f887700c2015c1e3809116e21a540c284ae807b00243d385a50b4600f429f819d011200d4438800d068e21dc1a8888101d6219a01ec0a30012163c2c6851519da022401a800d007902a62c78554814700240594065801216942d1820280c31e9c43e834f10e1002605180a9052220fc00485e70bb60c041408833026a01841a685a500ca139c27e850310d22de442f400980c216342c980f306e2) (ReplayFast.packedGroup 6 0x12603486da808f16440c98738808b01ac0338730808718643154041906e081a01fc34d066500de19887a680670d643d3402f8a5e1e9a016c35f0f4d009629b81168047158c0aa401f86de03ca00ec2690121006e2cd88ae800b00143fd40118546336a006c05b02c500261328044800b008c0088009027a06c40d38565003a006c00280b90579001600880090036008c09e81b10e4600140258773003e0404008856500122fb400685bd0046185c046804b000a0fc42a0808705222a3a00fc011004604f40d880328037007418a801b000a008c09e81a7057a1da200ec023027a069c00680050eee1c7434587090036008c0088009027a06c42b2800d009633ec29480b90fc1006e02186ff0d06008c0048011027a069c15c8565001a16f400d8465080609cc102801f04e9006e01180430dfe1a0c002813d034e003438e877700861bfc00880230d06001409e81a7021e13042b2805280230074025813d101a0034002801b0012069c26085610022010c38386e90dfe1a0c2de80250016137c017802d0f5207bc2a083d700d20fa4081810f101204940ad849715f61c6a012c005009604f4006801b0f9a0de40d384c100861bf456c86ff0d0600242de8b7b0dda1edc2b68069090a00940878c750ff9009669c80368037001409e81a700220c54047800d000a116c15e87c0802300740068005009616f4260813d009a2cdc02a400d801a00240a2801a801b003402585bd0a820c54062400d803634540044005800a00240068d15003500160068005009616f42088051002100360048025027a00fc615800d098215840ba88df008d00fe01f80250b7a00242608561008201dc0318175114a185c1648049026d0106012813d001230ac006c1ff0019009600482b300960b1c1328059004a010202cc5bd058e0562012c1e7004a305467a850d01ee026201fc0090566012c01f82c7010a15940f38059004a33d4655850d01331e9466b88ed17ce049c45b8830810b00fc020c2c702c100fe0258050806f158426080368013012c0048023007e1044020403f807e03c423b403f8046021409e8009007e006c26080ed1a42147c0d3804b0131021602585bd0a82021204cc14b19f502160658022809f0a745e1817e8083159402040098012007602186ff0d0600742de80110eba0b1c36f87708013012c2de84c10eaa06ac004804f009a010c37f86830e3a1d9c392845f011d013e004875503560532004c7550356010c37f868304ea02b43828671062a0b1c260804b0b7a013c042804d0ef20024393824b03a900260d586ff0d0609bc13082630b1609d4384869d0dba012c05880af0fbe1df43f282eb16ea002415f82c102ba111c224883b025102163aa81ab00861bfc3418275015a013c3808315010a1b9404d8cb50132223c0588734810b012c3aa81ab00861bfc3418275015a013c137858b00a21c0426085610862116404d80990d1e1f12027c5610982012c09e84dd04ca006c2dc82dd051e33340288d050bda344a026c03f0a823482025c04f00471fcc00ec819003a1f0a00fc0ad0109007602186ff09a200740d3851b015a32ac00f80a1056209940f38cf519c20fbc477401f80861bfc068801d8142007400f80430dfe1a0c630876c803b00742de84d10a860c5414881ad141100760d680a10046012c026856b09a2028c15881e7058e00740dd809e8147010c37f851b0d061c74026803f135d008e050804d09a2008c158826503ce18f46708cf8804700fc02680430dfe1a0c011404d807e006c05085bd01462c640bb846b057201342b580848147010c07f86fe814305440b380430dfe1a0c0d682c70e3a1d2a032c0650375027e1588cf50831027627b85010089025e2f488aa800f001c09f4091800e0292042c0070af901fe003816880f3001c0d04077800e1802039c0071a1101c600386be80df001c5954065800e065a022c0070b4100fe0038467086a345458a80b7082e02fc2cb859f0ac602ec01f8d55008a07945a840458ac600fc6aa8d1516a2001c2b18b15016e02fc233803f073e0de46aa8435082e166c2cb859f017619a4155804500ca038c0698289112e228c1a24065800e01142cd85630b3e165c06389050a22132c0e282d1019e083444b828f052a038452a84b90c2d00fe0038b15016e119c21a84170b3602fc2cb859f0176158c68a83eb007e34041ca8420807f001c1f483e507d62c5405b8467086a105c05f85970b3e02ec2b183fd015a34542768375007e069c0ca81930b3a01bc0678065112e031c14a844d04ea1a043458b170e12110c02187b880df001c58a80b7007e10d423384170ac602fc2cb859f017606542ce819309da0fac32d824505c1019603480cf0afe228c147403f800e13b41f58b15016e119c21a84170b3602fc2cb859f0176158c610803f03d207940cd8adb04ae033c0088295112d00fe00380bb0b3a069426583450386141c01f8be70dce084414a80108057159446a81e700562f74363406182722cfa02ec5b50b9d0166012863c80ab13042b08133187a02843e6400d898215845e7813306fa0034042813c808f0acc13282d9054e32040f580f500dd00ee19087a6806710cc023401f97920ac40f3863d19ea2eea00ec00f03da09ac66f801c80131bfc38486830d3a09d40838b74800f00ec07385e50012)))) (q (q (ReplayFast.packedGroup 6 0x225c038800911d6009c59487f6804f0da404c84890fae1dbc03d840f00ae029c40b8027112a030203dca67017229ca030c02d015a02441b4805d011e177c023800101e6013c06a80d3083a020c3eb80a7081e02c45338a73137a29bc1dd822f00f60182053c91f0172245a044c0f3008e035c4594007815a0244016809900ba023c2f085dd008e035c5a587bd0b96001a016c0ad011e03cc044802c8107124424489c680b315ac1d4404780b2011c07e80ff1729011e02c8083015a023c2f085dd012203cc06c8046810702b404880f318ae020c04f802c80b302b4079808f012217742f0805918ae027c070802c80b3016c10c404b822a0164053804b049628d2059c0b30059036604c802c814b0dbc05240bd87e201740768033017313c43fb40518ada0dd4016805d147e02e40288000817315b40e78a9706d22ca453783830f91014662b81168073035c05c803918a21acc35e87f9150900e606b804f005a017401980b9017a006401c80d90002088407780f70c46043c54480510796041c24185ff02ae25b207bca99150a15142a4854d031d03be06b804f005a017405e80d900922a6454285450a9a0bec0568287011e024413385e10132164408540d981ae036402482431531036602e8c570392002c00780ad011e02442ee81230b3900e600c80d7009e00b402e8033017202f407b80d901de000408c803902150466024824114c503be27888070142123c17680ef101d036606b80d8820b2a5c04c81b7020a06b450340d9857615b4085855901b1041e06b89c7138201241e580af85ea02bc24140f7809e12443f640bd947228fc1e5862318a2014408782f5090600644d98a431466055c11885ff12a902e602780651472025c00c83c10f0226cc24587ec80cb00b402e804f0fee042c0328019012f12243f6406580ba035c359857f00720dbc040403998ae2ce40568739011d00ce016803300321acc35e80390ff229d201cc03900bb027c061403986ea1acc06b857f06de02e404885dd0b2a153a019c04f01ae1fb4244847b14f500b6027802d07e2006401c80bd053a299c58383870f8500b614e804f00ba00cc016405d960e232a019c29d00720f8c019801914e228d4045867f07f2042c1e0809717e900b60278a67017a00b400c800315ee002c2fc805d0fa1013e03281070152023c2f085dd0186027c07b8a3d053a013c502821b035a0412083c0650186027c054808f011303fc0448bc3053a041a08bc5530aae17742ca808e80cb035c032847b152102be0ab80aa80cb035c37881171526046406b80df147a049408d80af01ae048c3f880df15d618ec01480ef0b0206ec03281b7024e07943ea85ca824b1594085412381ae315c0b58243015a067c0c785dd011d046623680d702320b0c08e87ad0f76067c056808f0bba0d1208ec0d70ff9046e056808e8233045c5498cf1015a023c2ee85df023229b454183c300320e7c1c187c282330da41a441178a3e0292089ca5d146a0ba44de410f80923072053c0a7022a1f5a086c743022a1cd2052c0ad0121028e052803b014e028a02ecd250fd9001602e800480c7018c456410b80c609fa008c063002104260318186820f018c429410580c61e32080c063100103fe03188ec81fb018c5b840f78be6001207ac8e3000903ce3ec800481e314cc00240ab81560012077cacd000903b6031889281d71e6400240e780c61eca071c843000903860318b6a81bf018c66b40db9aee001206cc0631979035e37c800481a3018c34340cf8b620012066cce90009032e58880048193018c58f40c795be0012061cafd000902fe21e8004817710ec00240b995ea001205bc60b000902ce3088004815f171c00240ad8b6a0012054c5b300090296031877c8147018c3bd40a180c61e3a04fc5370009026e0318254813314e400240918ba60012047c5d100090236031874e810f018c3a6404b80c61e2a021c295000900de45080048043018c3c44019800a006466a80050746012c00283a308e100660478091010e02640108055069229dc00080dd01ca0a74074808d12ce246446c89c31476025400c81350442010c5c580371915010e04380dd12ce03a44e180e512320a7446c808f005206240da4021811e021c00981b714d60d0c0f88a7706160374072829d01d200a44b3891911b2270c0dd809500422e840c480428133016c047408d80c6023412a408f827a280c08f808d811a0a7446c408d83e2021c06e80e501d2259c48c8c051385021e0028063010e16cc2f985d10bba178414e804f0466018c12a827f1475013e02781b6810f021c0478001013202345014099810e0d24048c0670c75023e002859902f902360468089039628ea046c0870f5600d2043ca7715160f8c5354025800a182c2d986d1004a180c30283410e3101a621b8004809b01343644063800a0a5c002806900c605b44048b1d083e021c34486cf18b21f42043c00500d20364592876c810b05bc48b406980d2018c39f80b10fa101de2d787f680d305dc0028069056e184c1838bc3000a0adc309830700ee09440348301163a039414e803500d604bc2c182a3021101de0028613056e0c041838237166501ae14e85cc80d3030c002406391a2001202cc1150eb501560028c7b0a65014e1d1800480a30124264404d886a1722025c47b1519) (q (ReplayFast.packedGroup 5 0x3240688cc70c760442014c003000e01a43e880e901ca015447b81010076245200bc00300aa001c06e800d002e004e07080e7046e038a006c0ad000e004c0064017853a01d40018019000e03a407280dd00d200d40148033023e17ac2f6821100b2043400b8bff0ed6017a01ac9fb121226cc464895503563012019c29d000e03a407280dd0052024c08f40299206253c50589ab012a04d41d982250c41005e019810d0fa223d405880111225002e4b1891511a630144de4009916a0432001c00700d202b406e80b500060994066828b051234743dd4003800e037405a80bf053a03a400480ad0006038c1448c2518ae099c1a480ab0b86325457480170242006401c8c31011a045404340038012001c05f80d100c6000c1fc8007017e0a7409e861b0a7a0012001c00700d2002405f80d1006a002c09e87bb0002018c1a482bb101214f45a580030102073c050880f0d35002600380bf015a00a406e803500b602d401e82850012034201eca291672225a01cc13102de044a00fc03d003e033a019c80b07e2112c00c402d82420fc4074829d01ca0e9c649402b87e2006402580170ea1009e29e80ca804702fc00340218176001e01680a5000e008405480c3013e023c04d80b2804300b4056809106d2001c05680910132147c079809b003200840118027020a28fa013c0f301ae01240574023800e06dc027809b091212f408589fa8043001c0568091013206dc04785df0bba03cc04d811d00ee00841328023004e15b40918287099e0aec0268809073e1f4c59a402781e6035c23d83d4804703cc02b402180da02b404785dd01e6001c04d80210346008c1ba80388043035c03180ad011e1774048800702460f342e5822700fd001e08e8047015a03cc0008091009e147c016805d013201dc00383ab01fe009c2b683c707a20f4c00c802b007200cc04b85f5147e1c7c33d807d04420c4403b80210fee00fc27786ad0d5e1ae431c888b06ee072c16084db070a0cfc3f4402b815a023c0138007079a0f1c0284027800e00b4015846d008a0f940134045805611b400380ff01e6011c0008045007201941ba8a43017a0f52022c007005a0cf402e80ad011e177402380d7112201140f38063044d00ae056802d01220da407980d7005611ec54c40518bbe226a015c02d00c2035c003806300ce01441f2802b1005014600380ff01e6011c00080d7017a00e400c847b00a10186056808f000e03fc2ee80f3008e089c2a7805786ea0de401c4007800e022401680ad01220dbc013c0270031001e016805d01ae037c0034027805a02b4048836900ba023c2ef80f3009e011c0008061016a) (ReplayFast.packedGroup 3 0x2e0038001015a002c06e80e306ae01bc07a400b800215cc0634005810a2452000c0210001000e00780ad00e21eec00e4001800602b400380010046015403480dd01ca03a4016829d002601ac00c80fb037a0014006801709ee140c0e38029002200e41ab80a300f207c40054029842200aa00bc0030002008c00380dd01ca03a414e80ad0b02038c67588148003001c05f80010006022c084800701ca01543f9806901ba1f4414e863b0076002c0d58a008003000c02a800700d21f44014800101621d1a000c00700d21f4440480170076000401780f90e85000600380e901ba000c009802f018a13f400080e319d6))) (q (ReplayFast.packedGroup 2 0x81c06d857304fa006c04e400580820002001c0070002002c17180cb00a6009c00180cf027a2c2c28540038002001c06e80b50006004c14e802700a6032c00f801901ca0014074800b05ba0b8c056800f112e0a2c13380110062005409e831d00e60dec2a68d710206252c00440118c7604f2007c0370279) (q (ReplayFast.packedGroup 1 0x14c01240038002002c16e80070196014c05b801f01ba0a74009800301e200340028009161a081c1ef809304750026000800700d2032c02980290a8e) (ReplayFast.packedGroup 0 0x218007017e000400180eb0196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20420 : (runProg 6 (evenMask 217) (s20420,get4 s20420 0) p20420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h68 h76 h84 h90 h91 h98 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5793 u43 43) u56 56) u107 107) u109 109) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20420 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5840 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R Z7523 u28 28) u98 98),Z1105,Z1105⟩,(R u57 (R u45 Z2100 45) 57),Z3257⟩,⟨⟨(R u71 Z362 71),Z6694,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1384 91),(R Z7754 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2451 u109 109),Z3563⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z7081,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1655,Z2648,Z3860⟩,⟨⟨(R u76 Z802 76),(R Z7271 u98 98),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1924,(R u57 Z2939 57),Z5616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z7593 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2253,Z3324⟩,⟨⟨(R u65 Z422 65),Z6898,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1476,Z7787,Z1476,Z1476⟩,Z2486,Z3632⟩,⟨⟨Z693,(R Z7145 u98 98),Z693,Z693⟩,Z1726,Z2668,Z3883⟩,⟨⟨(R u65 Z854 65),Z7302,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1972 u98 98),(R (R u121 Z2964 121) u125 125),Z5670⟩⟩,⟨⟨⟨Z287,(R Z6318 u98 98),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z7695 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u45 Z2310 45),Z3412⟩,⟨⟨(R Z491 u90 90),(R Z6949 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,Z7829,Z1563,Z1563⟩,(R u121 (R u117 Z2538 117) 121),Z3689⟩,⟨⟨(R u7 Z722 7),Z7191,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1803,(R (R Z2717 u84 84) u120 120),Z5036⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7447 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u71 Z2007 71),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5716⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6550 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7737 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R u126 Z2386 126),Z3470⟩,⟨⟨(R u76 Z584 76),(R Z7012 u98 98),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u91 Z1597 91),(R Z2610 u98 98),Z3739⟩,⟨⟨Z778,Z7247,Z778,Z778⟩,Z1849,(R u126 (R u117 Z2803 117) 126),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u117 Z1053 117),Z7470,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2055 u56 56),(R u126 Z3203 126),Z5782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5850 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z7529 u28 28),Z1114,Z1114⟩,(R (R Z2131 u107 107) u109 109),(R Z3263 u125 125)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z6886,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u91 Z1390 91),(R Z7758 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2459,Z3569⟩,⟨⟨Z654,(R Z7118 u28 28),Z654,Z654⟩,Z1659,Z2655,Z3864⟩,⟨⟨Z811,Z7278,Z811,Z811⟩,Z1931,(R u57 Z2946 57),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6142,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1143 7),(R Z7633 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2264 u12 12) u43 43),Z3341⟩,⟨⟨(R u65 Z431 65),Z6906,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u125 125),Z7793,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2491,Z3641⟩,⟨⟨Z701,Z7154,Z701,Z701⟩,Z1736,(R u20 Z2675 20),Z4989⟩,⟨⟨(R u26 Z873 26),Z7367,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1976 u98 98),Z3018,(R (R Z5678 u43 43) u107 107)⟩⟩,⟨⟨⟨Z291,Z6338,Z291,Z291⟩,⟨(R u20 Z1187 20),Z7701,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R (R u45 Z2321 45) u61 61),Z3422⟩,⟨⟨(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),(R Z6982 u28 28),(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43)⟩,⟨Z1581,Z7844,Z1581,Z1581⟩,(R u121 Z2547 121),Z3694⟩,⟨⟨(R u71 Z736 71),Z7198,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1816 u67 67) u107 107),(R u117 Z2757 117),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7451 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2016 71),Z3114,(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6566 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7742 u28 28) u98 98),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u126 Z2393 126),Z3501⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z7021,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,Z1614,Z2619,Z3762⟩,⟨⟨(R Z784 u12 12),(R Z7253 u28 28),(R Z784 u12 12),(R Z784 u12 12)⟩,(R u68 Z1854 68),(R u126 Z2816 126),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u117 Z1062 117),Z7480,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2067,(R u126 Z3207 126),(R (R Z5796 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5860 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z7559,Z1123,Z1123⟩,(R Z2157 u58 58),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z370 71),Z6890,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z7763 u28 28),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,Z2472,Z3596⟩,⟨⟨Z679,Z7124,Z679,Z679⟩,(R u1 Z1672 1),Z2659,Z3874⟩,⟨⟨(R u1 Z825 1),Z7284,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1952,(R u121 Z2952 121),(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z6178,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u7 Z1149 7),Z7672,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2279,Z3376⟩,⟨⟨(R u26 Z459 26),Z6912,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1535 126),(R Z7811 u98 98),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2501,Z3647⟩,⟨⟨Z705,Z7166,Z705,Z705⟩,Z1766,(R u20 Z2686 20),Z5002⟩,⟨⟨Z897,(R Z7413 u28 28),Z897,Z897⟩,(R u7 Z1986 7),(R u121 Z3045 121),(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6386,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1222,Z7714,Z1222,Z1222⟩,(R u62 (R u45 Z2356 45) 62),Z3428⟩,⟨⟨(R u76 Z573 76),Z6988,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1585 91),Z7849,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2560,Z3715⟩,⟨⟨(R u71 Z745 71),Z7213,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1820,(R (R u117 Z2767 117) u125 125),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),Z7457,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u71 Z2022 71),Z3120,(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z334,(R Z6622 u98 98),Z334,Z334⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z7746 u28 28) u98 98),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u45 Z2404 45),Z3512⟩,⟨⟨(R u45 Z609 45),Z7034,(R u45 Z609 45),(R u45 Z609 45)⟩,Z1637,Z2632,Z3782⟩,⟨⟨(R u76 Z790 76),Z7261,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u68 Z1864 68),(R Z2850 u56 56),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨Z1076,Z7484,Z1076,Z1076⟩,(R Z2077 u120 120),Z3211,(R (R Z5801 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6046,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R (R Z7589 u28 28) u98 98),Z1127,Z1127⟩,(R Z2186 u98 98),Z3317⟩,⟨⟨(R u1 Z398 1),Z6894,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z7767 u28 28),Z1447,Z1447⟩,Z2481,Z3613⟩,⟨⟨Z686,(R Z7132 u28 28),Z686,Z686⟩,(R u65 Z1703 65),Z2663,Z3879⟩,⟨⟨(R u65 Z847 65),Z7290,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1960,(R u121 Z2957 121),(R (R Z5660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6218,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1165 71),(R Z7691 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u76 Z2286 76),Z3385⟩,⟨⟨Z473,(R Z6936 u28 28),Z473,Z473⟩,⟨(R u126 Z1546 126),Z7818,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2505,Z3663⟩,⟨⟨(R u7 Z714 7),Z7179,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1790 u3 3) u43 43),Z2706,Z5015⟩,⟨⟨(R Z913 u84 84),Z7437,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1993 7),(R u121 (R u91 Z3057 91) 121),(R (R Z5706 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6494 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7729,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u62 Z2364 62),Z3445⟩,⟨⟨(R u76 Z579 76),(R Z6996 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u91 Z1590 91),(R Z2582 u58 58),Z3732⟩,⟨⟨(R u71 Z751 71),(R Z7240 u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1826,Z2772,Z5292⟩,⟨⟨(R Z1044 u5 5),(R Z7464 u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2041,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5773⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6674,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1372 91),(R Z7750 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2437,Z3528⟩,⟨⟨Z637,(R Z7074 u98 98),Z637,Z637⟩,Z1649,Z2644,Z3830⟩,⟨⟨(R u76 Z797 76),(R Z7266 u98 98),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u117 Z1900 117),(R u117 Z2865 117),(R (R Z5595 u56 56) u120 120)⟩,⟨⟨Z1088,(R Z7502 u28 28),Z1088,Z1088⟩,(R Z2081 u120 120),(R (R Z3234 u61 61) u64 64),(R (R Z5810 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,(R Z7526 u28 28),Z1106,Z1106⟩,(R u57 (R u45 Z2102 45) 57),(R Z3258 u125 125)⟩,⟨⟨(R u71 Z363 71),Z6698,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1386 91),(R Z7755 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R Z2452 u107 107),Z3564⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7085 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1656,Z2649,Z3861⟩,⟨⟨(R u76 Z803 76),Z7273,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1925,(R u57 Z2940 57),(R (R Z5618 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z7594 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2254,Z3326⟩,⟨⟨(R u65 Z424 65),Z6899,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z7788,Z1487,Z1487⟩,Z2488,Z3633⟩,⟨⟨Z695,(R Z7148 u98 98),Z695,Z695⟩,Z1729,Z2669,Z4931⟩,⟨⟨(R u65 Z856 65),(R Z7322 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1973 u98 98),(R u126 (R u121 Z2992 121) 126),Z5671⟩⟩,⟨⟨⟨Z288,Z6322,Z288,Z288⟩,⟨(R u71 Z1174 71),(R Z7696 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u45 Z2316 45) u61 61),Z3413⟩,⟨⟨Z493,Z6957,Z493,Z493⟩,⟨(R Z1574 u27 27),Z7831,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2541 121),Z3690⟩,⟨⟨(R u7 Z723 7),(R Z7194 u98 98),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1813 u67 67) u107 107),(R (R Z2718 u84 84) u120 120),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u91 Z954 91),(R Z7448 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u71 Z2010 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6554 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7738 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u126 Z2388 126),Z3471⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z7015 u98 98),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,(R u91 Z1598 91),(R Z2611 u98 98),Z3754⟩,⟨⟨(R Z779 u12 12),(R (R Z7249 u28 28) u98 98),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1850,(R u126 (R u117 Z2806 117) 126),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨Z1054,Z7471,Z1054,Z1054⟩,(R Z2056 u56 56),(R u126 Z3204 126),(R (R Z5786 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5851 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R Z7530 u28 28),Z1118,Z1118⟩,Z2136,(R u126 Z3291 126)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z6887,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u91 Z1391 91),(R Z7759 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2461,Z3570⟩,⟨⟨Z657,Z7119,Z657,Z657⟩,(R u1 Z1663 1),Z2656,Z3866⟩,⟨⟨(R u1 Z814 1),Z7281,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1937,(R u57 Z2947 57),(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6154,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z7636,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2266 u12 12) u43 43),Z3372⟩,⟨⟨Z436,(R Z6909 u98 98),Z436,Z436⟩,⟨(R Z1498 u125 125),Z7794,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2495,Z3642⟩,⟨⟨Z702,Z7157,Z702,Z702⟩,Z1737,Z2680,Z4990⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7401 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1977,(R u57 Z3019 57),(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,Z6342,Z292,Z292⟩,⟨(R u20 Z1193 20),(R Z7705 u98 98),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2348,Z3424⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),Z6983,(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43)⟩,⟨Z1582,Z7845,Z1582,Z1582⟩,(R u121 Z2548 121),Z3696⟩,⟨⟨(R u71 Z739 71),Z7199,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1817 u67 67) u107 107),(R u117 Z2758 117),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7453 u98 98),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2018 71),Z3115,(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6586,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R (R Z7743 u28 28) u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2394 126),Z3503⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z7027,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2620,Z3763⟩,⟨⟨(R u76 Z785 76),(R Z7255 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1861,(R u126 Z2818 126),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R u117 Z1064 117),Z7481,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2069,(R u126 Z3208 126),(R (R Z5797 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5866 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z7568 u28 28),Z1124,Z1124⟩,(R Z2159 u58 58),(R u126 Z3303 126)⟩,⟨⟨Z387,(R Z6891 u28 28),Z387,Z387⟩,⟨(R u91 Z1427 91),(R Z7764 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2475 u64 64),Z3609⟩,⟨⟨Z680,(R Z7128 u28 28),Z680,Z680⟩,(R u65 Z1698 65),Z2660,Z3875⟩,⟨⟨(R u65 Z840 65),Z7286,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1953,(R u121 Z2953 121),Z5653⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z6194 u28 28),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u71 Z1158 71),(R Z7688 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u76 Z2281 76),Z3380⟩,⟨⟨(R Z462 u12 12),Z6916,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),(R Z7812 u98 98),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2502,Z3649⟩,⟨⟨(R u7 Z707 7),Z7167,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1787 u3 3) u43 43),Z2694,Z5005⟩,⟨⟨Z909,(R Z7434 u28 28),Z909,Z909⟩,(R u7 Z1987 7),(R u121 Z3046 121),Z5696⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6394,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1229 u84 84),Z7717,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 (R u45 Z2358 45) 62),Z3430⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z6993 u28 28) u98 98),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u91 Z1586 91),Z7851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2576,Z3725⟩,⟨⟨(R u71 Z746 71),(R Z7217 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1821,(R (R u117 Z2769 117) u125 125),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7458,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u71 Z2023 71),Z3121,(R (R Z5759 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6634,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z7747 u28 28) u98 98),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u45 Z2405 45),Z3517⟩,⟨⟨(R Z620 u5 5),Z7042,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1640,Z2634,Z3789⟩,⟨⟨(R u76 Z791 76),Z7262,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z1865 u98 98),(R u117 Z2862 117),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨Z1077,Z7485,Z1077,Z1077⟩,Z2078,Z3231,(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6062 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z7590 u28 28),Z1128,Z1128⟩,(R Z2187 u98 98),Z3318⟩,⟨⟨(R u65 Z415 65),Z6895,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z7768 u28 28),Z1461,Z1461⟩,Z2482,Z3615⟩,⟨⟨Z687,(R Z7134 u28 28),Z687,Z687⟩,(R u65 Z1704 65),Z2664,Z3880⟩,⟨⟨(R u65 Z849 65),(R Z7297 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1965,(R u121 Z2961 121),(R (R Z5663 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6226,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1167 71),(R Z7692 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2287 76),Z3386⟩,⟨⟨(R u76 Z477 76),Z6939,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,Z7823,Z1553,Z1553⟩,Z2506,Z3665⟩,⟨⟨(R u7 Z716 7),Z7183,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1791 u3 3) u43 43),(R (R Z2714 u84 84) u120 120),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7440,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1995 7),(R u121 (R u91 Z3059 91) 121),Z5707⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6518,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7730,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u62 Z2365 62),Z3446⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z6997 u28 28),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,(R u91 Z1591 91),(R Z2584 u58 58),Z3733⟩,⟨⟨Z758,Z7241,Z758,Z758⟩,Z1829,(R u62 Z2789 62),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7465 u98 98),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,Z2052,(R u126 Z3200 126),(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6678,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R Z7751 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R Z2448 u107 107) u109 109),Z3531⟩,⟨⟨(R Z646 u69 69),Z7075,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1652,Z2645,Z3854⟩,⟨⟨Z798,(R Z7267 u98 98),Z798,Z798⟩,(R u117 Z1903 117),(R u117 Z2866 117),Z5602⟩,⟨⟨(R Z1098 u30 30),(R Z7512 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2082 u120 120),Z3242,(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5842,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z7527 u28 28),Z1108,Z1108⟩,(R u121 Z2117 121),(R Z3259 u125 125)⟩,⟨⟨(R u71 Z364 71),Z6884,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1388 91),(R Z7756 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2453 u107 107) u109 109),Z3566⟩,⟨⟨Z652,Z7093,Z652,Z652⟩,Z1657,Z2651,Z3862⟩,⟨⟨Z804,Z7274,Z804,Z804⟩,Z1927,(R u57 Z2941 57),(R (R Z5619 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6126,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1139 7),(R Z7595 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2256,Z3327⟩,⟨⟨(R u65 Z428 65),Z6900,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,Z7791,Z1490,Z1490⟩,Z2489,Z3635⟩,⟨⟨Z699,(R Z7151 u98 98),Z699,Z699⟩,Z1734,(R u20 Z2670 20),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z859,(R Z7359 u28 28),Z859,Z859⟩,Z1974,(R u126 (R u121 Z2996 121) 126),(R (R Z5673 u43 43) u107 107)⟩⟩,⟨⟨⟨Z289,Z6330,Z289,Z289⟩,⟨(R u71 Z1175 71),Z7698,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u45 Z2318 45) u61 61),Z3415⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z6961 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R Z1579 u27 27),Z7836,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u121 Z2542 121),Z3691⟩,⟨⟨(R u7 Z725 7),Z7195,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1814 u67 67),(R u117 Z2748 117),Z5041⟩,⟨⟨(R u91 Z958 91),(R Z7449 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u71 Z2012 71),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6558 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7740 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u126 Z2390 126),Z3472⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z7017,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,Z1603,(R Z2612 u98 98),Z3756⟩,⟨⟨(R Z780 u12 12),(R Z7250 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u68 Z1851 68),(R u126 (R u117 Z2807 117) 126),(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R u117 Z1056 117),Z7473,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2057,(R u126 Z3205 126),(R (R Z5787 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5852,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z7535,Z1119,Z1119⟩,Z2147,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z368 71),Z6888,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1392 91),(R Z7760 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2463,Z3591⟩,⟨⟨Z663,(R Z7120 u98 98),Z663,Z663⟩,(R u1 Z1666 1),Z2657,Z3868⟩,⟨⟨(R u1 Z817 1),Z7282,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1943,(R u121 Z2949 121),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6162,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z7649 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2267 u12 12) u43 43),Z3373⟩,⟨⟨Z440,Z6910,Z440,Z440⟩,⟨(R Z1499 u125 125),(R Z7802 u98 98),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2497,Z3644⟩,⟨⟨Z703,Z7158,Z703,Z703⟩,Z1738,(R u20 Z2681 20),Z4992⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7407,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u7 Z1981 7),(R u57 Z3020 57),Z5692⟩⟩,⟨⟨⟨Z293,(R Z6362 u28 28),Z293,Z293⟩,⟨(R Z1206 u56 56),(R Z7707 u98 98),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 (R u45 Z2351 45) 62),Z3425⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z6984 u98 98),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1583,Z7846,Z1583,Z1583⟩,(R u121 (R u117 Z2550 117) 121),Z3708⟩,⟨⟨(R u71 Z740 71),Z7200,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1818,(R u117 Z2761 117),Z5236⟩,⟨⟨(R u20 Z974 20),Z7454,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2019 71),Z3117,(R (R Z5754 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6610 u98 98),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R Z7744 u28 28) u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3505⟩,⟨⟨(R u76 Z595 76),Z7030,(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2623,Z3776⟩,⟨⟨Z787,(R Z7256 u28 28),Z787,Z787⟩,(R u68 Z1862 68),Z2825,(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u117 Z1067 117),Z7482,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2071,(R u126 Z3209 126),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5872 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,(R Z7578 u28 28),Z1125,Z1125⟩,(R Z2161 u58 58),(R u126 Z3306 126)⟩,⟨⟨(R u1 Z389 1),Z6892,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z7765 u28 28),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R Z2478 u64 64),Z3610⟩,⟨⟨Z683,(R (R Z7129 u28 28) u98 98),Z683,Z683⟩,(R u65 Z1700 65),Z2661,Z3876⟩,⟨⟨(R u65 Z843 65),Z7288,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1954,(R u121 Z2955 121),Z5656⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z6202 u98 98),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z7689 u28 28) u98 98),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2283 76),Z3382⟩,⟨⟨(R u76 Z467 76),(R Z6922 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R Z7813 u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2503,Z3651⟩,⟨⟨(R u7 Z710 7),Z7168,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1788 u3 3),Z2695,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7435,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1990 7),(R u121 (R u91 Z3048 91) 121),(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6410 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7723,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u62 Z2360 62),Z3441⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z6994 u28 28),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,Z1588,Z2579,Z3726⟩,⟨⟨(R u71 Z748 71),(R Z7238 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1823,(R (R u117 Z2770 117) u125 125),(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z7461 u98 98),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,Z2024,Z3123,(R (R Z5760 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6638,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7748 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2426 u43 43),Z3519⟩,⟨⟨Z628,(R Z7058 u28 28),Z628,Z628⟩,Z1643,Z2642,Z3823⟩,⟨⟨(R u76 Z795 76),Z7264,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1871,(R u117 Z2863 117),(R (R Z5584 u56 56) u120 120)⟩,⟨⟨Z1079,Z7486,Z1079,Z1079⟩,(R Z2079 u120 120),(R (R Z3232 u61 61) u64 64),(R (R Z5805 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6086,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z7591 u28 28),Z1129,Z1129⟩,(R Z2188 u98 98),Z3319⟩,⟨⟨(R u65 Z418 65),Z6896,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7769 u98 98),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2484,Z3619⟩,⟨⟨Z689,(R Z7135 u28 28),Z689,Z689⟩,(R Z1706 u98 98),Z2665,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z7299 u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1966,(R u121 Z2962 121),Z5666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6294,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1169 71),(R Z7693 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2288 76),Z3388⟩,⟨⟨(R u76 Z479 76),Z6943,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1557,Z7824,Z1557,Z1557⟩,(R u57 Z2509 57),Z3670⟩,⟨⟨(R u7 Z719 7),Z7185,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1792,(R (R Z2715 u84 84) u120 120),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7445 u28 28) u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1996 7),Z3071,Z5710⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z6538 u28 28) u98 98),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z7733 u28 28) u98 98),Z1235,Z1235⟩,(R u62 Z2367 62),Z3451⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z6999 u28 28),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,(R u91 Z1592 91),Z2599,Z3735⟩,⟨⟨Z772,Z7243,Z772,Z772⟩,Z1830,(R u62 Z2790 62),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z7467 u98 98),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R Z2053 u56 56),(R u126 Z3201 126),Z5777⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6682,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1378 91),(R Z7752 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2449 u107 107) u109 109),Z3534⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z7077,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,Z1653,Z2646,Z3858⟩,⟨⟨Z799,(R Z7268 u98 98),Z799,Z799⟩,(R u117 Z1909 117),Z2869,(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R Z1102 u30 30),Z7518,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2083,Z3245,(R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5844 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1109,(R Z7528 u28 28),Z1109,Z1109⟩,(R u121 Z2119 121),(R Z3260 u125 125)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z6885,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u91 Z1389 91),(R Z7757 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2454,Z3568⟩,⟨⟨Z653,(R Z7097 u28 28),Z653,Z653⟩,Z1658,Z2652,Z3863⟩,⟨⟨Z808,Z7277,Z808,Z808⟩,Z1928,(R u57 Z2945 57),(R (R Z5620 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6130 u28 28),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1141 7),(R Z7596 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2259,Z3328⟩,⟨⟨(R u65 Z430 65),Z6902,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u125 125),Z7792,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2490,Z3637⟩,⟨⟨Z700,Z7153,Z700,Z700⟩,Z1735,Z2674,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z864,(R Z7360 u28 28),Z864,Z864⟩,(R Z1975 u98 98),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z290,Z6334,Z290,Z290⟩,⟨Z1182,Z7700,Z1182,Z1182⟩,(R (R u45 Z2320 45) u61 61),Z3420⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z6972 u28 28),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R u91 Z1580 91),Z7838,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3692⟩,⟨⟨(R u71 Z733 71),Z7197,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1815 u67 67) u107 107),(R u117 Z2755 117),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z7450 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u71 Z2013 71),Z3102,(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6562 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z7741 u28 28) u98 98),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u126 Z2391 126),Z3475⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z7018,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,Z1606,Z2613,Z3759⟩,⟨⟨(R Z783 u12 12),(R Z7252 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u68 Z1853 68),(R u126 Z2815 126),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u117 Z1058 117),Z7479,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2061,(R u126 Z3206 126),Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5854 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,Z7555,Z1121,Z1121⟩,Z2151,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z369 71),Z6889,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1393 91),(R Z7761 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2465,Z3595⟩,⟨⟨(R Z676 u30 30),Z7121,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u1 Z1668 1),Z2658,Z3873⟩,⟨⟨(R u1 Z823 1),Z7283,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1946,(R u121 Z2951 121),(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6174,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z7650 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2268 u12 12),Z3375⟩,⟨⟨(R u26 Z457 26),Z6911,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u126 Z1530 126),(R Z7808 u98 98),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2500,Z3645⟩,⟨⟨Z704,Z7163,Z704,Z704⟩,Z1765,(R u20 Z2682 20),Z5000⟩,⟨⟨(R u26 Z882 26),Z7409,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1984 7),(R u57 Z3029 57),Z5693⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6382,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1210,(R Z7708 u98 98),Z1210,Z1210⟩,(R u62 (R u45 Z2354 45) 62),Z3427⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z6985,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1584 91),Z7847,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3713⟩,⟨⟨(R u71 Z742 71),(R Z7205 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1819,(R (R u117 Z2766 117) u125 125),Z5240⟩,⟨⟨(R u20 Z977 20),Z7456,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2021 71),Z3119,(R (R Z5755 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6614 u98 98),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z7745 u28 28) u98 98),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u45 Z2403 45),Z3509⟩,⟨⟨Z599,Z7032,Z599,Z599⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2629,Z3780⟩,⟨⟨Z788,Z7260,Z788,Z788⟩,(R u68 Z1863 68),(R (R Z2848 u53 53) u56 56),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R Z1070 u69 69),Z7483,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2074,(R u126 (R Z3210 u125 125) 126),(R (R Z5800 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6030,Z35,Z35⟩,⟨Z1126,(R Z7588 u28 28),Z1126,Z1126⟩,(R Z2183 u98 98),(R Z3315 u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z6893 u98 98),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z7766 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2480 u64 64),Z3611⟩,⟨⟨Z684,(R Z7130 u28 28),Z684,Z684⟩,(R u65 Z1701 65),Z2662,Z3877⟩,⟨⟨(R u65 Z845 65),Z7289,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1959,(R u121 Z2956 121),Z5657⟩⟩,⟨⟨⟨Z247,Z6214,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z7690 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u76 Z2284 76),Z3384⟩,⟨⟨(R u76 Z470 76),Z6935,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),(R Z7815 u98 98),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2504,Z3661⟩,⟨⟨(R u7 Z713 7),Z7170,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1789 u3 3) u43 43),Z2700,Z5014⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7436 u98 98),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1992 7),(R u121 Z3055 121),(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6434,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7727,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u62 Z2362 62),Z3443⟩,⟨⟨(R u76 Z578 76),(R Z6995 u28 28),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1589,(R Z2581 u58 58),Z3729⟩,⟨⟨(R u71 Z749 71),Z7239,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1824,(R (R u117 Z2771 117) u125 125),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z1023,(R Z7463 u98 98),Z1023,Z1023⟩,Z2030,(R u62 Z3191 62),(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6646,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R Z7749 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2435,Z3525⟩,⟨⟨Z631,(R Z7072 u28 28),Z631,Z631⟩,Z1646,Z2643,Z3824⟩,⟨⟨(R u76 Z796 76),(R Z7265 u98 98),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z1894 u5 5) u53 53),(R u117 Z2864 117),(R (R Z5585 u56 56) u120 120)⟩,⟨⟨Z1082,(R Z7491 u28 28),Z1082,Z1082⟩,(R Z2080 u120 120),(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6094,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z7592 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2242,Z3323⟩,⟨⟨(R u65 Z421 65),Z6897,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7778,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2485,Z3620⟩,⟨⟨Z692,(R Z7136 u28 28),Z692,Z692⟩,Z1723,Z2666,Z3882⟩,⟨⟨(R u65 Z853 65),Z7300,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1971 u98 98),(R u121 Z2963 121),(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6310 u28 28),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u71 Z1171 71),(R Z7694 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2289 u107 107),Z3390⟩,⟨⟨(R u76 Z481 76),Z6945,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1562,Z7826,Z1562,Z1562⟩,(R u121 Z2535 121),Z3675⟩,⟨⟨(R u7 Z720 7),Z7186,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1797,(R Z2716 u84 84),(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z924 20),(R Z7446 u28 28),(R u20 Z924 20),(R u20 Z924 20)⟩,(R u7 Z1997 7),(R (R Z3092 u58 58) u64 64),(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6542 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7734 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u62 Z2368 62),Z3469⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z7009 u98 98),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,Z1594,(R Z2607 u98 98),Z3737⟩,⟨⟨Z774,Z7244,Z774,Z774⟩,Z1832,(R u62 Z2792 62),Z5301⟩,⟨⟨Z1051,Z7469,Z1051,Z1051⟩,(R Z2054 u56 56),(R u126 Z3202 126),(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),Z6690,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u91 Z1381 91),(R Z7753 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2450 u107 107) u109 109),Z3550⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z7078,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1654,Z2647,Z3859⟩,⟨⟨Z800,(R Z7269 u98 98),Z800,Z800⟩,(R (R Z1919 u69 69) u109 109),(R Z2876 u120 120),Z5615⟩,⟨⟨Z1103,Z7520,Z1103,Z1103⟩,(R u57 (R u45 Z2089 45) 57),Z3254,(R (R Z5816 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20420 ok20420)
