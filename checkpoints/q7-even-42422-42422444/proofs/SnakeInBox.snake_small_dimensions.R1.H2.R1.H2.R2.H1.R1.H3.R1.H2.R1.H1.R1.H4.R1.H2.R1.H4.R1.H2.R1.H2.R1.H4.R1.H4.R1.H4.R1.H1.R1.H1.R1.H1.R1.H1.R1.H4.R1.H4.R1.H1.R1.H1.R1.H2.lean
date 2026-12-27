import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s27520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14630469643) (lf 57349) (lf 57349)) (node (lf 14966595743) (lf 8486457131592242069548) (lf 14966595743) (lf 14966595743)) (node (lf 1477220814650114056) (lf 747672310303211528) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 25233924212)) (node (node (lf 900803498022609030) (lf 83570937200664) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88858040197222780681601030) (lf 1053967664244621364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416017) (lf 999900281742016524) (lf 5436416017) (lf 5436416017)) (lf 3195179)) (node (node (lf 1812127763) (lf 8043600157037493141532) (lf 1812127763) (lf 1812127763)) (node (lf 104465350082726) (lf 119860189937736) (lf 104465350082726) (lf 104465350082726)) (node (lf 778271) (lf 891797393983979546) (lf 778271) (lf 778271)) (lf 3490135)) (node (node (lf 119307280507017) (lf 704552) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466155454634) (lf 8634058127770183745620) (lf 104466155454634) (lf 104466155454634)) (node (lf 61030211084363) (lf 14497022000) (lf 61030211084363) (lf 61030211084363)) (lf 702645113813434392))) (node (node (node (lf 1335429) (lf 981894678989979720) (lf 1335429) (lf 1335429)) (node (lf 725166411895472272) (lf 981884780365135924) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206509478091) (lf 855758700554993672) (lf 129206509478091) (lf 129206509478091)) (lf 3449251)) (node (node (lf 81000834017453136196747268) (lf 7822320290746845429784) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1333091880732508196) (lf 128655075131446) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698569875) (lf 6125057704176870785044) (lf 14698569875) (lf 14698569875)) (lf 3522869)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 128657088397396) (lf 12550824099) (lf 12550824099)) (node (lf 6778806339) (lf 891800692518862880) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 50031738724379) (lf 819749693805723692) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192414) (lf 1026940569861783642) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315742797) (lf 122058139484228) (lf 7315742797) (lf 7315742797)) (lf 819740903148535836))) (node (node (node (lf 1409392645) (lf 119854821228551) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 15704342580) (lf 15235063971) (lf 15235063971)) (node (lf 59928551710789) (lf 5682263784414951669772) (lf 59928551710789) (lf 59928551710789)) (lf 3211535)) (node (node (lf 1187975) (lf 8412697165899917639704) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 119859250413626) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 65426780905495) (lf 8191246162823429537812) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 1026906483659030556) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 7822338331533634011208) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876069) (lf 999900283352629284) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 8043618172539877081226) (lf 8633895976193365557292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412128323) (lf 972854494452875272) (lf 46734412128323) (lf 46734412128323)) (node (lf 974899) (lf 7453376422963449479230) (lf 974899) (lf 974899)) (lf 109960223064116))) (node (node (node (lf 581639) (lf 6862963498122637312024) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 116554004594740) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 7453160222693544607756) (lf 5436465223) (lf 5436465223)) (lf 3375389)) (node (node (lf 2214731789) (lf 7822194192156302082076) (lf 2214731789) (lf 2214731789)) (node (lf 95119165653132) (lf 8486457139288823463994) (lf 95119165653132) (lf 95119165653132)) (node (lf 1558295504352788506) (lf 909809593067536406) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342667)) (node (node (lf 711652314142883974) (lf 1053936877918584872) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653869361651826838) (lf 954875279242330188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219110) (lf 972881984257245222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391869)) (node (node (lf 86321998758028) (lf 11543707692) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 972859992011096072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023543) (lf 909835983762571334) (lf 2023543) (lf 2023543)) (lf 900822189115768890)))) (node (node (node (node (lf 548869) (lf 15436144742) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 94566053756972) (lf 12819095703) (lf 12819095703)) (node (lf 14564270217) (lf 101164196954120) (lf 14564270217) (lf 14564270217)) (lf 210014640652382)) (node (node (lf 614411) (lf 7527109335172172431384) (lf 614411) (lf 614411)) (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107603027) (lf 999917873928060940) (lf 6107603027) (lf 6107603027)) (lf 3326251)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 13422755912) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14967062686) (lf 828753601639006240) (lf 14967062686) (lf 14967062686)) (lf 3473755)) (node (node (lf 119307817394325) (lf 983080) (lf 119307817394325) (lf 119307817394325)) (node (lf 855786745484361882) (lf 1026937271326900308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61030076801067) (lf 5369266224) (lf 61030076801067) (lf 61030076801067)) (lf 10201653272))) (node (node (node (lf 1597575) (lf 1053952273028038728) (lf 1597575) (lf 1597575)) (node (lf 88521156264080) (lf 12482723892) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410416439491) (lf 74772159954952) (lf 120410416439491) (lf 120410416439491)) (lf 3178761)) (node (node (lf 95118293049477) (lf 918817892639277080) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8412670160794827784246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531287650685304852) (lf 828753600833699860) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522871)) (node (node (lf 83418980732527781374738436) (lf 7527172387765978988572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716796102272647188) (lf 15435874390) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913024035) (lf 999917875270238240) (lf 6913024035) (lf 6913024035)) (lf 3359083)) (node (node (lf 102815008792731) (lf 94563771777068) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1053967665184194660) (lf 1597507) (lf 1597507)) (node (lf 7315497005) (lf 999907981276201030) (lf 7315497005) (lf 7315497005)) (lf 85770967646236))) (node (node (node (lf 4630683653) (lf 6715317487938654404632) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 109956934729780) (lf 12013887651) (lf 12013887651)) (node (lf 59928551661581) (lf 6272559594774731063308) (lf 59928551661581) (lf 59928551661581)) (lf 3326223)) (node (node (lf 1302667) (lf 85765396955164) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 12483231802) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 118757188812820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227973)) (node (node (lf 30238650343447) (lf 8412697168098940895260) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8634031099575349706824) (lf 135802102669463) (lf 135802102669463)) (node (lf 59930162274341) (lf 828755801064947750) (lf 59930162274341) (lf 59930162274341)) (lf 3506547)) (node (node (lf 15944730714125) (lf 7822257251347178405932) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 6124985639985762959368) (lf 55531042054213) (lf 55531042054213)) (node (lf 13651122103079349665842) (lf 118760007139390) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 5771788295))) (node (node (node (lf 1630343) (lf 8043555118842196099096) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 1053958868151468084) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 693631313797922828) (lf 6375989323) (lf 6375989323)) (lf 3522845)) (node (node (lf 3288473609) (lf 774704905868115996) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1053944574500323386) (lf 3288719399) (lf 3288719399)) (node (lf 122610245001371) (lf 909809593470238742) (lf 122610245001371) (lf 122610245001371)) (lf 3211601)) (node (node (lf 1253401) (lf 126450682724392) (lf 1253401) (lf 1253401)) (node (lf 12416630936) (lf 8412697194487219961932) (lf 12416630936) (lf 12416630936)) (node (lf 16577781959) (lf 891803991053746214) (lf 16577781959) (lf 16577781959)) (lf 3506557)) (node (node (lf 2214846487) (lf 8486403088396713525292) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 720650711733633032) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121147447) (lf 118760544256070) (lf 8121147447) (lf 8121147447)) (lf 13422362635)))) (node (node (node (node (lf 548875) (lf 983047) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 8634103141776224976940) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 118756382998536) (lf 58829979623499) (lf 58829979623499)) (lf 3162371)) (node (node (lf 1663115) (lf 112160387203096) (lf 1663115) (lf 1663115)) (node (lf 1035923583015338118) (lf 837769594302578742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151171) (lf 693635711039127572) (lf 5839151171) (lf 5839151171)) (lf 3178801)) (node (node (lf 14161240211) (lf 8412553052910864777244) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 125358016593996) (lf 3959857203) (lf 3959857203)) (node (lf 6376005665) (lf 891813892027105312) (lf 6376005665) (lf 6376005665)) (lf 3408225)) (node (node (lf 119307817394313) (lf 981896874993221672) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341791) (lf 1035947767908483158) (lf 4228341791) (lf 4228341791)) (node (lf 13355929156955920744490) (lf 122060286967856) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 954846692946640920))) (node (node (node (lf 1335443) (lf 1026937272333533268) (lf 1335443) (lf 1335443)) (node (lf 3422855203) (lf 1053944574500094004) (lf 3422855203) (lf 3422855203)) (node (lf 8634004080183119200394) (lf 972886380290555912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293449)) (node (node (lf 6346382602072256233604) (lf 8633995044390051610648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 1053942375477067830) (lf 102816082665643) (lf 102816082665643)) (node (lf 14497259730) (lf 118759605043220) (lf 14497259730) (lf 14497259730)) (lf 3506491)) (node (node (lf 117108525670547) (lf 8633995046589074866204) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 126458467762266) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772459235) (lf 972868789983297572) (lf 15772459235) (lf 15772459235)) (lf 3506539)) (node (node (lf 120409073885339) (lf 94566053478444) (lf 120409073885339) (lf 120409073885339)) (node (lf 97322144410151951708749891) (lf 122058139672670) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7449960495) (lf 999910180299456586) (lf 7449960495) (lf 7449960495)) (lf 11543085067))) (node (node (node (lf 10000375941) (lf 702645110525100056) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902627) (lf 109959216431156) (lf 29139809902627) (lf 29139809902627)) (node (lf 12249124497688531337228) (lf 666609715228344332) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3227927)) (node (node (lf 1433735) (lf 85767678656540) (lf 1433735) (lf 1433735)) (node (lf 59926403964965) (lf 8043699252721969889338) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564262040) (lf 828753600967917590) (lf 14564262040) (lf 14564262040)) (lf 3260743)) (node (node (lf 84023517438318590189256710) (lf 1026906485001322524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8634103157169387765832) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076771388835266596) (lf 855785095410728998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424633)) (node (node (lf 1279038238836817932) (lf 109962706092076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 7305577260705321746440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859795) (lf 999907975236206660) (lf 1859795) (lf 1859795)) (lf 125351036878855))) (node (node (node (lf 79790579942186610048679940) (lf 837753097467363352) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125355399856260) (lf 126450683002932) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 828753600296828940) (lf 7449862223) (lf 7449862223)) (lf 3178789)) (node (node (lf 5436219409) (lf 954848888547082268) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 981886981401952314) (lf 4228243499) (lf 4228243499)) (node (lf 122060489179290) (lf 720660607338283034) (lf 122060489179290) (lf 122060489179290)) (lf 3391829)) (node (node (lf 18143619751945) (lf 12482723880) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 8634103159368411021388) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805189808295) (lf 891806189405732906) (lf 135805189808295) (lf 135805189808295)) (lf 3408255)) (node (node (lf 4228112411) (lf 918828887755554860) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278150) (lf 828752500516749320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7986798679) (lf 122060286967888) (lf 7986798679) (lf 7986798679)) (lf 13691347020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284206678088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 12214255668) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385855918090) (lf 101164197216264) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3260675)) (node (node (lf 42334217805837) (lf 125354526933016) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 12214517814) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 720657308803399700) (lf 14698586323) (lf 14698586323)) (lf 3391797)) (node (node (lf 46732801122323) (lf 112160655638556) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 14227783764) (lf 3691405347) (lf 3691405347)) (node (lf 23622975520) (lf 972881983854592032) (lf 23622975520) (lf 23622975520)) (lf 3342691)) (node (node (lf 7969714099905612644488) (lf 1053958868151468072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911309487) (lf 1053967664244621398) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772434602) (lf 108863999754308) (lf 15772434602) (lf 15772434602)) (lf 83571944390680))) (node (node (node (lf 872488965) (lf 119855827861590) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 704564) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 999917873659625480) (lf 1679437) (lf 1679437)) (lf 3244301)) (node (node (lf 253969) (lf 8634031073187070640152) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (node (lf 14497259668) (lf 909808493555908628) (lf 14497259668) (lf 14497259668)) (lf 3244351)) (node (node (lf 117108525670533) (lf 8486457122796149047324) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 128658162139236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 118758262046756) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 120409073868947) (lf 7822239236948668891180) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 958563) (lf 122058139615326) (lf 958563) (lf 958563)) (lf 102263909990452))) (node (node (node (lf 1105927) (lf 8633778871607937433624) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 1026932871938015284) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758972044) (lf 972858892767887372) (lf 13758972044) (lf 13758972044)) (lf 3162395)) (node (node (lf 1695919) (lf 6862963500321660567580) (lf 1695919) (lf 1695919)) (node (lf 11068532859376786243596) (lf 918836586618650682) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 50033349713947) (lf 118759605059606) (lf 50033349713947) (lf 50033349713947)) (lf 3162443)) (node (node (lf 100615582834835) (lf 94561490010152) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 8043735291414593568844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 101166210482214) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 86322065875085) (lf 119858310889516) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 828744803935240200) (lf 47834058006599) (lf 47834058006599)) (node (lf 991349) (lf 122060286967876) (lf 991349) (lf 991349)) (lf 128649974415371))) (node (node (node (lf 684626317392527492) (lf 981868287690702872) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239321546787) (lf 1035947767908483124) (lf 30239321546787) (lf 30239321546787)) (node (lf 122059683872966) (lf 891813890684928012) (lf 122059683872966) (lf 122059683872966)) (lf 3309863)) (node (node (lf 87970662154376) (lf 1035913683047710748) (lf 87970662154376) (lf 87970662154376)) (node (lf 7449600047) (lf 1053944575440011322) (lf 7449600047) (lf 7449600047)) (node (lf 6376087639) (lf 828753601236353050) (lf 6376087639) (lf 6376087639)) (lf 3539285)) (node (node (lf 119307280507029) (lf 102262634922024) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276715) (lf 981901273039814740) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876169) (lf 972881984525680682) (lf 1876169) (lf 1876169)) (lf 3539327)) (node (node (lf 6375858207) (lf 918828890037256236) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 8191093033839028895752) (lf 40136939708425) (lf 40136939708425)) (lf 16577773750) (lf 1106006))))) (node (node (node (node (node (lf 90117) (lf 15301640199) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 8634031084182186917932) (lf 10671579287) (lf 10671579287)) (node (lf 14564270279) (lf 972868788104249352) (lf 14564270279) (lf 14564270279)) (lf 25502318700)) (node (node (lf 106507) (lf 100065759117336) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 125352379449396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396576851988690042896) (lf 7305766414088694906892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244331)) (node (node (lf 10134659219) (lf 8412535038512355262492) (lf 10134659219) (lf 10134659219)) (node (lf 26941055115281) (lf 125357748158536) (lf 26941055115281) (lf 26941055115281)) (node (lf 6376087639) (lf 999917874867585050) (lf 6376087639) (lf 6376087639)) (lf 3359067)) (node (node (lf 119309428007063) (lf 14630469672) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466155454618) (lf 981901275053113428) (lf 104466155454618) (lf 104466155454618)) (node (lf 61030211084331) (lf 122058139484208) (lf 61030211084331) (lf 61030211084331)) (lf 83571943735320))) (node (node (node (lf 1597573) (lf 1026930675263766600) (lf 1597573) (lf 1597573)) (node (lf 88521290514584) (lf 1026920777309929524) (lf 88521290514584) (lf 88521290514584)) (node (lf 120410282221763) (lf 7305766411889671651336) (lf 120410282221763) (lf 120410282221763)) (lf 3514795)) (node (node (lf 112709673787525) (lf 8043681219631762702360) (lf 112709673787525) (lf 112709673787525)) (node (lf 1333091880732508168) (lf 12214796342) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981901281160872082) (lf 738671705970737172) (lf 981901281160872082) (lf 981901281160872082)) (lf 3359031)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 14228062292) (lf 12550824083) (lf 12550824083)) (node (lf 6778806307) (lf 972886381901168672) (lf 6778806307) (lf 6778806307)) (lf 3359079)) (node (node (lf 85231410240267290920763402) (lf 11543150636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844126878) (lf 1035947769116541018) (lf 105015844126878) (lf 105015844126878)) (node (lf 7315742765) (lf 12348932164) (lf 7315742765) (lf 7315742765)) (lf 10469212171))) (node (node (node (lf 2483134469) (lf 119855828107354) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 983092) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 5903624713299868942348) (lf 42336231399437) (lf 42336231399437)) (lf 3244303)) (node (node (lf 1302673) (lf 8634058094784834912280) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 125356808634426) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248672326) (lf 909808493958610964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457347)) (node (node (lf 954848892909928580) (lf 1035913683047989276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 8412634141893413404744) (lf 135802505339063) (lf 135802505339063)) (node (lf 59930162520133) (lf 8191246171619522560036) (lf 59930162520133) (lf 59930162520133)) (lf 3391859)) (node (node (lf 1286173) (lf 819749698234925100) (lf 1286173) (lf 1286173)) (node (lf 55530505150531) (lf 5682263782215928414216) (lf 55530505150531) (lf 55530505150531)) (node (lf 811091) (lf 891817185193279550) (lf 811091) (lf 811091)) (lf 109960491499572))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 981901273039798324) (lf 55528894275589) (lf 55528894275589)) (node (lf 6376005711) (lf 675616915288408076) (lf 6376005711) (lf 6376005711)) (lf 3391773)) (node (node (lf 3288473613) (lf 774704903586414620) (lf 3288473613) (lf 3288473613)) (node (lf 11611177100) (lf 8634031091878768312378) (lf 11611177100) (lf 11611177100)) (node (lf 12765570287405265141786) (lf 82468741349398) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3457357)) (node (node (lf 819738705199775878) (lf 94566053412904) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 1026932871938097228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400238163494748198) (lf 891803990382641190) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3416479)) (node (node (lf 87971467526284) (lf 7527172396562072010796) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217821735768226848774) (lf 5903651732698609958920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 991351) (lf 118760544010310) (lf 991351) (lf 991351)) (lf 918836587893719098)))) (node (node (node (node (lf 548871) (lf 15704342535) (lf 548871) (lf 548871)) (node (lf 14966579351) (lf 8412697176895033917484) (lf 14966579351) (lf 14966579351)) (node (lf 118760746303624) (lf 74771354484744) (lf 118760746303624) (lf 118760746303624)) (lf 210014640652350)) (node (node (lf 1155211) (lf 8633913979596758794264) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 8043618185729653817398) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933443) (lf 118756651941900) (lf 5704933443) (lf 5704933443)) (lf 3391789)) (node (node (lf 12013723795) (lf 7379535384781250838556) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842846736) (lf 116561923440716) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610177917086) (lf 8191102054232423186464) (lf 122610177917086) (lf 122610177917086)) (lf 3490139)) (node (node (lf 101715094446217) (lf 954873077803057192) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 1035944470581657684) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 909835981346619440) (lf 61030076604459) (lf 61030076604459)) (lf 10200743947))) (node (node (node (lf 1204363) (lf 109960223457352) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 954865381221548084) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 118756383162376) (lf 129207314800843) (lf 129207314800843)) (lf 3211529)) (node (node (lf 112710479093893) (lf 8043699234030272217112) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 8634031089679745056822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308434414017740820) (lf 8191102047635353419796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359035)) (node (node (lf 83418980840614172431630340) (lf 8633977032190565351452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387172460461588500) (lf 15704342614) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181459523) (lf 118757994119200) (lf 7181459523) (lf 7181459523)) (lf 3391851)) (node (node (lf 120407194837147) (lf 981879282806980652) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 1053968764695822438) (lf 4765294659) (lf 4765294659)) (node (lf 13429720636300764741676) (lf 108864000081990) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 100059182333963))) (node (node (node (lf 9463472261) (lf 6862891440528599253016) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 981894675969933364) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531386436) (lf 666609713886167052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3195157)) (node (node (lf 1433739) (lf 10469310492) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 119311307448473) (lf 828750302432985110) (lf 119311307448473) (lf 119311307448473)) (lf 3162439)) (node (node (lf 47830836387863) (lf 8634058096983858167836) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 954873080219074632) (lf 105015642841255) (lf 105015642841255)) (node (lf 13134604257418382426180) (lf 101166210220070) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3252619)) (node (node (lf 18143888187405) (lf 8412553061706957799468) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 666607514862911496) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023651) (lf 999917877283504190) (lf 2023651) (lf 2023651)) (lf 9060401204))) (node (node (node (lf 1122313) (lf 8412490000317058220056) (lf 1122313) (lf 1122313)) (node (lf 94569074278532) (lf 116556286296116) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 720652910756888588) (lf 7449731147) (lf 7449731147)) (lf 3178785)) (node (node (lf 5435957257) (lf 819740897712701468) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 102262635151418) (lf 4228259887) (lf 4228259887)) (node (lf 120410684874907) (lf 118757322784790) (lf 120410684874907) (lf 120410684874907)) (lf 3244369)) (node (node (lf 18143619768341) (lf 128649974415400) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416630936) (lf 8486484170782192386124) (lf 12416630936) (lf 12416630936)) (node (lf 16577781927) (lf 118758396526630) (lf 16577781927) (lf 16577781927)) (lf 3539325)) (node (node (lf 4228128799) (lf 8633977040986658373676) (lf 4228128799) (lf 4228128799)) (node (lf 927851487757353094) (lf 7305631303900850290696) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974951) (lf 999907976310145094) (lf 974951) (lf 974951)) (lf 13690830855)))) (node (node (node (node (lf 286739) (lf 1106040) (lf 286739) (lf 286739)) (node (lf 2214846493) (lf 1026915281094344748) (lf 2214846493) (lf 2214846493)) (node (lf 58829174300739) (lf 855785093397463048) (lf 58829174300739) (lf 58829174300739)) (lf 3187075)) (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 7305604288900155785236) (lf 5839151123) (lf 5839151123)) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 8633913981795782049820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 126457528238156) (lf 3557187619) (lf 3557187619)) (node (lf 23623090256) (lf 118759605141536) (lf 23623090256) (lf 23623090256)) (lf 3440993)) (node (node (lf 119309428072601) (lf 1053954470104891432) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228309039) (lf 1053962166686400598) (lf 4228309039) (lf 4228309039)) (node (lf 13355938164155175485482) (lf 14496415792) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 83571944112152))) (node (node (node (lf 1597587) (lf 1035944471588290644) (lf 1597587) (lf 1597587)) (node (lf 6644080675) (lf 13422362676) (lf 6644080675) (lf 6644080675)) (node (lf 8634058124478226456714) (lf 8191246156226359771144) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3326217)) (node (node (lf 7526974222789667537028) (lf 8043735262827291246616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 8412697182392592056374) (lf 129204361732267) (lf 129204361732267)) (node (lf 118761551708308) (lf 999900282278887444) (lf 118761551708308) (lf 118761551708308)) (lf 3522875)) (node (node (lf 86321931657349) (lf 918820093944234012) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 128657491050586) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789635) (lf 828755800930730020) (lf 15369789635) (lf 15369789635)) (lf 3539307)) (node (node (lf 102815008776339) (lf 6863008545114027376684) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 122060287156318) (lf 13624729795) (lf 13624729795)) (node (lf 7449927759) (lf 14497022032) (lf 7449927759) (lf 7449927759)) (lf 900814488306286599))) (node (node (node (lf 11074117765) (lf 8043483061248158040088) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969251) (lf 954875276826345524) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679562) (lf 7305577262904345001996) (lf 1679562) (lf 1679562)) (lf 3277079)) (node (node (lf 1695879) (lf 1053928081825529884) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 8412634134196832010298) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311240331416) (lf 8191102048734865047574) (lf 119311240331416) (lf 119311240331416)) (lf 3293511)) (node (node (lf 84023517546404981246148614) (lf 8634112140179386712092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 1026930674257133640) (lf 135802505322663) (lf 135802505322663)) (node (lf 13134604257418382180388) (lf 101166210383910) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3449251)) (node (node (lf 1279039888305586188) (lf 112161729380396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681115943859833552900) (lf 666607517010395144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1859763) (lf 14496170052) (lf 1859763) (lf 1859763)) (lf 125353386082356))) (node (node (node (lf 79791760533807327459983364) (lf 10200973336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1026915284114751620) (lf 128649974693940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 7305676342096147333132) (lf 13893198023) (lf 13893198023)) (lf 3162407)) (node (node (lf 9731940489) (lf 85767678754844) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 8634103149472806371386) (lf 7449468971) (lf 7449468971)) (node (lf 120410617757850) (lf 7305631313796454940698) (lf 120410617757850) (lf 120410617757850)) (lf 3424597)) (node (node (lf 88520954929301) (lf 918836583665713192) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629418) (lf 1026932873280389196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108012517094375590) (lf 855785095679164458) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441023)) (node (node (lf 6375596059) (lf 8043699245025388494892) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 7305649318299359805448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798647) (lf 122060287098974) (lf 7986798647) (lf 7986798647)) (lf 14227767303)))) (node (node (node (node (lf 1106053) (lf 918844284475113544) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 900819985864507444) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385788735498) (lf 118759604944904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3318163)) (node (node (lf 80999653353768227677749252) (lf 128653061865496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 119858981978166) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 7305631310497920057364) (lf 14295916739) (lf 14295916739)) (lf 3424565)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 119860995244116) (lf 12550856883) (lf 12550856883)) (node (lf 1859683) (lf 8191210140623480274976) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 7969822190145161576584) (lf 116556286296104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911309471) (lf 125352379449430) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772237994) (lf 111063023042628) (lf 15772237994) (lf 15772237994)) (lf 85764591550471))) (node (node (node (lf 1409359877) (lf 125351037157383) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 14630469684) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 118756383506440) (lf 44535388921925) (lf 44535388921925)) (lf 3293453)) (node (node (lf 253963) (lf 981868287690981400) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 112162668904506) (lf 102816082649251) (lf 102816082649251)) (node (lf 52232641470535) (lf 81369229721620) (lf 52232641470535) (lf 52232641470535)) (lf 3277119)) (node (node (lf 702645114753925252) (lf 8634031075386093895708) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 15301804132) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007331) (lf 891813892295540772) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 6862900449933387776138) (lf 819749695953223724) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 828739306377019400) (lf 15235375299) (lf 15235375299)) (node (lf 958547) (lf 891817184522174526) (lf 958547) (lf 958547)) (lf 1105972))) (node (node (node (lf 73735) (lf 702645112806801432) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 1035940071326974004) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679500) (lf 8191020978444014092300) (lf 1679500) (lf 1679500)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 94568469331996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 954865381355978810) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275530) (lf 999900282413105174) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195211)) (node (node (lf 100615985504407) (lf 837764092583575592) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 8412670172889455689804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65428391780423) (lf 118759605190694) (lf 65428391780423) (lf 65428391780423)) (lf 3187075)) (node (node (lf 88521223348365) (lf 125355869110316) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 675614715459846152) (lf 56630687899719) (lf 56630687899719)) (node (lf 958565) (lf 14496415812) (lf 958565) (lf 958565)) (lf 128652189450292))) (node (node (node (lf 7379382255801213173892) (lf 1026904284635496472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003282983) (lf 1053962166686400564) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465225) (lf 909828289194442764) (lf 5436465225) (lf 5436465225)) (lf 3326247)) (node (node (lf 1204243) (lf 1053928081825628188) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 112163608428616) (lf 11745452199) (lf 11745452199)) (node (lf 778331) (lf 118759605092378) (lf 778331) (lf 778331)) (lf 3359063)) (node (node (lf 101715631349911) (lf 13422362664) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276699) (lf 1026937269984608340) (lf 105015911276699) (lf 105015911276699)) (node (lf 15436906696) (lf 7453376411968333201450) (lf 15436906696) (lf 15436906696)) (lf 1105931)) (node (node (lf 10805829787) (lf 954857684774584364) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 828753600028393480) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161204) (lf 704523))))) (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 954857687056285740) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125705) (lf 8191102041038283653128) (lf 119310502125705) (lf 119310502125705)) (lf 7986864223)) (node (node (lf 221195) (lf 7527091320773662916632) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 126451891093556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1728595) (lf 972881982512414732) (lf 1728595) (lf 1728595)) (lf 3260715)) (node (node (lf 10403094675) (lf 8633895967397272535068) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 126457259802696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967062734) (lf 118757591466010) (lf 14967062734) (lf 14967062734)) (lf 3391835)) (node (node (lf 88520954912905) (lf 15301640232) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155389082) (lf 8486529211176512684116) (lf 104466155389082) (lf 104466155389082)) (node (lf 59930565173323) (lf 891817184522125360) (lf 59930565173323) (lf 59930565173323)) (lf 83571943833624))) (node (node (node (lf 1204359) (lf 1035937874518523976) (lf 1204359) (lf 1204359)) (node (lf 88521290514576) (lf 1053942375476805684) (lf 88521290514576) (lf 88521290514576)) (node (lf 129206375243971) (lf 855758701360300040) (lf 129206375243971) (lf 129206375243971)) (lf 3547567)) (node (node (lf 112710479126669) (lf 900803496411463704) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 8633995060882726027318) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 8191093040436098662420) (lf 1744981) (lf 1744981)) (lf 3408183)) (node (node (lf 46732801122309) (lf 128653330300956) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461703204) (lf 14630469718) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181492323) (lf 8191246169420499304480) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 85232590831888008332066826) (lf 918828887084269612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 1053962167626055770) (lf 105015575691422) (lf 105015575691422)) (node (lf 7315693645) (lf 108863999836230) (lf 7315693645) (lf 7315693645)) (lf 954848891969896476))) (node (node (node (lf 4630618117) (lf 119854821228555) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 918844280247222324) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 6051198665889813790732) (lf 59928820162629) (lf 59928820162629)) (lf 3260687)) (node (node (lf 1433745) (lf 8634103130781108699160) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 126456320278586) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12618104422856248672278) (lf 118757188567060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178821)) (node (node (lf 954848893111279748) (lf 1053928081825906716) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107859607) (lf 8633995070778330677320) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930162520101) (lf 999917875538673700) (lf 59930162520101) (lf 59930162520101)) (lf 3424627)) (node (node (lf 18143888236565) (lf 102266124582956) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 5903624711100845686792) (lf 46734412161093) (lf 46734412161093)) (node (lf 811059) (lf 972886383914434622) (lf 811059) (lf 811059)) (lf 116557292929076))) (node (node (node (lf 1237127) (lf 7527046284777389129752) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 1026937269984591924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 693631312992616460) (lf 7449747535) (lf 7449747535)) (lf 3440925)) (node (node (lf 5435957261) (lf 8412490002516081475612) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 954865383637680186) (lf 1433647) (lf 1433647)) (node (lf 122610245066955) (lf 891795194960723990) (lf 122610245066955) (lf 122610245066955)) (lf 3490125)) (node (node (lf 819742003801809030) (lf 426024) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416630936) (lf 1053954470104973388) (lf 12416630936) (lf 12416630936)) (node (lf 15504007367) (lf 91264834371622) (lf 15504007367) (lf 15504007367)) (lf 3441021)) (node (node (lf 1302559) (lf 8043681230626878980140) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 972862191034384392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 999907975236288582) (lf 8121147495) (lf 8121147495)) (lf 1053944576715079738)))) (node (node (node (node (lf 155659) (lf 15704580202) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 8634058105779951190060) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 891787497708060680) (lf 1663051) (lf 1663051)) (lf 210014640521278)) (node (node (lf 1269899) (lf 837753101628162072) (lf 1269899) (lf 1269899)) (node (lf 127005875364007) (lf 8412553067204515938358) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933395) (lf 828744804740546580) (lf 5704933395) (lf 5704933395)) (lf 3457325)) (node (node (lf 14161207443) (lf 7527109337371195686940) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 13690912844) (lf 1466419) (lf 1466419)) (node (lf 14966964382) (lf 855785095008075808) (lf 14966964382) (lf 14966964382)) (lf 3318163)) (node (node (lf 119307280490633) (lf 109959216431144) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 1053958869091172436) (lf 4228341815) (lf 4228341815)) (node (lf 13355938164705535475786) (lf 108857020432432) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 900803497418096664))) (node (node (node (lf 1335435) (lf 954875280248963148) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 102260353220660) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 999873890375729160) (lf 129207314768067) (lf 129207314768067)) (lf 3227913)) (node (node (lf 112711552835717) (lf 8412634115505134338072) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 981884780365398070) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531287650685190164) (lf 855785094202769428) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3391803)) (node (node (lf 86321931657363) (lf 8412634117704157593628) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 983126) (lf 1499191) (lf 1499191)) (node (lf 106993846205060452603936802) (lf 828753601907441700) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3441003)) (node (node (lf 102814874558611) (lf 1026915279751774252) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 891789699885613068) (lf 5033730115) (lf 5033730115)) (node (lf 7449960551) (lf 111063023091786) (lf 7449960551) (lf 7449960551)) (lf 327691))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1035937872303685684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386380) (lf 828743704692031500) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3162391)) (node (node (lf 1695883) (lf 918820090991149084) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 900822188109135930) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564360392) (lf 972865490508840982) (lf 14564360392) (lf 14564360392)) (lf 3211591)) (node (node (lf 47832447000599) (lf 981870488727535644) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 981894675970048072) (lf 105015642841239) (lf 105015642841239)) (node (lf 13134604257418382426148) (lf 891803990382477350) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375481)) (node (node (lf 1279039888305635348) (lf 8633913990591875072044) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042021381) (lf 828743704423596040) (lf 55531042021381) (lf 55531042021381)) (node (lf 2023635) (lf 118760007385150) (lf 2023635) (lf 2023635)) (lf 9328836660))) (node (node (node (lf 40134926016521) (lf 8486276976612030644248) (lf 40134926016521) (lf 40134926016521)) (node (lf 125355869642914) (lf 119852807929908) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (lf 3244321)) (node (node (lf 3288604689) (lf 10469408796) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 8412697184591615311930) (lf 7449485359) (lf 7449485359)) (node (lf 122060489244874) (lf 999917874599149590) (lf 122060489244874) (lf 122060489244874)) (lf 3342673)) (node (node (lf 13745439023113) (lf 8053489704) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515672) (lf 8634058123372137234508) (lf 1515672) (lf 1515672)) (node (lf 15503777959) (lf 999917875672891430) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 6375612447) (lf 900814491527741484) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 720650712538939400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974935) (lf 999917878088810570) (lf 974935) (lf 974935)) (lf 13691314252)))) (node (node (node (node (lf 548883) (lf 983051) (lf 548883) (lf 548883)) (node (lf 2214830105) (lf 1035922480349102124) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 101164197117960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195139)) (node (node (lf 42334217707533) (lf 10201251864) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035927981531652230) (lf 112162400469046) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107586627) (lf 693635711844433940) (lf 6107586627) (lf 6107586627)) (lf 3309873)) (node (node (lf 1220629) (lf 837755300651417628) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 128656551526476) (lf 3557187603) (lf 3557187603)) (node (lf 23623090208) (lf 999900283084193824) (lf 23623090208) (lf 23623090208)) (lf 3490145)) (node (node (lf 119309428007049) (lf 112158239719464) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 119854821228630) (lf 4228309023) (lf 4228309023)) (node (lf 129207851638955) (lf 118760007991358) (lf 129207851638955) (lf 129207851638955)) (lf 981868290710913048))) (node (node (node (lf 1597603) (lf 1053958870097805396) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 13690830900) (lf 2886000675) (lf 2886000675)) (node (lf 8634058123378647646346) (lf 118756383260680) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 8412670144302153367576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 981884782378696758) (lf 102815948431523) (lf 102815948431523)) (node (lf 118761551708308) (lf 101165002768404) (lf 118761551708308) (lf 118761551708308)) (lf 3162431)) (node (node (lf 117108525703317) (lf 8043735265026314502172) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578662) (lf 14630715482) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 101166076002340) (lf 15369789603) (lf 15369789603)) (lf 3342701)) (node (node (lf 120407194820755) (lf 100067101294636) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 122060287705182) (lf 7449927727) (lf 7449927727)) (lf 1053936877918584839))) (node (node (node (lf 11074183301) (lf 8412417942723020161048) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 112155958018100) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758972044) (lf 7453151215494289850380) (lf 13758972044) (lf 13758972044)) (lf 3293463)) (node (node (lf 1433759) (lf 774704901304713244) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 8486421110491804434490) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794139) (lf 855785094336987158) (lf 1794139) (lf 1794139)) (lf 3342663)) (node (node (lf 84023517546408279848181766) (lf 1035913684256079900) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505322647) (lf 8634112164368642523208) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789605) (lf 891813892429758502) (lf 15369789605) (lf 15369789605)) (lf 3473785)) (node (node (lf 88521223397525) (lf 116559775957036) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 972858892499451912) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 122052099571780) (lf 1728691) (lf 1728691)) (lf 128649974415367))) (node (node (node (lf 79791760605864921497911300) (lf 900803493190074392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125355869642884) (lf 8053768244) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 891789696731316236) (lf 14966972619) (lf 14966972619)) (lf 3227943)) (node (node (lf 10805715085) (lf 981870486713958428) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1026922977675739194) (lf 4228243495) (lf 4228243495)) (node (lf 999919527894007962) (lf 720660608143589402) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473749)) (node (node (lf 84122774184073) (lf 1026922976333217832) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 1035940072535146572) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892581) (lf 118759605223466) (lf 1892581) (lf 1892581)) (lf 3473791)) (node (node (lf 4228112407) (lf 8412634126500250615852) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 738665111048454152) (lf 1646665) (lf 1646665)) (lf 7986667575) (lf 14228185172)))) (node (node (node (node (lf 1138821) (lf 954873081225707592) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 918834384642424884) (lf 88521223381137) (lf 88521223381137)) (node (lf 113813212455107) (lf 999900281473581064) (lf 113813212455107) (lf 113813212455107)) (lf 3326211)) (node (node (lf 81000833945388945089052676) (lf 10201530392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663433) (lf 125356540198966) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 720657309608706068) (lf 14295916691) (lf 14295916691)) (lf 3473717)) (node (node (lf 46731190542357) (lf 10469687324) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 891800691847757856) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 7969822190145161560200) (lf 128649974693928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 860289795624386718) (lf 126451891093590) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 129207784521898) (lf 12348686404) (lf 129207784521898) (lf 129207784521898)) (lf 85770967089180))) (node (node (node (lf 2483101701) (lf 128651921014870) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 15301640244) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 999873891449683976) (lf 59928820162635) (lf 59928820162635)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 1026904284635775000) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834326425623) (lf 891794095449096212) (lf 47834326425623) (lf 47834326425623)) (lf 3309887)) (node (node (lf 7822122132367603810436) (lf 954848890963263516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 15436021862) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772442819) (lf 101166076264484) (lf 15772442819) (lf 15772442819)) (lf 3342703)) (node (node (lf 8043492070650799079562) (lf 8043600165833586163756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1017928978064261315) (lf 630578719186059272) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 974947) (lf 104458973904958) (lf 974947) (lf 974947)) (lf 425995))) (node (node (node (lf 188423) (lf 10200875032) (lf 188423) (lf 188423)) (node (lf 29139809902597) (lf 1053954470104891444) (lf 29139809902597) (lf 29139809902597)) (node (lf 1695823) (lf 666609718046916620) (lf 1695823) (lf 1695823)) (lf 3244315)) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 11611226276) (lf 8043735281518988918842) (lf 11611226276) (lf 11611226276)) (node (lf 1558297154224275482) (lf 101165136986134) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244363)) (node (node (lf 100615985488019) (lf 11543085096) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 8486457149184428113996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 87971467575444) (lf 126455380754476) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630687883331) (lf 7305586267904576503816) (lf 56630687883331) (lf 56630687883331)) (node (lf 958549) (lf 122053173428292) (lf 958549) (lf 958549)) (lf 12214919222))) (node (node (node (lf 900799099506311300) (lf 1035911484024455192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540153895) (lf 119854821228596) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436448841) (lf 101164465651724) (lf 5436448841) (lf 5436448841)) (lf 3457321)) (node (node (lf 1543675923) (lf 85769960456220) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 116561655005256) (lf 12819226795) (lf 12819226795)) (node (lf 778327) (lf 999900282681540634) (lf 778327) (lf 778327)) (lf 3408215)) (node (node (lf 119307817394327) (lf 13690830888) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911211163) (lf 1053958868151484500) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925227) (lf 891806190077001770) (lf 1925227) (lf 1925227)) (lf 9060401163)) (node (node (lf 10805829783) (lf 8043735273822407524396) (lf 10805829783) (lf 10805829783)) (node (lf 44535120437257) (lf 747672309497905160) (lf 44535120437257) (lf 44535120437257)) (lf 206716307161204) (lf 1138774))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 1053936877918928940) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 765686708812726280) (lf 13490512009) (lf 13490512009)) (lf 7449862207)) (node (node (lf 352267) (lf 102264782405656) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 128650914381876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 891789697402585100) (lf 5839167571) (lf 5839167571)) (lf 3309867)) (node (node (lf 14161191059) (lf 819740902141902876) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 128656283091016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610177917086) (lf 8191093047033168429088) (lf 122610177917086) (lf 122610177917086)) (lf 3440987)) (node (node (lf 101715631349909) (lf 15704342568) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816283967642) (lf 8634103163766457532500) (lf 102816283967642) (lf 102816283967642)) (node (lf 61030076801099) (lf 118760006991920) (lf 61030076801099) (lf 61030076801099)) (lf 837753102634795032))) (node (node (node (lf 1335431) (lf 1053952271081603079) (lf 1335431) (lf 1335431)) (node (lf 88521290481808) (lf 100063611633716) (lf 88521290481808) (lf 88521290481808)) (node (lf 129207314784459) (lf 972881982243979272) (lf 129207314784459) (lf 129207314784459)) (lf 3383707)) (node (node (lf 112711552868493) (lf 7822338305145354944536) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 918834387595395126) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531287650685304900) (lf 747678905225494548) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3424567)) (node (node (lf 83417800140907063963435012) (lf 10469965852) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387172460461703188) (lf 15301640278) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6913024067) (lf 118757993873440) (lf 6913024067) (lf 6913024067)) (lf 3457383)) (node (node (lf 85232590957989897410068490) (lf 954857684640104492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1035953266674679908) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315693613) (lf 118760544862278) (lf 7315693613) (lf 7315693613)) (lf 1053928083772227612))) (node (node (node (lf 2483200005) (lf 6346382606463792283672) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 954873077803057204) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (lf 3293455)) (node (node (lf 1695889) (lf 774704900767809564) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 128655343566906) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104419007622332438) (lf 999917874464931860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195205)) (node (node (lf 1237015) (lf 85769960734748) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 918844283200045128) (lf 135802102669479) (lf 135802102669479)) (node (lf 55531981545509) (lf 118758262554660) (lf 55531981545509) (lf 55531981545509)) (lf 3473779)) (node (node (lf 18143888236557) (lf 7527109346167288709164) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 6051198663690790535176) (lf 55530505183301) (lf 55530505183301)) (node (lf 679987) (lf 972888582937722942) (lf 679987) (lf 679987)) (lf 116557561364532))) (node (node (node (lf 1368199) (lf 7822194189957278826520) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 1035944469373550644) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 7305604284502109274124) (lf 5302214727) (lf 5302214727)) (lf 3490077)) (node (node (lf 2214731785) (lf 8633850931400998748188) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1026922976333447226) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066907) (lf 8191246163922941165590) (lf 122610245066907) (lf 122610245066907)) (lf 3178833)) (node (node (lf 819742003734659206) (lf 112155286732840) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515702) (lf 112158239801420) (lf 1515702) (lf 1515702)) (node (lf 15504007335) (lf 118758396428326) (lf 15504007335) (lf 15504007335)) (lf 3473789)) (node (node (lf 2214846491) (lf 8412616112101741101100) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 828750301493461000) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121147479) (lf 999917877820375110) (lf 8121147479) (lf 8121147479)) (lf 13422878792)))) (node (node (node (node (lf 286731) (lf 15704342539) (lf 286731) (lf 286731)) (node (lf 8191210140627843104918) (lf 981879284820557868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829040083011) (lf 74772159791112) (lf 58829040083011) (lf 58829040083011)) (lf 210014103650366)) (node (node (lf 1400971) (lf 109961363914776) (lf 1400971) (lf 1400971)) (node (lf 819750800901554310) (lf 8633913996089433210934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 972859992816402452) (lf 6107619411) (lf 6107619411)) (lf 3522861)) (node (node (lf 12013756563) (lf 8043618171436002656284) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 119860458373196) (lf 3691421747) (lf 3691421747)) (node (lf 122610177917086) (lf 101165807730720) (lf 122610177917086) (lf 122610177917086)) (lf 3375457)) (node (node (lf 119309428007061) (lf 954875276826345512) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228341807) (lf 1026940568519524438) (lf 4228341807) (lf 4228341807)) (node (lf 13355938164705535475754) (lf 14496170032) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 918817896196046872))) (node (node (node (lf 1597579) (lf 116557292945492) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1026922976333217844) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 891787498379329544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260681)) (node (node (lf 112711552966797) (lf 8486421091800106762264) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218878664867) (lf 1026920777310191670) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311307530389) (lf 101165002522644) (lf 119311307530389) (lf 119311307530389)) (lf 3440955)) (node (node (lf 117108257235091) (lf 8486421093999130017820) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 125358956118106) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 7305658340891777351716) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 120407060603027) (lf 1053936877918650412) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 101166210785318) (lf 5033746499) (lf 5033746499)) (node (lf 7449960527) (lf 118760813297738) (lf 7449960527) (lf 7449960527)) (lf 109960223064104))) (node (node (node (lf 11074084997) (lf 7526974227183351070744) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1053952271081603124) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 7010429357724455305228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3211543)) (node (node (lf 1302663) (lf 954848888546983964) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 7822338323837052616762) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564360344) (lf 8191093041535610290198) (lf 14564360344) (lf 14564360344)) (lf 3227975)) (node (node (lf 84022336846697872777953286) (lf 8634103132980131954716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 981894677983346760) (lf 100617327796375) (lf 100617327796375)) (node (lf 13134604253569890156580) (lf 118758396264486) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408249)) (node (node (lf 1279039888305635340) (lf 837764096744439852) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926090784102505085681668) (lf 666607516205088776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023603) (lf 118760543928388) (lf 2023603) (lf 2023603)) (lf 119856096297012))) (node (node (node (lf 40134926082057) (lf 819738698689445912) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 125351037157428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 720652911562194956) (lf 7449731143) (lf 7449731143)) (lf 3277089)) (node (node (lf 5436088337) (lf 918820090991247388) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8634058113476532584506) (lf 3154468903) (lf 3154468903)) (node (lf 122060489244826) (lf 118757323030550) (lf 122060489244826) (lf 122060489244826)) (lf 3375445)) (node (node (lf 18143619768329) (lf 12214255656) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 981896877006602316) (lf 1531963) (lf 1531963)) (node (lf 127008828350631) (lf 118758396772390) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 972865489569316872) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974903) (lf 118760812691530) (lf 974903) (lf 974903)) (lf 13690830859)))) (node (node (node (node (lf 548899) (lf 1138808) (lf 548899) (lf 548899)) (node (lf 2214830097) (lf 1053936878858616876) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 891813890416492552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227907)) (node (node (lf 42333143932933) (lf 119856968712216) (lf 42333143932933) (lf 42333143932933)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107586579) (lf 828750302298767380) (lf 6107586579) (lf 6107586579)) (lf 3375413)) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 13691191372) (lf 3959873587) (lf 3959873587)) (node (lf 193520355377184) (lf 101165808074784) (lf 193520355377184) (lf 193520355377184)) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 1026937269984591912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732412989545260630046) (lf 1035953265466703958) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772434634) (lf 999903583229689918) (lf 15772434634) (lf 15772434634)) (lf 1035911486239457304))) (node (node (node (lf 7158066364012550996100) (lf 116557293224020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 14227767348) (lf 3422871587) (lf 3422871587)) (node (lf 8634058124478159274122) (lf 999873890375827464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 8486457120597125791768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204227498147) (lf 1053942376416755766) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295908500) (lf 891794094777991188) (lf 14295908500) (lf 14295908500)) (lf 3211583)) (node (node (lf 117108257235077) (lf 8412670146501176623132) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 126459138850916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772475619) (lf 891802890870849572) (lf 15772475619) (lf 15772475619)) (lf 3244399)) (node (node (lf 120409073901723) (lf 7527091331768779194412) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 5682227753418909384712) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 14497022062) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1053936877918584843))) (node (node (node (lf 738671712145571973) (lf 8486204919017992585240) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 55528894275619) (lf 981896874993221684) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758972044) (lf 666609716033650700) (lf 13758972044) (lf 13758972044)) (lf 3326231)) (node (node (lf 1695903) (lf 6715389547731715719196) (lf 1695903) (lf 1695903)) (node (lf 11068532857727317475340) (lf 8633995063081749282874) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909840411) (lf 101165136642070) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 84023517546408279781031942) (lf 1053928082765594652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 1053952272021405768) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369781412) (lf 909828290939273254) (lf 15369781412) (lf 15369781412)) (lf 3506553)) (node (node (lf 88521223397517) (lf 11543429164) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 8191020976244990836744) (lf 47833655337027) (lf 47833655337027)) (node (lf 135255098540210) (lf 7382630468) (lf 135255098540210) (lf 135255098540210)) (lf 128651921014836))) (node (node (node (lf 79791760605869320014209030) (lf 83568655499288) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 1026940568519524404) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 101164465553420) (lf 14966972615) (lf 14966972615)) (lf 3260711)) (node (node (lf 10805715081) (lf 1026906483658752028) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1035930176930496570) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 828752501724708890) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 101715094462613) (lf 1053944574500093992) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414162721943142426) (lf 1053954471044661324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892553) (lf 999900283755282474) (lf 1892553) (lf 1892553)) (lf 3506559)) (node (node (lf 6375596055) (lf 8633995055385167888428) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 972867688592605192) (lf 44535120453701) (lf 44535120453701)) (lf 16577781943) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 109960223178824) (lf 1204357) (lf 1204357)) (node (lf 725166411895472272) (lf 954863182198259764) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416455883) (lf 101164197462024) (lf 120410416455883) (lf 120410416455883)) (lf 3350935)) (node (node (lf 81000834017446539126980612) (lf 7527172385566955733016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 126456051843126) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569923) (lf 972865490374623252) (lf 14698569923) (lf 14698569923)) (lf 3506485)) (node (node (lf 46732801155093) (lf 119857237147676) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 87966299488288) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 1269787) (lf 125352379449384) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 128650914381910) (lf 105015844192430) (lf 105015844192430)) (node (lf 7315742821) (lf 14497022020) (lf 7315742821) (lf 7315742821)) (lf 85771235524636))) (node (node (node (lf 4630585349) (lf 9060679766) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 15435874356) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 5534689831825006821388) (lf 44535388921869) (lf 44535388921869)) (lf 3162383)) (node (node (lf 1187979) (lf 83570937479192) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 12482953274) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232641372183) (lf 972886381095862292) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 954848893111279762) (lf 981870486714236956) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091751) (lf 15704457322) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772442787) (lf 118759605174308) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 8486322023603420708908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734143692867) (lf 630578719991365640) (lf 46734143692867) (lf 46734143692867)) (node (lf 974931) (lf 118760007041086) (lf 974931) (lf 974931)) (lf 1138740))) (node (node (node (lf 319495) (lf 774702702281457688) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 112158239719476) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 675616914483101708) (lf 5436465227) (lf 5436465227)) (lf 3277083)) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 11611226252) (lf 8412670162993851039802) (lf 11611226252) (lf 11611226252)) (node (lf 1558297154224209946) (lf 891795194289618966) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293515)) (node (node (lf 6715326495144419672198) (lf 954857684640038952) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 8634031101774372962380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400242012121219142) (lf 101166210727974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375485)) (node (node (lf 87971467575436) (lf 128654404042796) (lf 87971467575436) (lf 87971467575436)) (node (lf 98530627489893313900199942) (lf 675614716265152520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958517) (lf 972888583474593862) (lf 958517) (lf 958517)) (lf 12482723851))) (node (node (node (lf 900803497552822404) (lf 1053925882802372632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 56628540203047) (lf 1035953265466703924) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448785) (lf 118759604977676) (lf 5436448785) (lf 5436448785)) (lf 3162411)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 13422477384) (lf 12819226791) (lf 12819226791)) (node (lf 778319) (lf 891797393312874522) (lf 778319) (lf 778319)) (lf 3424599)) (node (node (lf 101715094462601) (lf 14227767336) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 8412697198885266473044) (lf 102816351084699) (lf 102816351084699)) (node (lf 61030211084387) (lf 999917875941326890) (lf 61030211084387) (lf 61030211084387)) (lf 9060679691)) (node (node (lf 12819112095) (lf 8412670155297269645356) (lf 12819112095) (lf 12819112095)) (node (lf 1477224663142154308) (lf 7305658325498614562824) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 206716307161204) (lf 14630838362))))))
set_option maxRecDepth 524288 in
private def p27520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1432110c2210a19197e768865e8d7b1c3435e46e18d7e1b8232cc75b0cb13c2607e816b029d3c1e12f8e0c9e0b05640894f0380c6013c03e44d989b23842322c57700f902f632280bc8cbb017c32e4407880e01f2780c48f1c2d3bfe74c809e9ddb036c01581609cbf1b2c314463f817a397c31f461b80b6022430d8eec9dfb38c42b94e2d80b638b220dc3af08353bee27e8b929d3f3a7c05e4e7985de39e236dc75d0db510ce04884329df3016c05e863f0eb618a403a800704e93a8605e8ea102a110de04884369deb07c40428ef49def0cc40094ef582020cc475e4eeb9dd610da779c039013d3bc631686829c5b0a747164eed88be016c1d78eec9ddf016c776c3fb07c138b67168e788c87190c05e4eeb8052036a321c6430c5a01d2324c64901793ba602d816f02a1106e2c5841a9da718b43754ea582de3b4a742c63f017909d613a82829c5b38b418547438ec61d0c2e4467982de039c14e82e90027016c752870d0cf20a0400980071d093a9602d86310caa3a9274fce9f05091aee39c86ba8cbb04040f7808706e20cc40d18edd0ca21972743c019017a3a1c30a4ee782063b920b1c06502c53b96032820b02c11b263a586c88dab1afc36a4e999d3202f2771c05305b63b8611e826a8c83190405e464b8076016c07381c500e6192c0934ec19d820862749c23b1d253b0e02a8ec29dbf061c1b646398c5a18e276ec101029d0aa61b882a89db7123c27c84dc9db3021c1544ed78c020a8433e87549dab1dc4356c7630d593b4e02d80e703d208640a786510cd93b4639c86848c7b1bb435f863c8d0f1a1c386863a9173216443f8a69023a23ea42cc8590236047c49d48599172048c42c45fd8bfa3b3e301874f0ec61d8233ec73f0cf93b36032810302c5188e31186f69c7738ec28a47058ec61c123a8c7530ea1191e32380bc8de31d8c3784ecb8bbe0c441934ec98bda13f43064ec786220c921d3c205074d3b1618b838d06e93a5e07a8e968edb1dbc3b68e628c97192c3ae862a8ce703cc3394ec3847609aa73ac0c3019239d275dc5df06223aea33fc75b0cfd38ce0278e328ceb1d2c33a4ec18cda18b63a5862c9d6f017c14e8eb69d7f05bc10c4ebd80ba02f475081569d770c9412383748d571dbc3554eb981ae0e9a349c5df064a39842fe46378c6e1a4c1834e29809a38a275bc03b00e13ad63ae86369c2317243018e110e813ace313860c9d631764757c6271cc51a063ae86809d3f3a7c33a4ea980be3aa274cc63f0eb618d2339c08b009602c230fc04b009a078230dc6d5017a187c32446138ce619e4309861b0c521b4c74c4ead8c8602f274cce9900e93aae1d580bd07c2190c367c74b0d9d3aa611a82829d4f040474e4ea580e200140a746938eba1a4a751cea101793a7674e80bc8ca31d2c3284ea18ca23a7e3a586429d3b19142b4814e9d3702f4323830986121a5630d86949d3300241f04e978116076c73a464d8eb6193203cc16900f13a5602e803d01ce05bc73bc071017a39dc3144e9385fe019c19f828e9d231ce432f4e8f8d9619aa740ce810ce53a360f7814e9d171d6c3394e8980c601e232dc75d0cb51b2e3ad86ca9d0f1d743204677843202f473b866a8ca7194c39c86769d0b053c0388e838c9a3a063ad86289cff1d743254e1f8122387a73ec61b0cf139ee3b8872b8ec61caa13ac679017a186c323426d84da008413a4e79846a0a02348c305017a1a4473bc75b0c7d39d602880b09ce7019c17f823b051d01fe031807e9ce3178c3058e6f9c0217ea72ac023006a09aa701c5eb0c16189e3b686270ebf1d7c30141c1811a07021d0c5e31c050e7e1d080d5073d1aa606b83a28c4b189435442479caa1aaa122c245048e175a311c6230ead39b610a85149cd7029422d4e698bca17ea733c1a10399399608a81989cc7178c3064e618e9e1a663b186989cbf184c37384829cbb17c41ed84c29cb708341d180d90a1939662f7860c8d471dbc3514e578a261bc43b187109cab1dbc34b4e23864e1a6e3018e230d3537a61ed8de88e8b1d142e446f38ea61bca381c7030ede1982729c70b0e2e1ac2728c76f0e051a9e381876f0e99188631086a7066d393e2e487070ea61d1237dc76f0df539361c1838506420b0a725c6651c931d4c34d4e478bea05342624e4585fa0b02721c2fb0585390621384529c7f17ec71ec5131c771d443a987129c73177424384a69c6f08fc11e83869c6b0e0c1c3808f047a0bf41614e3380c6102403f450987661422718c09108e60ecc21b4e2f820604ea716c6730eb61a42715c0c3018e141a35ac75b0d69088606380d704410fae03483ea9c53018c07b818500f515a639c86528acb15942b485d69c4f033406980369c4b180c38e8e238ea61d92120c23f0482175a710c06908e60faa70fc475086d387610085068a2f13ec28b4e1b8312134a114c0c1019e0892111c2290186088a70cc0d5044914260488473085d087e100821e8a0b142406b85049c2f10442d08e1589b6384e30187031c231dbc3af4e0f84860b02706c5d90bfa1534705c74f0e371d8c38d4e098c061a3439f87669c0f10442704e05820e04440ee4e038bfa182c700c74d1bff1dbc3b645ff8bb2179c2ff4dfd822206f2300c5d90c0137ee2ec85e90bfd37e624d849d006d37de27c8df5891e136a2fdc5d90bf5) (q (ReplayFast.packedGroup 6 0x5527e5c37d1c893f262c78fc787160a941c04fc58b7a18221bdc3a306f63caa700c38d1bf638043064fc3815e078a7e0c2110a293efe28e854c9f7b121c2544fb9890e3ee27ddc5150e2a1dda7dccec909521bcc3b94145820a06ea09fc145003e04fa7dbc2fd07493ed624c84b09f670ecc1f64fb18cd207427d7c71d0e593eb618786a106493eae37b87469f5313ec28a4fa7893212ca7aec59f1eb93e962ec87169f471bc438d854b1f43170c25344e38a06138a7cfc0af08b53e7605781b103c13e6e24c84b69f3313f428a4f978de6129a7cac7350e5216427c9c1b11f23109c2794f8f85720e1a7c6cf7d09513e2e29885969f130e2c1c14f87884e13b27c2c7110a253e0e0d884ee9f0313ec26f4f7f8e9e198c0e84f7d8dee3dee3ab85fa9ef312243838f778de612a27bac139096d3dce29a8533006d3dc624c84ec9edf1d446fd4f6d826a12ca7b5c12303a13da639487349ecf0ddc35586609ecb0ae42cc4f63831e07727b0c2b907013d7e18883769ebb02240438f509eb71d443964f599db63d5e7a987069eab0ddc3578f538ea217ea7a8c51f0b213d3e24484e0874f0bf41be83a68da7017c36986cf1cfa3d36756800f05053d2e04580f501b53d2600f826a8d87158439386c29cbf0f8472f807489cf11dc0fd84e70a0d3d16020805d01c23d143a08f478c9a18d27a2c1cb01353d0e17583969e8314dc2cb4f3f85d6191c35e83968ebb038c22180450eb93cf601f83f907c23cee72f80729e73012c0594f37840604240dd4ec189ce37f275dc1eb1d811dbe0fa8331029d04ae14e876f05de08d402d808700763adc07e86290c561844745867f1cfe39e475482ad0be60cbc19885271d760dd409586af09161cba79ac10503f607540dd4f118a7e3c421a4c33d06920ede1db83b50bad3a0674082829e67101403d4f3180720ff422380730c720272797c44709053cb600f8e889dd301347744f2b9e4a0e8a794c4650c7d1a0e34186511db93c9e1b881f103453c961d28f2386360e1a790c5370b393c7e1d583de869b0d541a685d69e3b11dc1f94f1b87621b0a785c47707e13c26298859c9dff111c04e4653865a0e72143c653050d3bd60a88ef38ad21862778c32d06cd3bbe25f81569dd3062c74446878d0e026a74fc62d00e91dbe07482e7059a1dba74ac3ab07c13a1671285508b931c042e44e2d86de0e723b7c22f007a0aac77880708ed701c47418e8c8ed3013474447678e8e1c542894765820605823b1c40307e11d860b78e8c86c30fd4268435986b2173c1b0475d81063bfa13ac05f04e91d6e02f8e9e8c37119c30d475385d238b2309c0610c251d2e0f48e948e930bc478542a9810e0aa2185c2eb0615106e044841a8e8b0bd477a464b81fe192a3a0c1e91e1119160318644880f01a4203473f83d23ba233cc1e90cf11cf62308eee8e77020c779407580b601d2038c05b00e101ce02d807280ef016c03b454f8bb6153a2a8c5db0aa1068e04281a28503017c140409f8106027a050c08301410aae04382aa834b02140d241a7810a069a1f0c06107c1026e041809a882f022420b43df80c20f7a1f2c06107c90f8e03083e2850f017c143428380be0a0a142c05f0509055e02e815682a301740a8415380ba054a0aac05d02a9053e02e814e882b022420a44198112106204ec08301390ca62ef8328864f177c193432b8bbe0caa256c5dd095912ae2ee84aa8953177425443258bbe0c92156c0870559129e2ee84a68aa7176c2a9454b8bb6152a2a6c5db0a991cbe3a987448dff1d4c37f471d8ea61c7238bc7630e811a2e3b1868a8cc71d8c33146178e96185a36cc75b1d0918463ad86108d831d6c36c46b38d821aca350c6c10d411a3e360868e8cd31b0433447158e2e1c52385c7170e151c0638b87008def1c5c37b46e58e2e1b92333c7170ccd0ec639f83b08e531cfc39747278e7e1c9a371c73f0dc51b5e39f86d68e3f1cfc38f461d8ede1872391c76f0e511afe3b787228b571afc2d5452d8d7e14b239cc6bf0e791bb635f86ec8e1b1c3439d466f8e7219ba30ac75d0c291b1e3ae86c68c071dac30147478ed2180a3a0c7610c051cd63b386028e331d9430145c98e921722361c7470b9118763a085c88b571cd42d5452d8e3214b21d8c6c30761006630e80188c33186400c46178c2e006230ac6150031184630880189d83039c02d8ec09e330dc40f882f1072d39e602f8e789d1b040402e8e8c9e27079c7894f1781e6012c7444ec78bbe3b1a721c08f1c8539160478e44885f024421740b7811602da05ac08b01690a3e033828e886302442184435812210d214bc067052d0a4e03382928523019c148429580ce0a52164c08f05910b0604782c08587023c16142c5811e0b12707c08f1c1d0b1e04782c687db01a41f6415f80ca057a0b3c06502cd01ee031807a8103018c04040b3811602ca058c08b01610586032816080fb018c03e4dfd811a37f20dec08d037906ee04681ba837f02340df43ef80d20fba1f8c06907e138861d98e209e2b14cc1de4ec19d8201c2789c08501fe07140d14f118a7a00da346c73f0d193ade0748eb682cb01940b2430585d603b41824f0b810e07c41b88f0b03453c3e14c830680f3012c079806300f13b760f8805f06623b721f9c06907e53c3632886b89e17197c1564ed18402) (ReplayFast.packedGroup 6 0x17f25ebc06300d230bc60b8bd71862064c5f5851120dd2f5e031806907ea1344618436197ae01a40318361182e2fa660a83f718310d865eb8360979f01a4031877d97d22fb41fb8bea86c32f3c1b0877c981f0fdc6004bbf977e0fdc5de4c0b98160fdc6074bdf80ca018c5ed8bd387ee2f7a5e7c063179e2f4a5ebccb707fa2f5c3be80691b4a41ec65e42d3866219e204fc2d3013d32de0348bd71b321df465b8361831e0d825ebcbd702d2348a5ebc3fb00d241e43be83f907f62f5c0c78cba97af2f5c1fc83fb1a4e12fc3c94d2780ca338a691c3610ef933ae0c984d0997f1a84195477d97ae421c65f877d019e030483b908c8efb421c3be80691bc642042888d228efb019c03283fb1ad633ac6c78d270ef9424673083268efb11b402c81f7097e1df4847c0e9053a0ba436c8ea10c5200140384cbf80d2423c65f83fb1989423e0318bd4a10f01a48438da707f636ca846c06317de144461a508b846a09d2754c2ef1d51422614e8d4c8edb1db4300508780c6306a804c29920a91e1e3c38d1fa0123b2a68ecd1d07f6347a840c0cf018241da830c5c1064d40be3a78699204d08e611c82370c392f5e031902f210241845eb50858da21b3c2b48ead001a0542840d08521020db2842cc6d205e018c60c508198da40bc0318c19205e018c0c79061187141f628f859f0a9941ee0c7836ca05f41f484083f5205e41ea841c2f51ded349e0328ceb019e03040b4816f044e349a840d08107f231b46e9508198da01a46f1507f8d320caa83ecc6d20fa01a465e507d98da0fe465d4e3d9c7a180266bccd702de343a83dc06918da41e66d2906987f23672679c129094a1332636d06920e20ff403490611ba1319e6338cf3039231b2633c1cb038a319a311c6231c7141de0c38226a0eb178c3045073884e165a838d06920df018c0349061186541b6274850aa0d7064c113506987f60fdc06980cf00c61434616502f831e13425f1c3af08292f163a78bc38d320c925dcd02f0c012ede5db8bc5176a071c5e14bb7976e2ee40e48be2976f072c0e28bb6a0b7033c0608169044e416a833d065182d172628e85c89cbf005c0038e5e97a300fc03983d10d8e18aa5e7c069179e0fec1fe8cb6979f01a40318bd107ee2f3a82dc06500c6416a832c3fb07fa366279ec3ab1e793536034806700c62ffc697cd2f053e3532831c29905363042815d02b0649418606980cf0a19417e36383cea0bb018c61c505b991a416c5e6806500c62f660b58bd8a0b70194646806317cd323682d816f02e2323282dcc9702da332a82cc16f1a29415e06780c1044d1e760d881dc8f2f1a6419347818f3a1e02037c06f17cd1e0e3c187970f1a1e4c82c83db20ad4166033806317f6352c14f8d2c9a6b0a7414d8d34a0af01a40318c17053634ea2e4c5f10b923972004c62f0da20fec1ef800900e53d0e0f58f42a0ab0ba413a46138c260a0a829c2c920a30c6c1c1418183020582811c2f705053a7e74f86ea916b012c079807a805f008c014802f006a37e425a487b8ada3ff236fc4170b6e1c3436f485589ae069a0b9c17302c11a2627485088cf703cc03e430380c21574044858b046a0c0c14187390cf50c0e18182ab0d121ce639c85b686070c0c81185b68f4b103427847918e6a1ca42c647098e521c223c2c7850f22215408f89368f23046c09188b48f0b21ec47b811d14c91e063c0879102461e123ced0510f3a047c3d25051823a046c3e24eed80ca3bb2823c5a5208d413e026807ea09b1714194504b8792412628f854aa03716fc2e0901aa08f0f1c2a5504583fe3f72821c58d1cf61822820c42708b1114639a86e308a140fe27d84da9e4302bc16f4dab8122023c7904da39b46307c1fc8daaa043177c810503d97f6354c1fc8d54a07735246ab858b1abd40e608a83289d033a0403a50378bb217f281ac6fb098940ce28e85db1c21318e048808d09e1317e8198c630876317a819c43f0886338a818c4111bed40be3a786991d9540b68048326803b022c00e808f005a09c4170502b8e3e1a72814c30f02360c9a813c30f064d409608a81e0a0471c3432343a18bb20e341d04fb19f62180a810c69b1d8d407e28f854ca03b122425450158122023480a501b89520c9c80cc6a10df1405e045808d03bd405624c84f2a0271cd438f854a9ed33da42c75011891213ec70b46258bd21892310c6210ee5402635090088c4b0cdc2fd86250eb1403e3ab8dfaa01b0c44711473b89f6137231cc03900e618e439d4c69839607146344f779eee1c62805cfab094d40263ac85faa00f0bec1218290932f3a0c0a7498b932e263c1e3898aa00b16f42e184c29c07168c2d68e02a007092412585d6a00337dc27c87050e2214527ffc08705ce191a7fec23b05213fee02f822d0c213fe6102837d03753fde2f5860a9feb080406d4ff39b3e0ff46d94ff1847a0b023b6c76d0e993fbe70585fa9fdb147c2a84feb9fba036c04683869fd310fc21d8c509fcf3b3c6fd4f3b9e760f7a7f2c0f518ad3f8e02a81409fc307bc08081a29da73b4c241409b8c72026a7efc7150e8d3f7604782fd01b53f6e07e810118813f6630a862a9d4301747504fd7846a3b627eac22f059e3b627e9c0f7032201ea7e8c5391f9f17dc2eb4fcd814e0b7a31bc43f05a618dc04f4fb388e63eca751c1e91d46))) (q (q (ReplayFast.packedGroup 6 0x10340dc837f06fa0ad40db8143006e019403388350f8a177c35588310aae172c29787828d57167c40243a185b613ac35585570ba6172c1d0886f1e6e301c06a82fd05f605141b182250af20d9c03e84cd032e320c438812310b6212c4288f31109121c664f8cc50a22331a437c5570a5e092c2e585d3012206e41be81b7028600dc03280670f070d8c112806500c615e41b3905b032e1e0a1d0c52f0496172c2e984eb01221eec01b81b9021206d46038fdd05f60d8c1128105148215e41b3807d032e1334641888110fa21c443785ad07411aae04986ab1fc13d9e25489118b8e0c9a402c51f1f291aae2ee819f054a0244206880512221aac7b349119ece167c4884f5586223d52488cac3122224827b3c925158e244609183111ece0742402c5dd033e0ac40db80db100a24447d890090f5124462cf880c8d571d7c7d886ab0e4616442e2851f06ee24427d8c5dd02463ec2804cecf0c013fb62c885c50a3e0ddc5174fe1854a3f7e2068fd79e9a3dee520859f14793d365218a41147a180428f8f5b0b213ce63a886009e6313f45ac4e0183f6089236fc46b0dbd0c0e173830296b317bc700400981d6002230dc0eb0c351d4e0748752898f167c5ac409f8bce131a021c043013d21560f988549e37167c8254eff81ca3bfa271c48f09c53bde0728f3085530bc4154430b81da0c2a20dc4670835192e0b8864a882b117c20a4be9840e2fa260bc041182d05ce0fe81728e8301743a0467b809619ea760c2071d81383e17d8e0e9b1f363c0594d8d9b1a3adc05a4ebb886610c401a83b91f060b1a75bc02100463a8616180d9086139be2ae86129cbf170c2704e43836213c26f0c1b11b8313bc2ea83869b3302140438f5e9b1f008c0288f9b0869363606280c7058600d42184d8b9c960c9a6c4c26105ad361608a832a9afb06c46144d7b9ca213826b8c23b051d353618d835a9a6f3d5c6fb4d2f84b6169c7df4d238062007c1384d0184760a4a67fcf5b0bf533ce074861299d717541af4cbd9d0601ca65bc17100763aea182c2cd0609184e72f8612990f01540a14b5987963fb24fecb590b5227f2263c487098d320e6468c1a98eb048c7dc409b8072026a639c22d05ea0a02636c0f31e7130be11e826e985312642774c11840e0512607c53b006d14ae2f1852a882b0eb421d84149817090c721409b81be026c0384c07a006175c2ca82c897eb34bc14e8cbc97d311d483643578a7a10942cb434f812201941ab834f048a175c1dd803697cb08241d24bdf85720b722a5c5a50a952f3e1878e10978316947064bbf8bf61d0c3a743338aba408a095c333025601945ef83f907f6338a3c9c3f7186d19b624484a68a5739bc3044361845a4022199c33306c20db228ccfdf0a310e76135855686c304ac295879300c6302c174839d0666064c5e780ed03d205a41b080fd00b22f9461483ab00921dec3368bc1043230bc30a81c30396301c1168bbf196e2fd25e0c64f178219025f2c52b073a0ccc0c98c6d179d2f5e19683a68cdb19b433586510db22f061ec81508f27019c0318c0f17f914ae09583fb07f20d841ce8333032605a4033852b1aca0fe41fd80591b1207a407380fd1d6e0a7417486290c5a1934745873f07b60f647a6452b87f201a468e439d902604ac1ce83fb0a5612fc2608e3e8a570d841ce816d02560fec08a806500c61e4c30081990eae084438a8518873b0e740318bef18da30d21cec12b18220d8407e852b00c630d423080d301a2033c0608059044a070c5e08be9184e2f5c63a832d073a0dbc63980bd1d423a4425f905d1fc238740d88be498e7018c6398c3498eb04ac0318c3506c203f4295846117ae033c06082251782304402c8e9d18e707dc8384c1180ce018c60182e918212f5e0318bd697d3018c06780c1044a2f040338c0300b20bd419881f51d3a2f5e0788c109783020c0428bc103ae2f92295c06306c205ac2958bee975b17342ea83628a5705a482b43338256018c1998be888270fdc60a433382560fec034907885df07dc25f8150825701a45eb812b20ca369213cc1f7029d04ae0958bd707ea01a46758dcf07fa378a095cbd7025601a4690806907fa3472095c12b17ae0d840b883f500d2019c0328c6d1ad233946c68eb71bc603f40b8803b0c5639fc679412b97ae0d840b880e7018201a4032801b0386072c0e2812b19ca321c68081e901620b2c01280cf03760dbc032806919ca019c6b48d8d05de3adc14e8ef70c52370c33f8ff91fae35f2095cbd700d201941fe8cdf17ae0ff403480671ac607a41b080fd038600945eb83fd19fe07140e5817101ce00ec034805904f22eb463a82ef1d6e0a7433c8ef70c5218ac199832f190619347fc873f18e6021c0958c2f0db21244209852b1e3509e65eb836104f2033c01281bd07fa01a427485111ba109e617780cf004a07a40dd836f02e2039c0348d2304f2119422f8de09a47021c0448d7b1b160df414e8ef71b810bbe034802505d20bd41778d851ff235c213cc0c1003602c416581e901fa05c4073803b00d2016436c86411d3a18a434080711d6e348c13c8cb71db235c267fc1c500d233fa693c5e709861c047bd4d23a11201a46a68cbd853634da636c51118d9305e0e58c16996f030400d82db016130be04382350c29305e070809c97db174425b4beb8b46) (ReplayFast.packedGroup 6 0x1aac6038a2f14ee068447b4a31946229ec47d81a11e9d42561648035086d3dbe7ab908089c7138c5be47318bd616b42c987310e520e2c7b74731891214942f585930e5a1cc4397870b061a42547a750a1840604240de4f678bf61d3c34c86f11ecd427e2e28329213b093c2ab509b978a180284cc5df0d561c5c7ca89510e9e425e2de85fa91d737ec4755095833e0e0a849c6f709553de67bc9080a123384c8404deb8a0637aa846c94b129e234c27d825f1a8137ae1ed8dea9b4716b46d150899b4628ca5bcc4fb09fa2de241ac5251f2920c60a288311069421e83f874ea103122481f5071947628dc521902f891240fc7adc5e31ead3bee25384c307ee144a418c41d01ae031c06988309b17232c438c59f0a3e178c7834831856a0244206822508b6024c16d80ad006e20c42ab85750af2172c803867b1df621c48174c75929a31d45ca48719b160e2c438907116463d6c58f507182463ee459690571649362e1918383074204246c5502f86462cfc8378b33033e13ec1c18ff387161db277dcefb148121be2668fd714a229d44378a849faf178c2fd8e710e9e16b43828a711bee29e277dca3b148628fc27d89438b5a14aa438c9271eb6248a418c32305620a94817838307160e947eb85df10e2045441886ab1fe6250c7dc876d09f62e3a438c5df07163bec35588711fe72e2482b8b7e90e321c408984850dde13f43b6894290e30564267878510e13bee1c588319fe620c43b684fb1df540be04982a5033e41c48174d8b86c60d9c4264835828a10dc1dd88351907155c558c2db08b520d615a8145086e008c138840d028a10dc01480330046050c55882e301220ac4053883501b5212e2448dfb0d4e40fa41ac2e3014e024c1528835042241141c1830d1fae177c4258c830bbe1aac6c58949200225026c5c1231b16074a83cc5df0d562cbc8008b26a0a729ec8008a72906b0a94829820f07160e6c1b390790bbe20d44254ff3971a415c5c048359fe620d283dc0f10c7d20d644081231296122441a5079854a3f5a82bc4fb0ed9414e15a82b1054a082482983671fae177c4258c831fe7177c3558ca59242048c4404c83924a2ce4599898709f6048c12f8ca49563415c22d4893890e2ac2428cff3183521360cb84d11906224c428884ca0ef008c1385057828a10dc0cf83bb054a103404982db0aae415c838d06f0bbe1aac38146618cc23dac4a489511eae3d3a330c6650cc21d447288f4f0bf62e82381c921163a1c0c597506f924a2c8459987039f021c0c7b55057854a40be6f49023148105167cf814495eb177c3558af49f1b009c06882c89093035411347a98f523fb2123cf5f048e3b1a3d4c23d05c515fe1d2818706bd05160a284ef0ba212843d4857f08460a94048840d146e2c847c685df10913d6e2d68e70900b0f6c2af457f828a1ea427784a10ba212147ad857f1009164e29285ad0b2515fe21180910afe3e36659904b1fd915fe2ee82a5081a1aac2bf46ef92822e6c09185e31f1915fe2ee8b3b164e248456185e7024613f41888fbd0dde1bdc6ff861d0e8e15fc304480588460a94206902f19662014825c23d0aad40be2ee90238d5628f27ddcfbb1d913fe61e48e389eb705143d486af09de17542e684851eb629027f6c2c901a200da7adcac7124a2cac55584fd024617b41c5838d09522a8437783630df6051c2624ab182462ac265ac54909551ea627784a10baa17442e6848507061ea47ad4ab18bce3e323d4c2b505620a943d44aab924a31d459547a9883e02442118ea30bbe0e2c20687a9006e3fac659839b106a1aac37c8b7b171232d455446f992861be44a08cb512051be60918fb909521be4557494392a231d45cd4835906a2e345be8cb5155520f68178dfa906b20c441a8945196a241241ac1231f7212a455886f98df21a84813483192ae31d45cf481d861e048c8488dfa8f53177c1c5840d02561e9c35587a9106215e440e47a980d2019c3d485e30ae617ec3a7874d0de237fc254860b1d92048c2d689428f5320fc63a87a88f4f20d43d38c7510793f863ba8ec89f2f3b245394f6f8eea182a7adc4ef0baa0e0c15a82b1094217441528a411bd202442118ea30716107c20686ab100a006c06d839b19662a0c5378a23196b3b247b78772996709a42ab48059bd202442068037100a15e43e04cad995a32d43038cb29dab39241934ea3814e116a6f4c5d90bba29aa67fc24f0655331602e8ea2828b051422d4caf8bc616b42928cff0b25325e3a78600980f180c39a86b30e523fb23e0c12b0f812b867ad8e6895b7178c7064a2b86563b1c0918912927b085444c4881995e325c2888cb290b704ac40e478180ca018c0cc878110e121460918870900b1f4c35587d68d5f090c17d82c88ccf008400f82c901aa06ea1d0c10502850dfe7cb872c828b107c21180ad014e05120e7c2b1036e036a0a2c091100a0b6c04984eb033e0a941d0837f1e6e21442ab85d30b9614bc60380d505f605141b1885b164208942bc83671f6601f40cb84cd11020c441bb86af0d621d4433381cf0c0224f20e7c1cf042a224a440cae115962b6c437c5ad1bd1216e5158a6914ce287c2f585ad071a3b1476a860a90a30a9420687c50bbe212e59088498d562c72402c2fd1ff2081401280da8f8b299453487838bb61aaa1bfc2a50122)) (q (ReplayFast.packedGroup 6 0x116c2bc83670cf624064269070909706f479246f98b3e1c5a330c1450c8a10343308a370df22c82381c30f091e384237cc5df16362c7464384fb0b3e0e2c3a383850e16067c26f4661828a1c0c322840d1096198455546ef83f607fc1c24661978a116c049866107161bbc37c8489090e2e3a377c5dd0b3e1d1c3af87170e1637fc3a790811d9231d46fd8aac8cc32f141c2819f0bba19842cf8fb10e8e1c5c385874f1e9e24046fd894c8cc319842df85ed0ddd2aae0a2864515552f1618d839b07012aae5e2838b15552f162068385033e116c049906e909719140a2884b07162f12425c40d07020e1418d819f1482212c2cf85dd0e8e1c2c7a78a3a909729dc541884b14451c0e0a286450e060e141c3832106360e9406c843720ee0b72381c1450c8a067c80681bd06460e041c58703146e2c842ef8c8796362c7459184fb0b3e3aba381c40d028a2f140188aab0bba09c417080930e06167c3a38fb10e163d3c48f4bc58bba28e47bd9052951f17b4759490587021e0610281bc8c8b05143228091084637040dc887f0af2006c1d08229099a1e0243fc87f04ce0b72322c145151e191459085df05ba093c5d58b1c8c8b0514322801b004e09c416e488186ce065a322c091028a107c6e081b7151e06e4275819f0846191443f82dd05be031411f824f190e024c700838107320d9c12085e1110224142ef8bab12a2240c57acaf50c012eae28f859f16a738942a649059f62167c652488186ce2204091890512ae17ec57ac30f17892a3e6f48a8d9ef64024521487f806e02b416f47a98a3e167c3c846459f9a036a2e4c0c3214d0abe85b87a9196a172411282ae8b9303140639094855f0abc3d490b7215a397c54786af1c620a9420685c9213e191443f87830ae617342f085f70bf61d3c34c8a8d15e7045425b4a8d9d960c9c1878a8c951f024412583bb1fd921fe3c18af5145625440d08f5a8c8b10341528783164e17b432285fb0e9e1c146fb8af28c8b38c45a98b3521662e9a2e4c2af216e1ea43578e31081a290432285cd0ba215cc58390a30b9119163d490b714820abc77484d11cbe32d435790ad1c6202442bd887f086e3fb4063824b0c8a15cc2fb816706ce2cfc547819690ff38c41dd8573096e17dc5478b3e8b93177c57c8ba9173e2e945d584fd0622123c2e442af8f5242dc7748e5f196a42b401482a5012210342658ea308b604ec6fc82db055e0e8c43f90bb0bb241e4811487f86da21fc656908d0236226a774c7a9216e32d435790ad005238c404884b10b9a174424d8df90ae610dc15780c707463ba42bd4a8f822a18043a786991d960c9c1878a8e9dd312e42058ee9217142ee3c18b3aa17336546da86071b6d42de7cf8378a10f421c2fd50b5812237e425850b38b5a37aa1bcc7a919060de2858c5d91ea73e5438c85bd1ea5320e15a8091005242b46fc84b7096215e4268812f19050de615a80910f5200a48568df906f1414e38b87711d9121fe47d887f042a414a825c13b096d0de63d482b1209642b415290b1096200a42068783147a0de40198323086e0e0c06b83a5216641e63c19078a16704bc7824379881a0a943c18a3d056a0ac40488ea3006e13441dd841d096e04540c48179031a42bc107839b06f2175c2f08b3b0bf61d3c34c8705064e0c3c5598df7155d41e683c893d927a2482858c7a9167e103485150af81b6029c07c50ad815a116a855c0d70749428e2f185fb0e9e1c14851504b856a1ea40148091201a37e482546a78d4e1382851cb331bee2caa825c7a9201a00a415290a3209542a60fd8225214f06f40638033086d412e825840d0f06067c7adcf5b1675429627e8b8e9eb73d6c59750a3856a024425b81051907320c01b504b833e103459f8b331eb73d6c7c0500d803e008c801c1bd01ae10da3d4c0910932108c277900d0cce02bc0d78f750f513f7e2ec85db15053d567aa8ea28ccf126427786671eab041425b4667893213bc80680910cce067c21182a5081a3fb4125823d2006155c2f08fdf1eaa177c355904b0bbe1aac59d4f55967e3d54563509f8f0628f2825cf551585403620f8091036206e40e7849900363a8c3f3482b825620aa3f3c12b0fcd3e1609588289d4712c425b84cb0275073e75181ce9ea3179c2fe4e618bba1c647ca8e490a36427a72fc03100660b24729c0d9086d32d606a80d72129301e10283a297031c147c24b7f833e3d7a579ccaf16612bb608a83269457177c51545bb8b8e1382014c0290b752b7e15286aa945f167c7a84a2b8d562e820a2cf9f0289252e2e383249293086c06d4831843a05022ddc0d3086d138e1dd8436828b051441884e30b7524ee29285e5177d1ac62ef900c89c7177c152840d180e138c355893b12922b7c49b81a11ebe1ac43858f809293301c271840d054a177c355893b129240bc4a84949824610347bc493b96fe2524576812317722e82271c2a5081a252c5158ae3127606847af86b10e16138a515cc0712960a94492840d024628bc2448af915e6325c2ef86990de21c5c65a8a2a945f06847a78e531ebd252e577894b1702048c5dc8ba48e13398430045bb906205146038a2e8b73397c2dc85bb0b221c242704e5f8ebe3e547288e5e980f301c06c843719070eec6414c07859228c6125904a945f0a9420687c51ef617743af8e511462) (ReplayFast.packedGroup 6 0x397c2ec868f14a6299428f87a90e3216b438e8a67208e15dc5234185830a37840a2858d11de1cb449888e70b5215444a7857512a6255c2f28cad12ad15462d48261079617743a387190dee1c747d085508e5b05140c28de10b1a23bc2ee840d0e5a15d45ae893312aa2e3e2d0898a96bb2d745c3c5a31cbd2d7677488de8e5b05140c28de10b1a2d74474840d12661cb44a84b5d9bc22d725c2c26112030c3c19248ef8bba103447788d511f616844808575131623e2480c8fb081a23bc47b872d879616842ee87470e321aac372871d089e0b3c263458d830a05142c6872d1c162ddc50b85a912012dc665f86028e5b29744d785a9125e2a1a2c6c185028a163439685750bba10347058b710b421cd4394890116fb10a450a4b7193f22dd4508c5a313171cd43948428920302647d8819f1b811cb62c68185028a382c4f0868f1b82067c7d88099162d1a3e2cf89008b1b0514521837f125d15fe01a80231eb510a629285ad0b190dfe2d185a1134909267508eb71b1a302c0488ebb0362077c06c80d70852389c27781e11c9a09242e6814102e615fa0c2c1451d423d4c1bf868f030a1cb44a688f19b462df23e2c5e719591cb6152840d0f062c720c2c1451d423d4c75b8d8d054a25ac2068a5314d223c453281b103be147c51781e10e5a05040c2871d208e06242058a468d1f0dfc0a28ea11ea60a943e285df1316177c152840d0d1d1f162068145054a3a847a9837f0f89262e5018b5f170e25341308f6a8d1f1e0c5ad89ff1202026441a86030e8e2e1434786e505ae113c2bb8259131527de7d6860293eb1aac541494d929a169c2d289f6929b28442d48b709203168c2d089f486ff05147508f531b1a302c152896b081a0dfc48085dd129a255c50b8b77175206c40f085a9079613bc08a8747090a424a4a6cb8b0d563e544a8851b0a4a06c47f68ba692030dfc0a28ea11ea6363460582a5081a24048068b8f129a253a806c1b103c2329608a8968971f103415285dd0d563292480c5dd12d6103448089af14ba23ec2d481b103c21d1c27781150dee121425449018bba2404355851b11ee2e3c0d88fed8ae61734277437f828a3a847a982a5081a0dfc58b8b3f14862cec4f085a10a3e0f2c51782611f5e15427d5c5a91ed7026470482d686ff05147508f53081a0a941bf4ea1806200cc7504f6781321d1c372844e9ea73adc7a980351eb70eec1ce4f53886228c4713437f9c160dfa792c0530165112675783a4828b11240a28b209dd3168472f4145828a112451b8b230bbe2c2c2d090089cc3097c4c44cff8b42167c58846618b42167c52c4449828a198422489250b1329047058b3e889311240a2866119fe249c47685e30bf61d346ff8e6111fe0d9c187858912393abe06280d908620b7c01180b28b1337fc2f185dd090e13f430e90750b1235da730c31b07020e2c764891c9cbf178c6564cff8bba051467f8b171486168409187470dee3ef45964cff99fe382e091896899ff33fc51a4caf8b5a28fa5c5c5a10b3e2dca5aecb5d125d152e2a58e0b0c012d762d0859f12592aae27e8eb08c1713346ad4449828a2aac22482a50aea2c84206860b0bbe2d745b0883517152d762ef840d16ba16847a94b5d881a32bc5ae460b9bd2294c41a8a668893182c2248b3e92d3178c7b347a78246406c8434449828a2aac3058a410cc2249415a8b150f4e067c09185dd0bc617ec2fe874f0cc61bc40e8844909591e9e65a8661012225a4277838b0ba20ee43d38cb3006d182e55581451cbe17741528661081a15d430585a10e6633fc41a895499ff1684497c5dd20111cce0918e608c1715d41528661081a182c4998b750246164c39686f31f7a2d9a305c60b195e24ba305cb13024617942d685930e5a1ccc3948e490cd21dd4305838b12d2067c7b5809319fe0b8a72fcaab028a0a942068e5f0b42177441a857521622a1272fc40d14be32bc700c57514b532d625081b909dd2e3e52c8a81106a29fa488c91109552aae55582a5028a10345c78cb50f062d7c5be85a51b4717b46568b8c996b2d6c5c38b7b0bda16845c48cad8bbe17f241ac5a110692e3e55582a5028a19842068cad129b1e0c2ef8b8f024625345bb83cb0b4a3eac256494da03617ec3a78699122225325c7c5df12ae251449885e7171d32b655581450cc210346568ba91732224c4a74cad8bbe0a946528123164e2c447de85a11f55329649685a12131321e1e58e3898eb178c5c7c5a50bf92ab618d8fd0955710340a282a50f8a0dfe51a8a3d147229041e58a2f090e0dfa4b5c3b308e610c2480c9011f2925a627785d50705253637885df0952129c091894d129e0f2c498494d8e5628bc38b85a1125924062d0878314b121364b4896b0b5a3fda330c1b109de370425083b9056a10c406380d71c4e02a40f081df0266089a0a2c1451bc2191633081450c8a10344a6884d0186035c5e286ef041210dc01980230776050c2ab857906ce3c0c480486f9746368c5a7484d90de253433081450c8a2aac2e9831b064632cc1d281670286031411282df0af20d9c33d884c95570e1c8068dfd037a42a41d08033021210dc06c83a508b60b742bc85550cf6175c1a1884c90df253433086451c622904206838b0aea15e4437494d8cc20514322840d07020e1418d8323201a06f485483a10406)))) (q (q (q (ReplayFast.packedGroup 6 0x171c81f4d8d8b5a10a473d8ff6997f298c4d38a6717d7168c5f54ca58bbe1c5a5f5c4fb16e12f162d18b70977f0e941c04b998122036406b841d006e0e941918380889f0e2c1c24145828a113c2068b1b1646178c69b8b18970f167c570cae108512dc62148e7b10692dae2d3871696bb2e7c6fb8ba492bb098412f895c955738948244a65955a0e941c085cf14630a3c2b947318b4e384a227c44f028a2ccc3988b3e941728c41614731881a40ba343c5a51cbd152e7958384889f0514227854b0aea10342ee86870e6128062d187468d0f1034396868693eb067c15283868e5b40bc5c389d88d0f17742c9908109f640bc3858a850eee20d22c9c9ab142229e22a5c44f0d0e164c2ee8145081a152c2ba85790e5a122484084fb0e161ddc41a8e1716e920d62d685eb0c111cb65d18b6f169e16b41e2847d1bad164e0a2840d205e152c21a83bb0aea155c1278ee90c021d3c3958b6b213616b42c98e71061a3f1a343c44f028a10342a585750af21a1c53e8a5f1262294427d83c51bb91a1e817860114ae29e43a785a10e59191624487d28c0b0c3c5df458987963e8a227c44f028a10342c48687091217748178a010b3e147c3d487830ebe0a9472884db1e9e18140cf86448d0f2cd446e8b871415162634388050b111a1e40285dd201229f2322ca651c2116262ee9090889f16240a2844f0a960dbc206864517160b2c2ee883521221a1c5b746458bc63dbc46e8ee916d1113e0a2844f0a973e7c322444f881a152c5418a5f14fa1224227454b8bc627d428f8f6f14ae0f2c2a549f58bc63dbc53b46ab823e25a2227c59f0796129c37a871f0dc61ca4263844f145e093c04982a505c1162635585888e67067c1c246ab83861ccc32285dd028a10344fa86ab0aea1cc64f085a30ebe3944391842921022e8a355c9f503861ccc3228731028a103409185dd1402167c35587190ebe0a947248e5115560984194830d070e067c7a78b34955742045074a018bba284c5d085a3212127d67058730935b0c6c1c38bc5037924be2d189da8e67051421a80330866035c06c87310386212c1528e0b0246103449787330b423de45b7492f8f0620d62ee8b7320222e82398c1c3028a24bc39886450bba103452c875f1ca2420453e4731838610cc21a803301ae03642ee840d0e622804206875f106a1c8c4d64835886a00cc21980d701b2103442582a513ea20d42ba8a84951b067c532c30d070d24be2ee8145081a24bc2cf875f1ca2420451d4a018f060a94425c1bd109524be0e185dd028a1034497864514b21d7c7288723140215d4214908114f1280653b84891402136a52cc5a3134524be20681c30866036406b843500661cc44974a018a0629ba4d6ca5908523802398c1bd0bba16843308a570aea296c39882a51097212c1c24687879617743d487350d5616c438f86e3098e113c22582631faa0394343495589fa18224a9c2591331157e1ed855e8f2317743c8455f8abe17ea35fc6bf0e99157e3aa87270abd251628e88f78bca38322f9c30f0be61872402c59f0b4626b20c2c5250b5a20120a2c185028a23a65918b2113aa168c471c5e3206d23762cf8e5e8e5b1cac21447018e2a1c0437b85ed12a5061647b8145030a25442bc872d11ba1774206895711d2168c39a8729085215d44aa48dd8bc617ec3ab87150e9a1bec3a786f1195a23742d1892b12a6251246ec5e30bf61d5c38a874d0df61d3c37888dd11c6254e24384fd1df523de0c2872d028a254447e85dd11ed25460d884ef0ba2175447dce350aad23de2f188d517d623ea478c5f706bd1cb60c2872d081a23c42ee8b3f0b461cd439484290aea2cf2478c14513c123ae27e8fba8e5b382c0a285dd13461cb452048c989d6175a3e9c5dd201506160c288f10bba05144648ba912ae06c42778b9f142e17542f684fd0b4e1f4a464c18511e2051420688c911ee23aa477cec914e923ae47e88e904c217745d548c98bba25440d884ef1736284c2ea85ed09fa168c3e9c38307163aca0c2c8f1030a107c0a287d3119232d447788eb11ce169c49748ef929e178c0d885fb09de2e643a685d509fa37fc1c1838b1cc523263e988f1030a051420f88ef119123de6f082a50f0523be2cf892e919332d446488eb8362378427785d507060bf41618021004e20c48228ca503b923262ee872d11c91f4e47881450fa623ec4d78a810362169c2778a730baa0e0c1c58aaa8fa723c40c2841f028a10343e988c90a3e167c2ee87191f2a1d441528de111d523262ee88ee8fa71f4c47b851f0b3e17747ca8bab054a096c6f088c891ef0c6c46a81b11bc20e0c4d482a5071628bc3948fe08fa70c6c65a88f70fa606c46f0838305fa0e6c1618feb004220c605281df10620782478c14511e2254c70581230bba2ea450b82610b4e2dc24a9c145030a23c42ee840d12a6280435582a50b3e37040cf8fb1148f024c22d4a018246177450985a30e321bcc7de8b9a92a7382c47849318b5a2a12478c5dd151923be4d6872d8bc62faa2a8c5a30bbe1c6438e851f04c215320c2c145030a15445018b5f14d216a44784551830a051420685510aea1cb42ef88ef0b461cd43948429163d23be4f78b8f14011cb61bf8a671bd2262a2a8c185028a154205bc053016d1546206855114d6177c5028b890b1b09845d545518d1e) (ReplayFast.packedGroup 6 0x2dd24fbc5df0e323d4c724904c8b7711242c98379086a0ee401a857f171610cc06c82c30776035c718840d006a29942ef8e608b270de452185931f3e16ea4fac4b713db04d426845bb8b2605142ef8379089200a4048840d0b76175424d843701b2035c7b58df913da27d41d28adf070127d62cf849b086e035c24e85d50b9a1214718840d1eaa2df41c589f713ea1e0a5bec38118160d8c6a68161026a060c25c49ed8baa12141bc89ed0aea2cea4f6c44906f238c42068b9b1ca615e41c083870716067c4fb85a3141e285450490b313d927de3af8d7b174116ee2ef840d0b76172459d859f0e321d7c72889f71b4629dc33349f7956a283c13089f68b933ce419085c88b77177c206831b1eb617244378b9b0b3e1c6439a875f0f061ca472882a516fa0e041c382610716067c33385bb174336345d14b9b9742284c5f58ba690df17dc29d85d68b93394c25b845b03b20e1a2c9c14506f2112420685930b3e172485b8389096e04544d685df0e321d7c7248e51173613ec81f8f810b7e067c2278eb28b9310343c182a5071221bc04884b708b6014473a80b1018a17241d28e4c9737409c55a486f881a1e0c152886e94ef098412f896290df26b425b459388920de40a28593216e0e2459d84b7135a045422d80a7215a00a4718840d0aea0d9c16e824f04ce2e6421b803307763a8c03e85f90bae0c3443783290d2e37fc72884fb106a136c2478b9c948f320c0a245938bbe0de4224840d1b162e8450985a30ebe39446fb8b9a86f30de42248593086a0ee40118035005205142068a4714ee42d425b8135170e28fc5dfc57709a129de28f859f086a00cc21980d701b217642068f52948f0de42c98a3d1286178c20685750bf61d3c3958429147d250e2d08a348b2711244a18031006a10dc06c80d70b260ad47cf884a8b2711244a1814506f2291c53b840d0642167c01a843701ae03642ec8e3108b63dbc24285cd0ba22efc2c98e13207d3dbe190840d096e076456f838694ef00d421b80d90bb2024420685e31ede201453b84fb0ebe3acc728838b1f02067c7264bbf8ae63d546058bbe9eab17442e68f549edf0c8420685751ca60e041c58fd69287250c7cf81450892250c1bc90b71df628f40488029215a37e47188575096212dc4d68b9906ce10dc019904b1d46063451f85ad211126b618d89ad020a0e1a4a1c3790892291c79c89429eb700a4048831b1e9a3d6c6fc8f6b8156116a7adc45b03b212da7a6c38707060bf41614f39805215fc7298f3908b610dc18d80ab17313ce62bf8e5308b610dc1c380ab035a389a5b4c0d92155291e1bc84491b16250e40288e28f2f1764523437988920de421a83b9028a250c3cb4a118bc6098484349438b3e33fa3cbc44906f21e5c0a248dd88fa144a3cbc435077212dc08a83bb081a33fc2f185a10bf6421c3a7824f0d321c142ab83271b462da21bcc8dd06f11e062cf90368713175424e83890f020e1a353c5c70ccd0de60a2837908921e5c7cf85d9081a1a9c597892f09f61d7c7588e5107163e0481f819f0b863d341c246a7881a15d4729845b0bb2250c2f186a6928727645088b308f2f247c49084fb0aea250c49147739e721dca353c797090a17541c3819f0d4e17ea729c57f1ca6282a7aac28b0ae51e5e25b811503b217ec1c3874f061a1e5a7a9c84b1e9b0a947ca437986f23bee2cf88e28713175424d849d20060e2267fc5d90e32392425b811520c232b21bcc449028a0de421a83bb07723adc67f4e178b86385a67fccff11c53ade2ab824f1da90de60e18145081a3adc1bc8efb0c021d3c3828663090a2a3681f8b2e8cc71a64331845b096e024c08a8327151a0742795c5d307013bee856802901220b7412782671bf23b5625b81151d77178c8434eb78386362c5564eaf9c7617ea6c5c57f08b610dc06c80c701ae282c058801f1095199e7248af30651112622486671b16290c2ba85df081a2c5c2d08e6193162cf26c5c6671486051424c8d7d09de25ac20f84230cce112465a80911b1620ac43f4d8b881a177c2ba89e114222cf2333c66711c521fe0e7887e948f32b438c85c11da9199e22481451b1615d424c84b7022a35f4277819f0b46199c46d89dd1cd21d3c3318a4703a1199e0a284991afa13bc4b58423196a024433387e710fd362e22488e30b4215d42f185fb16261d346ff883509fa2c322c6c575147d11262248d8b148639842ef858d13c13a8627e8b2c9cc32cec6c5c449155b238c497c59f125d25ae7aa84b70f53014422d444992d611240a28d7d055e290c2ef87a9167525ae2248145093213bc6be82af12d62ab46c58920955b067c16f8093096e04547bf860092d73dec51e85e30a3e0b741278e0c8f530b741278baa8893051424c8cb51afa103422485df12d62e2c59d851f1f2a1c643d482a51c9216b47308b3d155a2a8c25b830f20712ab618d84990bee2ab42eb84310a76031c7508e2692d7112467f8e5e8cc3132c2594449948605146be8fdf093213bc0db8661147a25ac20687a90f0632bc1528eaf08920e042e785d3064228c2330c31b028a35f43308cb50932024420687bb147a2e1c51f85f7155a175c218853b018e00dc6c78e0105c20a947a64ea19b1e0b84700c4991bc3015425b4ddd89f61c1c3b98f811baf398c6e0c19f1f1127de2ef89f69b47)) (q (ReplayFast.packedGroup 6 0x363418d8157094600847a6819f0bc6397c39d8f570e591cee52785a10b4627ca396c4890e75128e49880211e9a067c2f185df0c0240243a7874d0ea227f434c87051bfe13ec6ee84dd0c12171c2c0832512a6280a1cec4fb13b108ae032905b0256065c3c64157863600b46c6882d02ae14d42998c751f0a04ac40c882108221cb20abcd8d063600b4416857512620e742ab8035049e10d4726822b006a0cb428284cd07de128c2f08355068617ec3a786f1213633646d78db51b4e367c2e3831500ba07dc04483ad097e12a40ab81251de520b66c689311ca614d42998c75105a3e1441785a10f89394e6c689310aae39341c58e5f20ae27f2726cee104d60c841c04ba38bbe2e945078e031745388e18785e90669385e2e985351e99384e59085ad163d36366c689510362381c706cb710a19381e064859096e3107c22944a38062128c5b84deb97860e02013c027049a0aec06d496b8bc625aa016c08d005a3d326eaccd91ab6306c6c08d1305a636526c6c5051b19368e0b083589b1f00d4011853307393636498814508a5362e27d8a7a97033b6c27c8b8093eb27d4258493196fa24c26bdc4750a192a1627e84fb14d926b65c98383134b07fc0ee49318af2141467f8575135a26942688931096126962828cff0aea26b409a84b7126312142e885d50936155c71a83ef033e26945438a7d14ea24c45288deb150926962ec86010e9e1c1438b89a506fe35362d48a5c934b26bc4d28e07135533fe0148452996b0e0c1c2808f1785320e046808f0709320605f80c9044e405a63acbc3006e30de0d68f4c97d7283c76d8a0897870c841918036974f023404581e0974317ec5cdc5e90bce2a625ccc5df1c452e4e0ee81e101ea089a4d6c9ad16fb126480a8d7d036213cc23a85910a192dd6208844e96e30c8429a85d696bb13e45c08df695bf01747534a478a4a16b47e48ff6935b26b45238adf08a62bb657685a10b4627e2576ca170b522dda56fcadf148e2cd256fca47135a2b7a399c2a50e652b7e27d85df0aea114c3af8dff167e113c41a841116e9291e4d68a46950304d4539c4cb097129966d88da108863202523c4531cbe29942d085a3148e27ca532ca47149f28342d48b6c948f13ec2f185fb0e9e1d3434c87051bfe18341c588e709ba067c1c185d50ba63ada473c4850b8e239a515c4fd1649284612c832493ef140c83a49ad812200a423a8be90a16164606a820d1c99113e3af8e510e6a1ca427d8f81207e067c2e185bf0b223acc152844e92d70454816495789fa14aa473caed096d21fe0cf84e08eb3177c38c87351c921a3419482d701264092398c11504220772383c259120119962f48cac8cc7046c19545c989fa39b22ddc6ff0e0d0abe3008e0d0e9e17145e141cf8b8240aa0dbc051016100a61bc82af150e0de401482af14ba16ec54085a5036e29ec2ec840d039d16ee1bc8029055e29740db8a7b086a0eec21980c71c6215e42ab8a4f1e061722157c1b700520de415786630bbe10345d48b770b4a16ea331c2af005206dc21a83b906f2051467f8b150b4a2ce2157c1b7005210d41dd8433018e38c41bc81450af2155c78182af174a2ddc5ab85c988fa13ec2c9cdd51bca0fe461b42af886a0eec2ab824f07723b52144c4fb1d6500a61bc80291481073e3af8e511bee29ca014c379167e05140db81cf215a164c144837900520abc25b81150bc62ce42fd90870e9e097c33188d28b273e7c0e7c02906f206dc2ef840d0b26073a2ddc75f1ca22d722c9ce5f16720e262d389de839f285c5ae8731175100a61bc8a41036e05142ba8379005210340e790ad1f3e0a2452384b705ba04544d6824f04ce2e6421b83bb0bf2175c18683290d2e1a8472887590c022d72144c02901220e2415a8df8839f362c7298f3906420e1c1c0838b033e1724242840d039e180459f41cf8e9e1d343828dff09c23b245c941b7836e0de452041b786f205146be81b7196a073c59f85df167231d458a41cf893212dc08a81cf0b260a2459f4593812210c406980c71b1e0b8c1348267006d0a261dd8557049e3aea0e7cb3f0bc6126425b8115210e277c12c8986836f05141bc8d7d196a126427780910846107c43f896b1f0a12dc258845b00a200dc09d818d0312063c0bc8a410642126425b845b012604540cf81b70a76175c2f08289039e0b741c0824f071616ea144c5df0b26074433286690ea2180c2fd88e7175106de0db819f0932255c0e790af05ba0a242fc824092af177c04985931672074433286690ea2180c30088e78b4e285a43fc49912d63e1443f8575096e12c422d811500a200dc09d83210a6a063c0bc85570bae093c76185f906b20e2c52085bb96563b2483f87708b27253c4738a1112ad0a26144839906b1152e27d90a48893283c5c28ab486f311242c98379081a152c53e8a5f0b4213ec5b88a850aea3f7c7808a748a9711241bc8593086a0ee40118035086600a40a2840d0b7627dc85a84b7026a28ac5c5854b054a2efc2ef87831f2a14945d3454b81ae036413882e103b2152a515c1350af213424fbc4490b2610cc2ef84350066035c06c8379081a212c15289f70f062e2c5158b731ea613ec70b49f786f211242c9843301ae10d401980d907760ee47188145081a15d42ab8579049e12dc08a89f70b422dbc5b38b472166) (ReplayFast.packedGroup 6 0x2cea013c24b004e04cc016830d0baa25ac25b402d8266009c016824b0baa29e42468a16826700b42ed8a870aa226ba013c24b0636009c01685e30bb6070c1b781330ee61ccc50687b70f6a280c4e0848909f618142fd85210a461d3c3a686f10e0a37fc33684a90e5a398c1e68119089104ce1258027005a178c18685db03860dbc3ec87d5135e29a42d3813314f6362c24486010e9e1d3437887050e863e8c6ff84a90e5a148429183cd1cc603fc224c1f10c3104ce125802d14d2009c4d785a70fae1f6c2ea81b11f0613cc27b844902662974525860088930c8c4208601042238ea016cefb0892147c2cf824b0636176c33389c3141217d40168703141d199e22480270b3e092c18685d50bb6098433387188ee700b412544498496175422489fd14f9073e0e7854c8eb314e4607472383620e0a2fec5030de512ae2e384dc849712ac12585fd09f6178c39187338bb61542391ca07091e1c8a398c5a709191c8e37985fa8deb1224379c74f0e9a1c146ff8dd709b91a9e3a7874d0eae1bc437d87150de9183e077863e8bfb167c12585ef8bb640222c7c7731d9112ae12584ab0bc6163c5be85fd0956169c72f824a8b1f092c2f184ab0b1e17bc2feca0d0b3e32b22f7c5a70bf9163e12581b107060e2c2c78e5f0b3e277a2c7c5a70362178c2ed8eb309ee282a255c24b0bb612ac5be858e8b2340d43a644ab8496176c255858f935615462d390088957092c0d88383071612ac4d489a711d61cc44db44ab83620e1c15283830716169c2ed87170e6a3ac43b8872909ee3e5c3d28a2e891b176c1308719089f3924579832a8497092c26a802714f2176c22487190ebe394427d8723054a113c0cf8beb09ba098424286a6889f176c38b877107060e2c829860d141217043ac444994f2176c54389b114ea147c50084f9091e1c2c39984da8497009c5be8b34804f02540138b3a84931034229402794f2176c0138249142e283c28f844f0e662822124c0270aa229e42ed86030d420924186831b149e11242ed875f1ca21cb40cf84890a3e3844227858f0bde162c3ac8a268493154453c80270bb61d7c7288249033e1cb459a4249804e29e42ed8387054a1c5c3b8838307163b245ca84fb1d6617043ac88ee804f009c016c5d513f9009e59f81b1070e3d340108383071629e42ed85510e321bcc013824916c213dc08a8fb916ce0f2c75985bf0955009e53c802d145606c41c18387054a3d34010824b18160e2c71a85db106212341cd8027083e13cc72184f708ee183c7aa85ad151e2e72246c02d036212342c8837909e129e62d3859f142d15465358a050aa22e3252bc0f10905293e5438b85156d11262d385db14fa1a6c2244a4b8b121d3a302c5e90c0917f62ed85fc945700c461b4a258156078a510c0911dd504ce0d8842302662f0a397c30f0bea1cba50fc71d0e25183e50d8e7b0c1d1cce3af8e510e2e1dc42f68ec91db613641c5819f061a0e0a391c4fb07020e1c1c5819f1d6616fc26e458f89f6177438b858f0ee23f122c7c4fb0e2e1d7c3b88e510e46183c396858f07161cca3acc2610eb122ee27d84fd1175287627d8a2a93bb16b44ee4a1b8a3e163a505c14509e109260d8824909e127f60d88f8309e6381c6bd4133826602ac0f049b79f7226a24a9c3c90cd925464738742929b40ac80f493182ee05ec0ee48fb88fa2e02347c68f129921162ed8baa898f177471284c6908307740ef8051028120b62f38f588e7704340b146f59f7a13140b585148dcb11d421946459ca213722e1c3c508fa395c3364587891e13e472344ad9af613ca246c3871f6e0e0a228c1931ec502566c684510129122e38b87710c1111460d8895111f61754279857f089711d42184337878a38e215dc11f203902562bc809482af0c3c19b40959b1a02541bf893102ae297c5288a6b14fa0b3c5434157812a3634498815706fe37a422582bb1fce288215dc37f1bd2114415d8fe714350aee24483c5057619b420886f7201e2892228c37f1fce2872225c0951b1a24c40ab837f1bd23b3c6fd8a1e812b055c6c68094859f122420882bb878a11f4253844b0dc61bd204ac9310576177c39d8aed0e8e180c3af86e50dee1c5435087230b0e2d3c55a8ba5108221145078b6f078a11f418787d3095a1144289844b0b86122c2468125012a11a4280832504aa0b3c30b858f0b623ab22c3c5df0ebe37fc3a3870b0e5a161c322895316ad161e2ef8b77154e113c2f784fb061e13642c386088e77397c39d85e3136e20b42d485a1138126de24485df061e17ec3a786990e860c9428d909c905b2a942d189b68c33068c74886188f1b0f1433642bb8bbe0aec3c6900917051e3615d85df1cbe20b215dc2bb0b52168450142bb96be168c4f741579262055c6c682bb1bd21e324a9c41121011e361bf831b0e8e1c5c385874f12a61e3453e49538e5a067c47dce1711f51e3652b8a4b078a39a43e9878d14f10dfe1bf8d4d135d19161e28644857724c45298a6314d210442ba8cbe82af36340ab893112a62bb42ef831b13fa293c7a682bb14152d860ee81e101ea02d2527c7470e161bdc0cf872d16de2d3c1e28e39172927f657685df0e8e1c2c18d83870702067c1c5872d16de2d3c5d183c5094612143e9495395da177c5c1882d971a2dd45b0478d890a128e2978fce82af))) (q (q (ReplayFast.packedGroup 6 0xdb40968376833b02a405782cb0cf6022c1aa8d9f1836344c6d9885100b6039c0ce81d9070e33ec803808503ce36046db883105da1194348419d9a26306c0ce822b196200dc0b88ac7113e2284451843b205d0d5633d808b06da0d9c1aa8115025a00dc42d89690f810d564d5819900ca00da180c0a5058e15442ba84cd06010ca62d6882486030b6c057867b06520c046cf8c1b1a2636cc428819d196205c444f8875114a111472f432985b619ec0ec8329070e180418d83671a02306c4288d811ab60a744c643298e9a37fc3a7869905b6093c08a81d9070e0e14186831b07160ca41b38d01109a0c0e60d8d81053a356a180c36d06ce066418d834107010b1e57080268437177c6f4420f8bbe180c3e986a11d8e25220fcc18306c506ae27e8a38814b2b841638a6103f215d42858303014a114c20f805304d608ec771824f0fce19ec1f681ab09d613341aa820f071613f43818b2c841f19ec1078d951b0e309c6bc8d6106ce0cb43a9420f8cf60d54045820f0c0e0c046db80db04360db21aacdb51de21e92107c08b0c0e0c046db80db06da24c4107424186da42e20d5c23b0cf6022c12084ef03ae06ac06d83010bf20d0c1aa832d099a19e21f6c40d049e13dc524844913c10c0e029826b04763b8c33d81c3016a030c06380f514ba10c41f684cd0a1a13c40cf81d9059e0c0c6e68d931ade34ac6648c3b053a32da167c2cf0eed0c0e30384711a32361c6e28d791ac20c0c6e3450b8aea07e457087e7058e298433d808b0aae14d428580ab08a6107c01b85d1035e13bc2e984cd1cb6143406a820104160a440898dd5025a0db2285c5d10a1613b4277840d141e0b42285c4f7089613cc168c777033e0b3e31382cf167e0a9c56442cf8a56280416842c7859e0b1c1278ae103f215d4124850a8ee71c0c4f08a43167e2cf42ef8e028e0718044e18e708a17142c2e1c70320e10b3e1638ae1049e0b3a163cae103f215d416384e38b861dcc16785e309c61ddc12c90370b5225f2271caa504b20e72163cae10aae02ac0fc853514c215d41634377949e0db2163c2c70b96174c22984e301b2035c713829107461f541b384cd06ee285a570c5310aae3b8c2cc4a6183f2363a4d7c42308a51f862168f8a8f4b30e46bf8d910ea635b2285c9e10fb2112659f8bc5167910d627d8a9a83f31f8429885350f4a02a4057808b03f22b1c01b8f850f8204ac4158ee9103107e63f085550f4a1f8429885350b96174c2ba82dd015e10d4054867b0116401c1648f8d01aa036417282fd006e142c1f684cd0faa11241b381f9135d1f862ab82db0b32099c3d280a9015e15d40458a61049e1f844158037158f12840d78ac7089613ca3f0ca4909ee2b1c25080370f8204ac38487e094c3093c5304ac789da13bc21881af1c4d1e96299855705b6166412780af0aea1e941d983b5158d1e962ba85330aae093c16d859914c2127c3d283bc94c302bc16747a5881a02bc26687a5141e2926300852b13871d3c4e086991d8e270a309c4fd14c229543098a48958f0b3c78584ec859f1dcc2e186010e9e1a647638abd15722b0456382cf157526b64a58131035a044c0ee817d13592ade40f882d10412ad609588310f5d19e666c8c1b1b02356c33c8d12955b263423e8994954b13ec4c14a878bee292c2eb483190622fc469a8d2c94f709647634a6986be04342eb4a5d818a030c1d143779b0234fc1668d7485a31764300852b0e9e27041bb8699064a0b4480447d58faa0d8c1b68109126127764ee852a94970c745254a2f80ce03443334a1793ba36da50acd471b2630ec6828cef007a03a414f876a8eef1ddc4eec9dd13bd1dde2958a1713f228545178aed0a4a17ac3bb9042949f0d9c4d5c159033107e60fc8d949277176449d4831935620c2525c31f006d0c0e0f683028cbb35dc6ae8cdb19fa19746cb4a2f8c1217ac59e4a2b80be423a513cad91d8e297a3bbc7770e2a37fc289847d087a2d2c2ee875e941f13f4506cb0d16522cac59685a115c1282e6ae8c1d1b06336c33c8d14940f2b241c68aa2935f36046d98daf1ab634fc6d38db71b6a118c0788089135d280e6ad8d3f0536306a313c627140214ac5218311159128064e08311138527f655085ad153d189e1bb8b3f14862cf458b85df106a168431343778c0214ac3a786ad06ee270e56385ad158927066578a40936f2be42d68af6889337cc6a28d911bda379c6b68c391be211ac2ae829901d21122167c5a1059d26be2ae836091f728744d7860116122cd458b88fb165926be3a787570e0a1c547c08513160211f458749ab853e0a645fd496b891e140c72e494b9bf200dc09884b292932b9456c83c5159923be10d820e91d702bc22b48419836026c63f45c38fb2170a418cd4b1a6a30223edcabd071a2a5a3ecc4fb16691f5e06380d7044d1f5618f835a8f6f08744a445c3962e2cd459185c316111ed627d8b83169e184c5b747a596122c5c591861388fa184a3b9ca33147628d451b84fb0b851c0e38187098e123b1a381cac1205e2af2333c065019e0e8c1ac4645894213ba30cc36d1b45184e1e28dd28aa314c47b2452399c62f6c1fd8cde8a430984157448d836213ca224c3fb0c250f360a68cd8812b1a844a5402d8c8a1d7a013c095004e2ce401680951559092e59381338bb23d42016c027012a) (ReplayFast.packedGroup 6 0x13403d463b82463b2a309ce671c963b2a2fcc11b2059170e27d8e5888b31664707857288a3022c048845886133ecc22943038686175a05ac0f30169090658285ad160d083e32d862a828b2f0c0a241c18b4204ca052c499093a070204dc7e7041e0294171826701360acc134824085770a441ac42b3974e04d464041459bf226b401b409b8aea029422d809b041e02940a282e304ce0acc16f82bb0592031442442bb81360514052820f05c61f9c13482b30fae32041338f8b05761f8401b8ed10c4d0aee159842f00663f8c0f0817783f607020a2c09b041e0b2c05281c30aa20b8c134826700fe0b7c8038145036207847f18033158d05160a281768567078c0ef81051fc505de269836d08a2134c1b686010e9e1bc46d78c7f0606367c221884112ce264415d898e8137029422d830902d2083c16580a503860b7c1719007047a05dc26685c30136029410784cd011e20ac1598c071f1618ec30985f88c7711d45f487b703bd0c26052845b0611170e0e181e103be1bbc714830310810dde2828cfe86130294107817705c6099c0b481c306120b7c04dc4cd0596401c16480c501aa036417e8f030a1a026a184c4cd014a083c0bb82e30aaa099c134824f05961664047900706ee31fc6ad83091b010dde7c5840d0dde170c3f081af0fce00da0bbc20f05960294266817718fe0b7c6c090071ab60c2617480e3038636cc6cf80451dfe0c2431d4177814a083c37782cb02d2154426682e304d2099c04681b1028a141416f837d200e0ac41b3831b03861554372867902ee0fc40638f030137026c1bb85f90c0e32146e48ef7184d026e6c98c3b1ade322c14e809a82ef0ef423c85cd0f6e0d8c0bb81e28dcb018c0958f8506ee1c0c410841110311a4629a8556828b1b940a24679806e06b465a465d825a3c12322c4fd0ecd18de6468be717b22f32309cb2316120f1458b44e384ba3b1a1bdc49b096d083e2ba820e85a316a42d18ad6841f029422d837b004e0b441bd820f03f2184c2ec84e28c270e744ee44e3a01210c62d485a316290b465218ac913c22c5c16885df1d8e16a434d437b814a116c2988557041e02942cc8f8b1dc2103409c8e010cb90b1e046808f070d083e2ba820f058e0dec0528459081a27845918b3f167a168c29285ad0f210b4652182591311083e21882c706f62bb410d87191c9215d401384e305a212142e88557049e2c8c513820f0fa60f1452842d1804e13b427984f705a110c6218837b814a116c1bd45f98c8a36fa28cc3f917a10dee298837b06aa0154770859886f70dec298821b058e02941aa824f03c2078c0cf82110b320a942fc8613159a2b642d4847d0a31184e1238a428bf3273c12389b086f714c416380a50b323e2c15f857f06f619e42ab437b811e20ac0e181e103c62fa40d681b1006e10bc3eb81690aae013c266837a859f08341c142c78d2215d42fc82c7004e138c05282cf03be07842788e1b1c523b7c27b8e5b1b6e306c63f8db31b0236bc6ca8a4905f200f4074829f0c6d0b3e300874f0d32009c0cf82cf09ee13b426685d1213a184a381cdef0c0e371a2fcc2c70863009c2718575014a15fc21880270896036406b83a3099a42e42fc86ef83be3b7c0f045f9833e13ac01382cf09fa17e2163c2c70d23029422d42c7858e3e2a33cc0551dc10b1e33c82c70c021d3c34c8531014a070c2cc8557049e3b84027823d00aa078c0f081fb17d206c416080c5044e05a426683770c2713f43098ec7157d19e6206842b0a6202942ab850b00aa19760f0819f11f519166ec86071bb5189e0d78644886315fc21845f989da103450644e38aea138a299c20302c1142e770826a88a331fc6d98d9f10a2111c5a34449840604240af43ed80623d221bdc7b506ef322461c8dd91dee37c21aac5310aad08ae1158c9f17aa05bc647430181fa0542163c57f085d08ae1158be102e23332115c16b02da2fba0cec3b9085d02960ce80a5058e02a4045822b1dc6099c4fa85d5093237e41c3812b1056067c55b419d814a08ac0ce85d513e908ae33d808b0aae17442998535096e04d409c813106da00dc0338ab4833b02940458053033a099c0fc822b03b212dc24e8df9019e0702135c5310b3108ae052819d03f2099c029808b04560e7c13584d1026a114425b8a2f1bf109ae25887e71bf108ae7718053045509066fc89f48457022c282822b09a204d425b8df900ce09020cecee300a6029413580310a6a08ec0fc819d0b320c020cec67b03ae07640e084b70972081410185cd09a206740cb4301814a093c180838b0aea1dca194ca1d0ed90c06029826b03f208ec77182418386141411584d102d204d422881dd02fa287432e422b897204d412041f9893227d20cec1f906cd0296052819d099a0b1c0eb81db059615d433d822b1b3e306c6d988511b0236dc67d805b007e03ac23282ed010a0c042ab8d3f0ba60a7c1c18691131a0e2c280876c8603076c65881d719f603fc042805b0152022c13382db070e0e143778d7506460c6c1bd8b931ce603440b48d5b006e01cc11a83a91fb108ae2a880a90cf6022c1b68367126205a4196831b070e0b6c15a8557142a17442998113006e3e140958328833b029416385510aea0c042ab85d30a6614d426680a90cf6022c0ce882b006e06b41c3900704562144418898c8457)) (q (ReplayFast.packedGroup 6 0x24e408f88f89387217410a88ca935b25944ae898485af16a416b49918b4a278a4c6c1950101032e06580c9011a0e94641479782361e5a4b6c08b011e0b824b4cd0d02de33524b1c48f09b91e8663387a0811b023c0468f2292930244047859c819b024404684f1019a0324286493184be3aea47dc485096d23262d08716914700cc24f870f89e61c3c276488183720ad46f541b9806e06e465a4875811e024478445358a6a099c2ab484d862a045c193423789d238720e7c5a5039d054e07e8152845b08b411b832490871714192430183ea0c0241fc0eb0e0520de01484ec9067167c555482f84be1c22415c35b06be0824534816090530ad41c3482588ea3d02167c207059d208602d882090470c4c193482180ba01845ee45218bc6169c290481f89f641d205ac04b016920667f78f1a86e70e3418b8372902723241c3480d8a6e1662404c105020e13ba3ffc42307791fe6562838d153d1fb62378e6e8fcf037c03a47dd83d603bc32447cb8bba1c5a3ddc7bb0392071463547bb98ca072c67847a18f42314a3d7cc91038e32623d0cc9b038e324a3ccc99f12da09844b1479584b2096c5414787807a01ca3bfc0310275054608081508ef704040d247758ace175a387c20703751a9e10581648ccf07f4113464384860bec1474623972607f40ee4533821214ca310c04d1c5d01ee0b281630186007c03d427588e60ecc1f940178022005c13a460988e21194289460580ba017c19c42af822a2ee20e7c2af0b7a073a297c4f90a290da62ef860485a7117c24142878bca16b430442398e4e1dd2114c42d09d908663118600841f0ba4679412b975216945bb40d3857a0ac401340d180b6190a067c03b01fe071407381a5041e01ca033c467075e0f7a032c1f71ddd018e60b8f470e81016676590191f79006e3dd82190036204c3fc806300b217fc095822880b3086440987f906da0162031c0d10432006c40987f900b20db402c80d3019e14340b4818f032604ac033806500c613f4295828719a6342c602823919550a1e03480650aba21346928ce7198208e60738741007632f2114c4fd0bce01a403386a704521ebc41285730a6e14bc28d88291046167c7834229899615dc41940d1865a086440987f906ce016606980cf0a1a01643ee85ff0e9a37fc03384fd04523b2202cc0d100ce019402c8666830f14dc7b241418b4a40da060c5ed0c423b2202cc31b06bd006e00d80d3019e1434034806700ca01642ec85e30c021d346ff80c109fa3b2482e8de71ada33b4663887505ea12f441c80fd03ea05b40a78239050d0306095881f00d2018c20540598036034c067850d107e01a4033806500c6016427e85ed20ba379c6b68ced198e2ecc3bf803b097a05b407e87990332084406088371f4e210c28a87110e1e1c146ff82391bee3b6c76483af1de63b72060c4bd0bda13f428a87110e1e1bc46ff82391c723b241d58ef30edd006e08a80d3019e14340338065004a006c060814106d213f482e8d6d19da36d40c38d290ef60b4c6c8477b89fa1db47dc883686d3030408a87cb105e25a441f40c181821fe2114c8211ab90306114881901a6033c28688130f7641742f68115019e01a40338065004a006c6f38d6d19da12f441580c1038604ec0de81691a063a3432a8e7d0eda421c14d8c72818317b40338d6d00ca33b40348de7097a20ac3dd8115019e009400d80c1027606f40b48d0303de0404746864f0cb6347c0d140c18bda019c6b6806519da01a46f384bd1056417409a80c102de039c0f487950bda1db417a87e68183033c06082271a5108a606980cf0a1a08a43fc87bb0432204c82e85ed093213bc08a80cf00d2019c03280250036379c6b68ced097a20ac1b481c3027606ec0b4836f205a1db418a82f503ea1dbc786839686d3019c24c84ef019e019401283691eda06ec3d0831b1fe60d8a1b4c06519da0454012801b02763e0c0ea8d2902de1e1a10cc813043208a627e87f884330da40b485e10b9601642fd874f0e9a1d5c34c86ad0e0a37fc38a87f904520cb42fb87bb0ef6202441a876d0a56203417c85b30b32165c152840d1bee1ffc21387ed0a26145423f81eb017a19bc35d8219072e1fd676581c51ebd1f9e2fd87570e2a1d3437d874f0e0a123c4168df70a261314042845f15bd1e2607e8493098908a63fc83690bc2173403280630f761f743f3830f0f121fd42658f6d0452399481647898bf61d3c378806500c63ef47578115042222021b4c7890182033c11380d300ca018c28688a306d2229666d90591839228e0678067004a1db41c58618914310342cb487580ce01946b6833119d91a9e243874f0e9a1d5c35386f11bfe1bec38a87011f7a38e473190750986144c28a8123075607ac23780ef04323a3c1f0485b83423b6a426c06900c630cc2ae8c3c9093048c8134661826a1982420c31106e920e62ae852a90571db419885918b2217fa410c0650662336a40cc4fd09f620e23f0c4cb1f691f5e188861c8fab1a6418888e70c391f0618d8f608f23167c38d872b1f7e1e4412782a505b91ed65f685568f4b3d9415c8f2a8f23167c50d404381c6010a3bbc5df1fbd05ce08181728ee7177c5e7476780ba3a723a9c1eb1e7d1cfe02e90848e070ff401f8072801305bc00483fb0ad21cfc00a80051e751bbe2ed8b6a8dcb) (ReplayFast.packedGroup 6 0x69c26a8e1f17a915be04282f501f61a143408e910c82069c237846b09aa314c7188c548a1f0e0c16443e396520f8a231c56f0ae2175a17ac2f518b9117e018829085eb0bd41728031051e0be46278aed05e90f8e018828e860b143c62d42f5988e0ba4625417b83ee07cc0f68c3f1882310c084801502f6058213fc03504f70fbc105c40318b1080e23282f91d5907fe00a83a483cb0fdc755401587c6005462b806d87fa314200acc5700fa0054623806d08c6316c105820d040e080461f8c4f1882310c19881e5176a05bc3b085690c5e058a0f2cc5700da117c62a830518a631642028e2080db0f8c0368c4318ae01f400a8c4703ca0214001800d1882080c1028c3f189e05bc65e876e83cb317462b807d002a311c02f81e50e960bdc756862d02c71c0c628406d98ae01f40368015188e07945a781fb03fe2ed46208c4f010a0bd477c8155853a312a03ec0eb01de01f2036c559060a314c0368bb5171a0c1462980d707e101b62ac830518a6315c00a8c4700be0794036873f1f6631540448fe90c7d01b600a8c4705ea09fc13d8c4f02aa058c036473f98b20c142018c5288e30fdc78f430598ae0c1461f81fd1886082c5be430598ae118400a8c4703ca31641828c4301de11c425f8c5b041a081c6278c411fb60bd419880850ece05a40b78bb50812030c040447198ae0c14621846101de00241f1cbb518b2030c204898d18990c1662b8461002a311c5a781fb040207fc5da8c4118b6313c07584bf0e8908262388c5c82c73a0c03b415583fe0824621816f187d03a607680e900fb310c5a78bb480db07fc104820518862f6461f401580fa00545da8b2900d9005603e80d5002a05a40b18c4c802b2e0c03e81fd1886039c1048c4f002a035403886310d2a0554147864304763124622830518950556594807d80fa030c39f806d18ba30fc06180d50ec6314c1f1855902a91d8e06a8b7505e715b4148407d987e01f462181ff189e080462d81958c0e317203ecc5d176a05bc5f2807d007a2f14622407d82de00540ca80e703ca01f4038800d132d01f63a5805b002a079407381950ed639dc62082f9040a313a036c0c301aa01f41474015818603540368c3f05e600543b1828f00422924744476380da2e02179c06d187e030c06a81690ec62ed4744802116520a3a036c06d05e62ed43b1801480db030c06a828f004201b40b48e89176a1d8e3a58c5c80db03541478021018601b400a42f385e61564061856d18ba314c1f1873f82d22ecc04043e398a20cb45a78c4318ae11bc1d580ef07ee1cfc1f08c4f0da2081410685691fb6019462d42f3818603540aac29100fb0084036cbb300f9005606a8bb5002a3ff45ed401598ba005461f820904162f3200acc5d0ada314c2378bb502aa005462d820100d905561b38c4c80db2f84621401598a612fc62e855903ca0cb40aa86570daa0f8c1f2806d002200543b382f905e62bcc627474b98b21d2c0b480d502de30fc626876302c6311a3b1c0d702d22f940b78c3f17d6314c07381e500b6082462782f9040631040428ead0d9e1d8c26883f514d20f825f5c40309a11d8e2ac855d0ec6314a0b1c34502c52f962328c56979b316c3038c4e8e97310c0ff8c4f04022f521f1c4bf07c50656196864318920bcc04380d5051e08ec6228021052a030c6268195176a1d2c2378bcc97c32ed45e28bdb988a0a7c625473f83ca0be4237873f097e316c1038c411fb602143b3473f8e7e3314043801118920f942ac9006978b2ed407380d510f63ff4629855918ba11bc5e24bd98ec231025eac60718b52f46321808718912f3e196828e979b15b46294af395e631225e2cf3d18a10656744819518b1058e147803102c52ece2048c589757036406a8607175519ae36c866b0c8e1af419683451e863c6461f836f188205bc3b388d501f62e121a8c1e903d630fc1a88c4e859b0b9c16683069757143462d4ba598aa09d46294ba382d205bc0afc15f187d2e7617382cd1c5a3b625cac20d0a192e4e6268e9318892e362028c58970b070c0dd417b82f63132552cfe508c2118c6298aa518b52e0e01f8c50970331341a28c3e96fb144462d40f198960a7c07882ed200e0c1c1668c4896eb008401a8c59080a2dae1f580c700f92d5e0758074969f31640c88b4b86da3132566c2cd1e1d1cde5668c47047603c439b86cf0e1a11bc0308af70ab2401c7fe8c4905fe3ffc62781f5187e0a4c594c34518992bde534873c95e7190c576c33f18992b96043908a95c30a6456fcc4518ae2b3655b8bb5189a28bc62c4ac798b206546264ab781e20bdc14e83fb0fd92ad62308c569557000c0078e80954b080423b850c95072fa462081f103de313c61f82ff06a22f92534c3ab18a129860b28a51989a293e0c18c58949305fc6264a2f832a38ca513ca2718560fec6e94a2787ee0fe461a486b90d6286e2d488ac942f169443249a7953a0e3456148e1936a0e344e248d581ce3afa42fcb23124e048c5214847908e217c470811f11a9217e08d811d134d211e43388470246217a50accd71829283e7f48cba941b2834661844318ad2836223843b18a928060758e9f05a527762308f2e8c7303f43b340df81be18e24e7c3ad08760b4c2c586e90db6105a49cc16906d90b4e21d82d28c7b18f424148f9870e08141c0485790ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54528816082230cb4008801502d205240af40f182fa058205ccc5700ea311c0ff8bb5189601f655b8c5c80eb312c07481ff176a016c07882e505f60bfc62e8c49189e021c62b846500fa314c1fd8075188a1cdc05c85590b6e181c2c58c5b18aa2a0c0f28c50817307fc5da8c4b01d203c417d8c4905fe313c62b807d18a60fec03a8c45002a34040888c43189a41ac62c407d80fa315c07882fb1892317462580e903fe2ed42b68c511f66091462a407d8416314c62881ff176a312c62680e901e2317417d8c4905fe313c1fa8075188a315c23280d900b60f541d5840b017234040888345188630fc03e86cf07be12fc7688c5a817307fc5da805b002200542ac873d01721b3c03e8c3e80eb00f414f80750c621a5416640f198ae312c0ff8bb5002a0654629846101e215642b5856718ba0bb41568297053e311462687371d2635c41a285b7189e0cec61f857d0c0e175c0fa8c5b0c36315423a84e514410a5e0ff8bb517060a5a156c1ff176a18a43658af681e306546298c4b03fe2ed47fe8c45007a0a7c14b86310d2a03c462e41958ada065214bc3fb16ad09fe1fe8a0084f72e8c621424588d60ff44e74237848a0a420d3c1a70375082623083f71d2907fe5638b4a832b09fc179407d80fa0bfc17d8c4f189231740fa8087040505fe62c84031e15044662582f1010e04441a880e7065a016c00a8c4d068a19ac61f817f170601cc0ca8c5082ff18a40bf86b5034f0dbc7a1419587ea0fe41048c5318b615b4785417f80220054314862f0d6a19bc78c88d5170a3102088c16f170102e60c18160804b0b8c7e540118172314c0d38c41002211b42338c5b17d23152008c2ad0172314c0bf8c3f0222311c00881e918862d3c5da8c5d18ae2adc62540118222311c05c8c53004a313c00882fd1896312462e8087046a1574570905480230044196802503fe313a012c17f187e04446238331002331740ca8111188e02e462982f50aba143c0088c5b034e3104012802b002a022462a847509d238ac06d41958022316c0d38c41002a03640ca808920da31520cacc4b0222311c0bf8c3f00ba0bd4756867518ba02e462982f50aba2b8414241118022316c08882fb1892317404382f5189603a40bf8c3f00ba0bfc62781f50c921b840ca80d9002a141a0cac1a7188202e462984d509d2106c62a4111834e31040888033003e00940158031051e0a442b38a86802f11d411b40118062005c623819505fe2f3c00b8c47032a0bfc0bf8c3f03ee02e462984bf034e3104088810f05ea03ec01880650cae1b541568ebd010e02240088c4918aa0f941be85590d5e0a5c2ca83530bad07c62ac8290832b0654627401798963174074817f187e07dc05c8c53097e0bd42ae8ae10da6005c1f241a798ba069c623817f187e07bc04280b918a611bc1998c4a834f0ab40d3830500620c2c17d82ff1892313c62581f104f50c2e0d3845e860b02e455a8c52834f00c40d382ff15da0a3a0d3c2ad1896313c62e8567034e02e4629846f175600c413d8c49060a0dbc16082cb0172314c237817f187e07bc042805d05ea3a6a182c17f187e02140f780fb05ea1d9c0b4805d0c82196c3a981a31886070c111427b82fe30fc04281ef01f60bd43b3816900ba190432d8f2706e2070c3a982231885069e05c8c5318ba11bc0bf8c3f03de021402e82f501f600cc0188015065a312c074828f0c86190406c8c490cb60dc40d384d50b3210dc62a8855060902e622e8bb504f615641b0832d02fe30fc17a803308e6311c1988c4f0ade02e40fb81ef0292316c6208477074e31246258235053a0a0c7458629061515be0bf8c3f06c211cc6238331189e11745da840704f6156419682f5002a0e9417e8c4b189203a414e8ae488e715b413d445d971a00cc00f8b6a880f315c2328c5c87d300fc03e8a010906315421c868884f700cc13d436182fe30fc02e82f500660d8422e847708e6316c62a8c5703ee022403e86490dda0fa41f783f505a631421f4c36108ee316c0bf8c3f08ba07dc62b807d01f60bd42398c55011231643b3816907d213421b0c03304160faa0f8c32d052505fe62e8c4b02fe311c018810b021a31341a282930ad61dd20bfc17f018a007c0f8829d15c22ed42038c52866703a42ae836115bd0c2e03b83f507d507c65f2805f01d207c40bf810918820214086810b05ea00cc32386951cfa0ccc627856f176a2d3c1858c428adf07c40848c41010a0bd40bf80d9006600542b78c530aba1d6c1968a608adf0fcc1f5855907ea3be2199c0d905fa312411a83330ade314a0f8c17f01b20424620810d021600cc0f381f11886313c5a782ff18ba2ed46258c470ade314c55b8c568adf15941f9434198aa156413a417f82fe313c00a83a5068231321f1c4ef086d05fe0bf82ad80fa315a0bfcc5d02fe2f5415680331e3a314c62683e3149e1a9a1f1c3e3188e15740848c41010a0bd40f8832d0a1f1d6c5708c4a855b11bc2358ba482ff317400a8559055a17dc0b2817f18ba181c62d8825002a14320bfc109188207c41c583e3188e017c08582f50062143c624823506e215bc1548c4d059605fc5da8be515ca0a6c1f68c44855b31740848c4103e20e2c1f18c4700be0214086810b05ea03ec01980310bae14dc2878c49046a0dc42b782ad0b1631545f280bd1d22) (ReplayFast.packedGroup 6 0x167c4bb446d9c162a5a231ca411226048c571445f8a923aea06fcded1be2322461c843f01bd043e08781be88bb0e34764441b891e13e42614407825e04dc01b43f38b4a1622155c5eb0555033e0f380ce87d317b44aa43df8846228a1eac46514ad0ede2338be2871311842384007831a001a078c1fd01e105d60ba8620807300e43f3415583b605521bcc59f12990dd62d284c681db03b43a943738bbe1cba1b2c5a71b110d8618e886e86a715f41bc40a38146116a1a8c3b5096d0d2e27e8b4c868b17642ef8a7c82a307bc0a8434180ba07d4323433f89d2387a199c5cd19d501d651380751b9d0cc68338da48617172c2e98148860f04e40988758852b0bfc14a43058bb21c6481b871d0b7a411a17dc8dd0e221c4c38d8751212e411a060c14d01810bd671d85fe8443080411040c1871a0c5c060424d85160932179c1a1005901d603a8de285e31bc47de42d99cd21d3c3ea874c859b25a460942c39a2e33740b78c1e855b167c1c442ab8a4a16b42b042a983da07ac3b642978132382416c428f8b521c5a142c57901350a0e15f824c8503119483d427f86ba0d7c17f823684f73424668816f17f509162ee8f768477097c1044235862e1d0a105c461090508262ef87350c061c7c35081f083ff169c130871b0d3207c6421854c83cb3c442ce400988c20022067c171019d077e23d84ff1c79003e298801106aa410411e805305b6003a0d3c5f1200a158a0cec7710d5a1c142558374832b317c670417f90ae05fc08e812310f905fe45b811b14cd05ee0ef805103b9059e02a805303c1058e11a86830551057e08281bc82ab03d4059c051016505261db83ee823f14fc008407f809e01fa088c2b905c103e6188869281d316942cf8b6c81a300cc011813a817702ec49a811b14c502ee08e811f11e902e604884751fe901f627e8b9080ef17342ea835c80eb289c1fe8c3080e314cc1ae406d8b523d9a034c48f0bf901361b98ec50556197c0d240259f0612341678d7a802b0ae42ce401386860e92008c4270b39003e05880c51c820b0a006cdf9096d001e0268f32800b10847a040038006312c1768c5c800701a40018aa503fe03e403440038022001c623800315da07fc5da8e7317b5000e0038c470022000c0b48c4d067e0d92001c149187e000c0af800300ea18c434a86290d96052461f81ef188200440038c47189600141a5800d18a6003c62280131892090c012401380d20374166400f80d23f94062823b18a207c4104400d829230fc0fb8c5b03de31040bf84e708c50016034800300ea18a433f8149187e07bc6208011000e311c62580c5002a0e9c6248b93045e2e72001c011000e311c0018149187e01a406e81ff176a016c73b8005007a1d9c622832d01d1000e0a48c3f00d2037406281ff176a005404380850176000c0068c49188201c41be86290c9a194c0a740078172052461f806903fe2ed4003816f18863f9400786290415003e00881ff176a052461f8007017201a406e805b1d16003c36c811103de39e46208c4906fa2972007c087010a003c6248c4117ae0a02003cc4b017200440a48c3f00d207fc5da8013000e07a46218fe500ea18cc376806d00fa314a036c069029230fc0f48c431fca07dc62d81ef188202e40ff8bb500da0fa4628406d80d2052461f81e918863f940ff806d176901d60348149187e07a462180751fc9001e62580b9029230fc03480dd018e07fc5da805b0db23ab473b8a2b0c5219d4003807705060fd41ed855907e2314a009c149187e01a406e81ff176a021c04280bb189231045eb8012817307fc0aa8bb480eb03740ff816317690046625807503fe2ed4008829f053a0344622823b188d004603480dd03fe2ed402d8149187e313c0fa80b90db218a403a801118a103a611d8069018a0a3a008c1ff176a00fc00840b980ea313c0a48c3f00d203140438003001e312405c8c45047a314406880110c523a2c0748d71188d03a6198828081a301a406281ff176a0a741478c46802301a406e81ff176a004400a819500e23f9413d40b980ea052461f8c4f03fe2ed414f80b9188e0cc43d540b997a201d66278075188e314462580d1010a31040448c55010e3124006832d029230fc0fa806903fe2ed4008801501723f94621816f029e3a9432a81c30d7a069a05cc0e90d96090c03480c5200e0bcc05c40e983fe2ed41fe8069018e1b9c8038c4d0ace17dc19d85d714ae13ac21c819c81a3052461f81f500d2037406281ff176a016c36c8ead0c521b3c62b8c4b18a2065414f8c4510f63ff405ccc530ab2082203ac149187e313c0fa806901ba07fc5da807502aa420a03ac32d029230fc62781f500d203740ff8bb502de310c7f28c4b053a314401f819507fa0344314800f1d160a02034c0b918a60794034847702f6316a034c0b918a607fc5da8c4b00ea311c14e81e502ce30fc0fa8c4f002a01a47ee8c4905d203a412286290c623a2c34a8ea9060e2b342ac82cb188a39541f9416798ae02e46298c4b00ea311c17481ff176a0a74008801502ce0cb412286291d160a0414280070ab209d462a827f18a1091662b81ff176a312c03a8c47053a082e0ca8c5083cb315c20380b918a6312c03a8c4705d207fc5da829d01d2314401f83fd01a22aac0448340832b00fc1fe8b5682bf07a462141498022)) (q (ReplayFast.packedGroup 6 0xfcc58885a1206d0fce2fd874f0b3e04cc58683f316310f361e68a3c91070a142f485fb0eae1c5403781351106273443d89a7004e3f0c7ce82111f522cba441c9cd03832c440e08b2690e32c445939031165d219627e88dc90b3168c2d08864862f409c51e41b3861e0c5a037c06f154201bc44d887100de17a42fd874f0d3229048148901204e234c127825f022a21643da81b290e301bc4388285167121c603789870bd217ec3a7869914820a4e12f890080df01bc4418871052601bc47f896f136a286408d82591d7521c6149806f12de28644da86010e9e1a6453d8027151111b64b78a1910e22a72149ca2100de286447f846d12de21c454e88ff02360dac75d824f0af20a4a510c06f14420a1454e4a2192de21c450c4339849e04543da406f94420ce4511806e91db387c014407f8a4a09f41ed856280df28a403f824f0bd217ec3a7869906d6289c480822311da21cc519821500dd28a611185e90bf61d54393836b0aea28a409f84d31962344c0bf89c304fa0aaa149c5750f6a14d48278293106128a626884ea944f21744b290291195288e2bc833894430a1419c45bf84fa28fa19cc5e90bf61d3c34c83391df616fc44c49518d320c3c4a8462392ba26b412d89a2879b28e451a8c87146d0ce62f485fb0e9a1a8c1b589cd130a226451e830f164e17a40a683390c4609f41e68b36939b17a43c043cd977e0f324a5c5a113a50c5e18b8a288b7f28f48148920865f16a41e285be813f121c2f4809e82cb167c3e5409f8a4a24ec1ed8563065e027a03dc16500f60f320b2c3cd02ca3b340fe894a929f168c38b48c585a227320d9c94f118a40a4520402b805606ca470c5df11911f5e2ef87d6883717b420d400981ce00222eec5d90bb90a0617682808373320c0dc47ed85ee1fb22f9c5df0be5083e14e820e8f6f320c3db476f99061dba311cecd0c450da6300874f0d32147c1b447ff934e169c47046618e8a198229cd01d1f523c4c39643e78a720f9c24f87fe85e7123c28182f2940304547cd49f982463ef2481caa91446382c48149e98bce17a455747f98e8a1d6c09d800c8eb7132c25841b38066007c3b7875b056206cc06d44c78ff21db403ec4fb00f911c6263847093cb238c4f1c2ad125e2ce2332c5a90cc925364a682dc939f273c4f185a113d5273e2d185a9168926a62f385e514e126963b581e2932f2d542d189e893232c2c2d489d4931b322468181c71a51262e803859892d329542d489a892ab09d4229444b889600a24a6cf2505bd252e60d8cb102e2344a4a2c0c701ae089249ac5a10822262a1aec5a50e2d0d6e2d3871884df00d4011826e851b17dc1ad835d051a057477649298932175a48ac307096d24263a287aa8c83190449048f5886e114a194c38b06510d7e0c9817d06bd0e661cc839b01b5235625888b3893622ca45bc47711031414286820709e51c4e440871316a122ce20384b89147126c2584071863601c41c1489f8696037a402c8051481220638985a1168521fe2f184fb1c7d0a5e2d4829690fb0e2c2c7487b8b1e2c9a43cc4fb1afa27920cec38d0b8613ec0d0819c90af215c43c434b89f60d2a43cc58f15fd21be091902c90af2a4c1c68ab88e6f1cdc7a04855a1420d8a419c5db2025209612d894485b314742f285d905b11f9e0628e188fab1f543f3843f087631da3f3cd9b088e31ea3eacc7d1b5a110c6ce417782ee07823e9c4d109710da647383688c4711243114653840a269200dc01b0ca5181e00d86068bfb006c2fe44b5803612d2203c01b080d0c0e00d8302860f006c18341e58036079205cc01b01711d6600d8758801b006c00647b7803622023d5c01b150d06e600d81b88eeb006c7b9476f803637aa33cc01b0cf11dae00d87b6828b006c0a247678036252a3b1c01b14951d7600d8bc28eb7006c65a475380363f723a5c01b1e95036e00d80da806f006c01b4745803637e239fcb47113e1aac522473d8246016239bce210ae51cbe2d389908e2716942cf8b448b7f1f4c2df90368e0702bc47581e1081a21fa373c5a70b3e27aa22cc53708b10b8605782e08db30fcc64b46d39f22109c1be859a8d7b0ae479580148d6b014425b4229803617f411480368d5f175c34ac01b1e211a4e5228b41024624a20bbc17703c51a161fc8d648d070eac1e746818b4a1c6214dcca717960a6c651467f87f2348233ac0af05c519be24387d28cd71684471465fa0e617447c34655853e300a329c5d50bfa192615f83868c8f3e3c2e98f648c83382c58e46318c6207240e38c9c8c63000c0e28c6e8c4307a43ae461b81de080a2eec5db0bba2e2225ac4070969181e2eb85fd8942127c01b419598be0654630844719d116f610a89148b17031c061850c8b1314fc15b85988ae30ae416f456f80523dc217ec2fd0b310c0e52583028ad717442cb42e7810e0b9c756454d8a9a2dcc2d48a128a9b169c2d289f88a6729e450985a31751143e2138f4089d712c42e8855689cf0c7c78244e58bd613ec30644c7947623b40d08a288957176c419448d953a169454a448381ee3c0a182c5a50609066669f8d810532356a0a1c143033108ee2d2823a828700cc0118142866702b422b42ff80ee0bfc199447392120e3447f40bb817622cc091887888e328a47628a1884ff174c13f43798622097c1bc446f92ea) (ReplayFast.packedGroup 6 0xc5c18d8b271672276c43e8f6091270d4c18b8921164e28f456185e7062217e42fd88990e9e1d5c37887050e2a27e442d8b1d165e13f446e87e1160512360378353062e16a4593848d13b62f7c7988ac28a9324645858a3511262c3218bc8e30a76167c58a831717be202a18bc8e312fa14ec48c8a350c021d3c382831715762c3c42d8b0c862f18043a78699109a1d346ff86ad0bc62aec1888bb91d8e36643f585f9022a04842a2854904ae22447d387d709962c3457d858f07d213f4248831707220bd430dc6170c3525f629d897d12312446091832b0a9224424becb0b146a048c498897c938714dc3d5453b8b4a238a141c53f0505093629d824c8b3b14f42ce428d863e0a324d2cba7134908a66318228937f169427d89f2937707ec614450d859e14324dac5c313670e2c3d244599c4211624c7c3cb0aa521ae21580288e0f21ac3838a1681170cc404543538aea0d4a089c31b035a04b40ac8e0502250d4e2f185fb0eae1c543aa87270af20d5447183530b42263c583435386a62c524c7c865131d0d4e2d08353131d26867da8f9b1297101c26844318862252c4ef498f96561684586498795c616845674853891e1f5a05dc0bb10a51aa606c86a885332fd414c8bf292df12647cd8f35095909fe2e8827e92cf0c2c2ab4177803e04e40bb424d863a093205ac18d01691afe15f81448557180435f82aa91e70a3c4b341a194da0684479495f9a7e306c14f8d8092a3035c0dd84f4918b257c2d4898e90ab21541c142d195a616a44e54265918a0b4413245918bce164249dcad908222bc2492cfb30b350a665fa8bff0532303239bc5370e6d188621080da85d336046d38d131b3e36bc6ad8c7f19b20ba403084670c411b664c2897d0db225fa095cb8b0255248e12d86f892370454029cf9b00a5245e27c8e149203270c68948f587e20ef23d7c5db1d0916e620885b88eeb1dd401b40038f761ebc001422b89a608aa46fc5990b3614f421747758bfa1dd2441c5a711bd21c62f385e5172d158628e8560813f027c229486f89b637d440dc48916f520662d286028f2320d42d687910ee1202e2d285a713a51df644e8215124d19fe3be8d1d07fa19fa3c9c4f70cbd0e961c088f9074906d60da81128e072f9c3818d0e87ff06c424f842d09e50ef62e685cb0779078e2ea83fe816b02d40c881e28f032a641c68abe8eb31d642d285a713dd1cbe3978b430b52279a3bac42d07791d664ff85a916b51c1e2d38a1a8e070fe468846f98bb62d4a342c3df019a00da2cec4250b39195623a859a895b12b4277408b8122022c3ea881a8a47195429183f907fa370a32acdbd18420fec6dd41c78f422edc1fc87bb000619540e38c908cef3ecc7c54671941a283c65c465599320fe464d45f3978e0a645e4452398460fdc61243f38a460fcc2f9464196ce140c5b745f397a62f722c6c80d04d615ea2c2ce211f15158e61687931865157e2cc859b01221a52263c4c720c62fdc14e8d38898f353c32a8d3088db11b460144bb9a760fec69e446d9ace0ff46b54413882630045fe83f717fd104e20983fd07f6358a209c6851ad10fce1fe83f919c90cc619883f320d230621ffc5d307790fce8328412879b036475c405380a61ed21a9cafb030a2c4a029c45106f6116c029800d0a6a02c406388f486730c6c1ef876280ff3f443ac87aa80df01bc03f8aa08527280475d416588a21ed42ab812f026e1dd2037c06f052601fc30088e30e9a05942d1807f00de0ce44dc89a11376224c24385e711ae009c2ba89b3137e14943eb416594322a5c7058f9f11fd01be03f833911c6168c4da806f05260594265807f17362a645498575153e14944fe855e867301fc236429380fe238c2d08a9480ff01fc1498a410bd217ec3a7869913be1c1c4c3429380fe29041a9829306720c3c2f483cd12490a4e03f8a4105262ce21e6c86f16410a4e2f485fb0e9e1a64149898686d31ed429a826900190d4e03f8b2b00fe0d4c7cf8b1486a701fc407880b038601bc0b485e90bf61d5c38a874d1bfe13f476483e91c7a14541ca83930c1211fc33b42c7a03a045438142658b42271a0d9c135058e24bc203416588a214d446a409f84ea102a03fc165110606cc03f85e90bf61d3437d87550e4e027c51c8a330b1a28da04fc5410bd217ec3a686fb0eaa1c9c3a786990bb2409c4808717008e168c2ba809f1092045c57e8b190fee2c7c29283db04ca17ca04fc917123a246c04f892280ff06cc2f485fb0eaa1c9c19c8a39146615d451f807f12c90ce62f485fb0e9e1a648138339120109962b1849104fa3fec116867104c906ce2f485fb0e9e06cc1a98a33147a206451b41b38bd206cc3c08a3c836717a42fd874f0bb21c5c1b481b3164d0c5e3ab87150eaa1b5c28984bb07fd06ce34c9027022a1c144a88f9b0b0a37dc59741658af2220c2f48317036617ec3a78353147a059451b43538c82176437c41b380de132c3f084b108a6121424d8e1f0aee0d4c0d9893b098d0c5e44185e900de0c5c43885fb0e9e1bc41e685e907e61902438c4cb1f4e17a42fd874f0e0a1e04438492f86420ad444dc38711f2057a18bc1150bd217642fd874f0d321be418b458d813e1632441c89b0136220a44dc5791107220c2f485fb0e9e1a644e68a3d206e24044978675849e19d2441c8830bd2))) (q (q (ReplayFast.packedGroup 6 0x2fec02d8447008a020c0358d090d9e18b401c883101ee32a402a827b027a35540b9805b19a2356c201810d02962bfa09ecca900d634240b483ab08c20f84341838907a217c4252813d02e60bc40ea8cd10e4a33e40f782810ac109ee654805b020604146688cf903de04361408d5e81ef01ac684816d1ab6334413d8d55080603dc0788033021a15941f7427b87560f442a08d2301e105ae0788cd081bb05a402180810812356a035c169008601ac5fd80dd19a205ac3b48ca881bb01ac5fd816900863cb4772818080d7084403580dd0303042c6ae417185d6352a085c5111ab103de08580f081e714446ae40dd9a1205c45fd40438b16030c06280c71ab235742888d090e9631c406e80c3018a031c6ac85111a121d2c638808301ee2fec02d8d4b0086357c280828081bb111c6a940439ab6357c6ac846504f60fd406e80c7018638846a98d5707d60ff4044843b0066008c5fd8fd301e606046848d4b18e2334402182ed00ba07a474c427b9ab235541fb8d528087010c60b8d2d19520634719417182d209ec0b88ee719511a3e0f082a516fd191e0d886468ca70db4415464389321c3a158c2b105bd0dce24783728c47228484046138bbe3da42e28b988abb281c29089a688d700843bf442989aa14121afc79906be1e5453b89b086bf267c3ca8a12860f08343a9428b8de21a6448887ca84f3046c10a8612849b1684214420b84d21eda0fac26904ce00da0dac0fd036a1d040a781f51a3506d607e827882bb05740da40f581ea3c920adc16f107d03a6376820a816b188c4d68a3d04b2276a052c0b500de17dc2358f9b0a8202d4037830708d6157400e80a502b603a4126800c81d302d4183846b0aba02a407481e082b702d4183815b01d2059a0adc541016a1814183855d014a00740a280e91c6d029605a806f0c860c1c235855d0a8212e400e817702b612dc00685d5014a0a2c1af81dc82b7190c05a830708d601bc282865302b623bc074c19f11c6167c2d280e9105a2d922aec5410ab9190e23585770fa5157634788e288d702d4037846b0962126c09a813906da20ac1458c810ecd11ae2bb89ec87cf009c1624307816a11ac24c90151eea01bc18387ab07ce27d2183c46b202a0c1c7cd446b88d61744159891488d711442358f750a8202d429085d70f560c341bd8f9f022a18043a78699064e2014471446b816a3dac22885210e8a0ee61458efd08a502d62bb880d07720afc29b894908d617dc18d85d70e8a04e415c89291e8238847b584b90a0a134405a88e30a821cbc2d389bf07f50ee62358f410aba0ee42bb89f48abb15dc29b89490c8617dc29b89490932157422c46439eea270a2aec5370b1205dc484446b8aee203432189f50b9a1cda107cdf31bda35b46f38d91187211ac2ae820e93bf059c61749cd9f1e174c00a46d38e9e1c14369420b87ee082a4a6c6c1082924fe78b82e287f331e45dd83f918ed1fb660e8d151aba36e46d480e70fd920ae2e6882a8f4312bc205424d856a0932001c0030f420fdc318c63119ea18c46348c948b27401c14880c512990fee1fd85928ac713ec49f43fb8ac60fec1fe8dd093971744659874485ff0bfc03b418589fa06124decf0b04ea0fbc1da84ec891716b42d1848a937716b4520470f884e1c3a11cc5251ed106162f68835047206124dacff10b3125f60b2835283cb10340f2435d8bb60d72339c673013d25862068e14923f290412f891e924703540b0491f948209844b048ff81a20dea110c221137520ae2e885d510551dd67cd813902621a543ba48d79eea0512459c8a30ece04e425c4849890e13f472e402b873200aa310c599057a18842cb4845893212b23ffc781004d1f3e0e28eda8f731bbc013445988b23d02311c5410c451e7e33d845a82ef02a40bb43a3a02a1f343cf87b910b61f3a0d7c845148101de1d18076825b007c0d7812d16c114860908f9f0a411e067b5835709191486090806f0f023dac1ab8121019601bc24686ef071614843b6478186ce01bc720839f0a0a14843c08d968a432a14290839c8f0315043ff88e28eb7109401b46ef9f26174483942298c4e08a2357c139144918763a286ae8c370d5c2cc82bf006d181601a9076803706c47c1817b003512364ef867888e7169c491447189f625f426e44358f261db20cec4cb11661d6a090c48d139a048403783290f49048624689cd08e218043ab87150e9a1a8c6ff874f0d32178c2ed88e308e6213421a883d15ea0c3c302812104ae15143a1861d103e170c0ce84951f5221fc1ca87df0c351876560845d164910d6300874f0e0a10d454d8a890eda216c3c0447388e6247c2e188fe88e3178c2fd874d1bfe11c40378a3b136a2862238c5e30bf61d3c3568470891b123442485e30bf61d3c38286990e9a176c37789cb11c6268c22988e7081a235c57a830f0a8a187246bd03f137921262f185fb0eae1c543a787050de21a6424687331396235c46d89a3109227524efc2bf0edd273624689cb9c8201ba4e3c0ad20811b4e450903e8d7b109c00a86bd0ba21b4a4dcc42709323dc47c882071c19235e46b89b9137a4074396897d838a3ea249fc4fd127d224e01981bc891b0c5c127853b091a2bd454a448d8a7628d218bc24b06a60c5c588424b86a60c5c246824a85070c84141448d891a16a42d0889306a6) (ReplayFast.packedGroup 6 0x2202071c4f30baa20a42fe40cf819e108c05c84e90122038c71b90ad006d038e17182dd015a0ad401b40cf8172108c20f8031003e2e540dc40b98d7a33fa059c4890da5028649a8a40813b179c1248d368127014408281d90275022613e8006810312241634079815e1a3c170407381520b7a033c4490d4e1cec2774047841206ba021c17f196100e65038d0c800f001c1fa804317f600246ab80391ab203946a94007808e019c1f583b5000e02e46ad40679aa6010c5fd80470012355c01c84771ab235741fe883f15fe18a427c894c8087356c02380b31a12010c03c4047816634240408d55016634240218cd100e6011c25f8d5d1ab6064410f81c31e2e024c638404780e6033c0038ca919a200246ab8d5501663424075806701d2193c36d8eb5076e13540238d5d09ae33e404481c303ae31c4020809d01c6352a044c0b31a1207ec1fa81bd003e3f4c6ad40479aaa00246ab83af08ce334406780eb07ca03a432786db082e14941db806707ea01cc0038ca901fa01840448043175e357c2ad85811e0634b402386150462028426c8cf8814301840048d570112001c65480fd075e011c30a80b31a1208040218225000e32a40238e7f1d6a02cc68480390386075c0938c7104aa0282074c0091aae355466880cf01d6019c1fa83af08ce01cc0038ca901fa018404480390086054c0a88301065a33e46a88f031a5a011c07484170dba185c11783a71a9103a600480e881d7001c65480091aae0ebc23380390d9a1b4436d8569082e054c0a88301065a33e46a880e9874e40ea039cbfb019e40f40038ca9007600246ab8d5508ce00e46ac80eb1da601ca072c83f01d60392067cd590012355c21d8d528167042c6ad8d5d019e03a407880b3207a19ec63840f181e23572059c007016632a2078c0091aae354c07886e91ab203bc16940f18012355c6ac86db08521052074cd530012355c0678d5500723564077843b08122fec41f80e90c65033e0048d570072354c6ac80ef019e0fd42028bfb107e039631986ed05a5033e23b83eb076a001c05cc4b70999005e1a884cc8013001c65480171a12002463880b38396024a004cd59002e342407980b31aaa005c6848d5b000e32a4710800907ea101467c8bfb0852033a004c207001102ce00b8d090166356421c8d5301e233e404281e701ee02e4072809100860b9406d820d02e2354207bc3f708c2018430740f181ca02e4103906c81cb356400b8d0908ea03ca059c0b91ab2005c6848d5b000e32a405980e51aaa1424710868909aa101467c80cf17f503960728bfb18da02e400b800717d20772072cd5908c2354c1d58061016602e427b80171a1203bc0038ca90092103401c8baf107e3cf431486cb0cb20e242f88be919f2021407f81e7038a192c0d28f130c2237d424783110a52393a05cc01703023422059cd5307ea0fdc7108d54802f356c6ac80f10072354c00b8bfb107e18b4075805b1ab602e466880b319f2021407281f31aba11d476840e588c23ab46af82ed1a9502e62308d5b01ca00e46a9801717f620fc314864d0c5a03ac02d804305de35745f480b919f20b9404281ef1d5903960038ca901f603f40b54017802e31c46ad81911e2d005e0038ca9002e33e40e48092802f356c0598cd1002e35740038ca901fa354c01c8d5901ca03c66aa84031c4103961fb846105de12fc32b86d51e3d02ce08480f08163007c1918f8f0161024e0498d5a80ab118402a40938166356407280071952010404980f71aaa10147108d57087e027431a86c1080a38846ab8d590072354c22a841509aa14146ae851109f234240c888a881ef35640038ca9008211846a98055888e0fdc02a40b39ab200e45fd8ef71aa50206040817d1ab502060fe8043044d01e620281910101002623b906c800f356c03c80f7000e05e466881891a1235640c68bfb001212fc6ae846101de01e41fa803900862ebc6a9803f107e0eac79e86290c5618cc316864d0dda2774638810119f207645f484530165040600484bd098207a402d80ef010a04043b08615063214a43a186c30d4a080c19a4007800e133a06ec18d0dc901e630580079ab6356425280431aa6037426580790872001c3b48bfa800f001c01c803f107e18ac363868301ef100c6aa40dd81ee10e406e40f79ab2354c00384a50072041c0c680f6820f35646a98007094a00e402186e501ef2fec01f883f0c561b1c34183cf1aaa0eb47108d56800f010c1fb83fd1aaa001c5fd407980f2354c6ac8039099622a445f84451cbe21da03ccd531ab2129401c80dd07ea100c6aa83ab01ee041c5fd803f00f220fa083c4cb00861da207bcd53080635542658043088e10ec2228c7102aa01440598d090386076467c80f71d122fea07bc1e700722ebc41f86290cb214446ae8ee719a212f470a877a81bb354c6ac84a50072010c06e8d55000e38845fd8d5707fa00fc41f843b075a01e206ecd531ab2129402183f70756134409a8179031206340598cd11a122fec638803f02b6111c03cd05f0c5501ae09f813b020e12c201ccd5900d634240b48223007201ac68481690086076c654807917f605b43338cd080f301e401cc0391aa50156072863d013900e60b4804300720fd41fe808117f500e66388d4b00aa1b2406e8d4b18e200e402ac4470dd60f546af40399a96)) (q (ReplayFast.packedGroup 6 0x147c16c8adb16450b862cf82d685b3097c4bf42d78aea2c72122cb990b8e0912169c5bf143102260378088858f40544d042b389363c5210cc21900e9065e0cb81a48557179c264429f801215d4300874f0de20a743998b0316220cbc58e429d93a627544eb833713a10a6e70584a7078a242a148cacf1c162432140c87508a21f9433587e284ff139c0fa427b8f9a1f1c38087c284e325e44ba873312b5020e0418f2882bb020c0ae425581063bd2125c0830c71091e04183408407020c101423f81061f7211ac0831d0d03b604180ec8463020c31f40198106006205ec083017908be04186168457020c74d421f8efa05b60b68733127908660c78330841b16ec42d42098b4e0822103c25f130508062fd874f0d3207f4195891b03f507f62fd874f0d323b1c4878e0b15b907ee2fd874f0d323b1c57788e115a107ce1d983bb0ae507be2678cb0839f169c8104079822a01e20abc4ff0b6614aa043c2130a021452042c57f01ed020e0418157100e073c3de40838106203c0428157100d021683e8faf1eb9020e04187a3102a02140438157100e050439987b10f7a091c3ef831b0c8e3d84400838b20ad055e04182850f45020e04187bd010e02140ab82470fbe00244008815105a1fea0abc24f0f7a055c40381cf84be1eb20abc0830f7a205470587f7038625f42ba85790f6a1e2c11187e90612413c10a836d0e05020e041874f0c022052041c81503860c5c12787ef0bb2020c043868b0d5a2324407815705ae1ec20abc815062e093c3f787bd02ae15440e7880683bb176c40c41578fbe36643de4141824201bc099814102ae07743998141026607bc17d89d083df13dc090830510f2215a0eec7330a42274c0908141026601bc0abc2b302ae27d20bbc2b90b35055e2e8849d0932126c2c48f6502ee00da099c133028305045cd85210e662e843a7815713a607cc4ea41578e0a148403781210bb2055c5858a95090e08640ee8abb046a151c2a190211469077632381ef161d055e2d281f3194a28da099cba10e9a37fc0a085210e6604cc4e98a9502ae117455d4157824201bc0ee874f0e0a1d340a08a8103de2a6c0ab889683df20b40f78df682af048403781dd0df61a8c0a0814d0b0e28ec4d98156826716940998141973614840a08b0c83bb0acc0ee41f38bce3df464341ef833e10344e640b38c8e2c3c27d80b30ba61bd20f4c6010eae1c5427e88dd0e9a1bec4ab876d05f2106c0aa896b03cf0f5c36f41e38a8209b20eec49907fe00947ba875c83b7114c22d80ab035d075e2c4827083ab1dbc449838480730e7c01c408986ce2cf43ea899501122a9a0e5c17f006d06e66f08270835f02443ad41a5866218dc44741a185223ff434841818a3a11ca0bfc23f047a241471b402f805e0fba0bcc1a1145905ce2bb867282e30a6c2f9829f053a32820b6c863042a236a075c6a1108502ee3e7852e8087238c2cf88990176010c0758886808705cc1b682230c021d346ff813f0aea15e426980431a2620d42888db2817706040048173192e05c437885d90afa02ec0b681a510ce211c80e40bb83020024471859f0afa05e42ba857d0c021d346ff885d02e606040d288730012325c34c81af049e0cac0bf85ad103e02ea0d7c579127e134c1b6813f1406010c13b82aa834b23fc0c8c0f708a506060b988e30b42167c64b86990afa216418b88ad0f1e213c127826710e618047058af5064a1d344538885061a37fc4e584a3115e16b441a881f09ee15bc455417d89f61bd20bcc8c109f6180429587510b02377418d806e82e7238c2cf8285113103ae43982af01d505c62d18fa482db253c434406b80d612e20b5c42711023e1a075c4b901d613420aec5e70bf61d5c38a8f9912ae13f415485b50b66183c28941578bd2055a07bc0f70895056e250815c82ab179c69b41538b9609fa0a8c31f0cb9010623a886a807700ec020414b88a20da2047c08f0d7d01560b4822a808b011402a413d9c162b2a093cd23037904361cc87c081031bc43828080821712ec5f841098a623e2c2bf842f01b226d2083c8b508b50126275816509a10106020804917790406575888d029a2a4207fc4cb01d62272079c51f0f5d03c621c824a81d715e42658899099603ac29085e311221694656887281d7132c300874f0d3203ac078845301e621cc47f80f711ce03fc7cd811517723bec44540ff881a22ec300874f0e0a238c26d859f118503de00488ec81e703c407586010e9e132c0528f9f004e21cc0ff886d05b22182078c0eb0c02132c07880a50e9e21cc07980f70d0e22c207bc31b0e9e167c1ae874d1bfe1d3c3958a47115d03ce439835d115e0b6444440f18c021d3c38d8317049e41f41ae88b081d7180426580eb08a626e420688950e9e1c146fb889681d71804265874f06ba2242074c1e303e9038e18d8854819f24ec57c40a194be028453e40b98b521c62004c0b91c82038c004802106363d3406784528013114c0718023004201bc05c80e9043600a419f8f4d061a174c00485330e3239241af8325148500262ba80090aad03a67cd87a91c82038e071845281cb17ac24540e380520334213841f08460cfc5ca875d070500260378d0101c60d9c59e80e504fa0022072c06f1545038e0378988819f13a401440b9819e033422b80b916e202bc05680e31d82) (ReplayFast.packedGroup 6 0x30c532833d011603140ca84a5031e00ec338402f850a05940098055000e093c2bc8575011214140178045176236846d880c9019a2cf405080c308824082066c5e301f2052a064c0cf0c02238c3a684411bfe2b5c41a8ad4808b2a143ec85e3040203e427c8abe805f02241428165002601540038267049e15e42ba82cb06da05a402283ef07e20d240a480d9018e25141a382c91e4a3c0c045802f031e0dea01dc03b036a03f432785691cfe18bc0948bb70c6220fc3dd402f87de00cc0df83f10d5214140178115017e037c062c46d1b9633b46bf81631a0502fe5428ebb0fb1022e2668142808b004c02a816504ce15e42ba808b099a011403a867b1e06031416482de811705941b6800704ce09a42bc89cb056612d4045800c8113004c142805502ca155413382690af215d42fe860700820ef416384cd008a02fc7818074808b2bfc58485ff0e9a37fc12083e880830fbc78583f100662542009c05502ca155413382690af215d40098045011a0c6c303804101120d0c3db89bd077902260b280550026011418d8555011a09a413380410aea15e42fe80890c0e0a1400380c9019a3c2c28683bd128a082c1638331069a00f4266819b0e7d03360b2826904ce17f402a80070af215bc27a84cd074232c44288692808301042868028819302fc79287d481872ddc5b38185168d02fe2c584ec81133c0c2c58836808b059402a8575000e099c142859300de15d411740138aea001c0b28267050a164c02a80170026031c06180c5017e0a1400381650aaa09a42bc857506360fc4044804505b603d433d889b070e212c8508dfd00660c0c0cb40458112004c06385750af2059405f826707e2001c02a84331c560a142c9824f05be0df406480e3007a039c24180cd1be226346448dd9008a379a073c0750696083a071c1650aaa09a41338575000e164c16589cb056612d41a6830304460ba2064c31b04ce133426889cb056606cc13f408982ca15d40038267050a164c82890a106b20db40b480130186057c13481d505b6031c2bc80bf07e20cb402a84331c56093c165800d099a00f404484830192033654287d90f4e158a064ccc71a5232247a28cec811301d444f40138aea001c0b28267050a164c02a85791e4a004c06480d7086602241cd802b01c623d40fa4013800e0594142857504ce164c02a8013002f0d9c037818c8027059402a8555011a099c18d85050052001c1428f250562036c19682250af23c0c2ba8593049e11e40a483ef0b9a178401981bd20a2004c1a687d5141619041a58a85210e214408a801680ab15440038165049e15e402a80cd15923b1c34f871516122c5c75088dc819b290c02ac165000e093c2bc80550c021d5c38a8a35146606ac46e40558c021d5c38a874f0d323b1c55d8ab910ca2afa003c1651562001c0b285550b31010e300874f0d320c940a54007840605941278007034e0a1421c826704d215e42ba80e707be0b1c4de80cd0d0a1e7c3b184cd0bfa010c75d805506da04fc0f74055937a0564410807515fe05745264043899a04540ad84ad1e6e053c27b84ed083e010c4d587e70e96116a021c115044622e402a8042829f18043ab87150a2a08444d5836d0349039e10185750bc6059412786010e9e1a640d382850e9a37fc382857901ce238c0a58ec7064a0cac0fe85c708c613ec40f858109b5052e4e0814e81cf141421c8267049e1504228814b139612c43cf8955022a134475d81690312101c0c78a850752307468a8da11b52039c28c41a7800e0c6c0d38452840715d459e857916122cfc0c28b2c800f05942ba8d0106ce001c101820902ca093c2ba825304ee2a7c5628a3f0bd203e213bc253050a059400782090aea34041b380070aaa093c2f285fb0e9e1a6413b82d312c909de19285c7061e0c4454586d30c01094e2ba81651a0208be1b3818d831a001a115c00906ed08260b285751a020d9c0038551040701bc0c641a7801203dc014841d059e141a0c6c1a71311059617185790aea155c18582030af219ec2ba816500ea25ec263900705b9059626881650999022e0c68407031e022a101c5790aea0b7417190070cf60d4c4b38b3d13120a6459683db1611069e59e827d1545053e542852a81db03b4291414784c2082201ec97f029e2c6c591803d05c2051c29889d50c021d3c36986990b8e284451b414f964600f44ea814f157a25fc300874f0d3229ec51b414f964600f4004899111c5051e474803d85de2c8c16b8b1f12fe1db41c5852b1c261e9455e8391071a1f6c30087570e2a1d5433e85ad0b6a055c16585eb0fe62c6417a8e3f01de08fc101822b0dc218b432882eb07ea08c421c814710720f7476b82a3049e00f43c3835302de2c742c88253092608ba0a3cb230c021d3437d87550e4e349c15581a70926051c0a7827712720d62175cb2316320b5c58f8afd099a23740f483db16162c6c20c842712aa377a172c2e505d50bbe27e8b1885d70bac0a08b2285d70b5c58f851d05d62c842cf88f716450bae59182d7163e14742a085e505c218045e0874f0e9a2c2c34c8dff05d62af47638a3685d70b5c58f87c100120e2c2728b1a85cb097c51b42e1963a0b664ea85a705ae2c7c412897e85af0b645908b2305c2061c4ea873305ad0b8655e8a3716460b5c417897e85b328dc1708575163a)))) (q (q (q (ReplayFast.packedGroup 6 0x8e0388579004640544d78f9b08b601443b18453083e3a5c03b8f1700123ed407f8e410932024c1f18ee7108a039c06a8e75058a04c403f836d05860b3401f835f136e33dc1b88d32807f02d414989c0804701dc1fa803f0082008c22d84531c6210dc2058579018e03fc2bb826d0116014425781b7026201f2045c077007e114c011843701ae049425b819106da0bfa011c37b08b6228c07f849b004600cc020803f00ee0fd4229857904de15dc03ec36d1c62103474b81150276009c282807d069e20c43f682710fb22ee4542407d8a0a022c452807d0a9602fc5c3891e8117141413687d906be022a020c0771e2e116a01fc03f08a6109403b845b08a2010425b80511386157c2cc810306da054a038c57904d9010601f85d10b3100fe01f84b7093a17342298451084201dc067800d014603ec020836d00e101061608923008103ee1cc8e44819f090c329403f88a61654228845b084a01942108051025e12c44e185d712aa033c03b8e75024a014407f8e971e2e129421c83f51dc604ec2ab80fb06da087c50a803f1a21033e28285e1200e3a5c08a80771e2e11441fa8e6b019e3b8c2ab836d106209c43f687d91a3e2a12097c45b00ee3c5c257814280ef132c5408a73025e12c409b85cd0ba2175403b89490c3a116c09f82b702e5050e2bb809e827f01dc5398137025e157a03bc077027b2a04265817308b501de2658a81096217544518a730fc206cc09e8453013e10dc0c5817501b2035c03b413d89961f8422888d5096217442e683b880cb175435a8762807f2f9c01f8ccb065a1a0c362864d00ca141445241298932396c0738c29101206ea092c76502c2127425b4111811a0ae432a810c81f301542298e21043101ee03d805501f215d403785310aae19dc29885991dc2013c1b38330821f09ac771845a81fb033426d84e1150a067c19581c70392064c1fc40f9802601ea040c67b066101ee0a0804d964e2a742f480550bf61d3437d874f0e0a02ec026806f00f6226409a808101eb3e6c066408189f2123c6fb8e5d081a3d0459b407b82d20dac268807a809b015407c804d0176240a026c16900de070c01e8803153a28f41878601107a1d3c3a68119024a1a6435686f10d4603d404089a71586388c3b68e710c4a0bdc11684f703ee0132040c6010eae1c543a7806f0102276c1978b110dde3ea406640f58c021d5c38a874d1bfe1d3c3828a9d107a045440181c30bb2084407e879d019a03d438b40fd8c021d34351874f0de21ab434c8a9d107a049408c830f100601bc4d38ac31c461db4738862505ee08b427b81ed009b01343368503077e0952026c57d019a013432f832f16210206378806f0c8e03343c68081162103e651e88990d5600f207ac4fb16b213ec2e1881f10fe3ea446e839507261824240823f017a1b847488f131f0213742c08495082d03ae0048ae681d318043ab87150e9e1c148178fa91f02071449b40e7972a08142774089811215c206fc0890221033606f89d9166a03341428733165d037e0098b2f019a3e7c59a853b161d036e2d287af01d60772067c31b07320e041c182bd0352036a066c34514762cd406780df165e1ccc30089d90e9e1a6459280cd1582081c76340cd819a038e43e87c081bf28ec29885790aae015412786010e9e1d3434c86fb064a2c942ba8a1d0b8e397459840cf966618043a78717129e167c4ec8013165d0216009808508a5033605d81211565032615787b4818b220c49640bb865a04845938921147a207401e85ff107a1d3c3ab81150e0a1c5405d8f9b165d004629f8031057e0c8401d80111209030e1e587ae804b1264012408b97f2341c0b78cce811302a418d8f8f1eca06b434a405596120154045808916061764300874f01361a6438b89cf0872030c2d187b30aea265c0ae8afe81872c0c52089eb1256382c4bd8b4904b23614029408b8112004c581408980aa2c242ec86010e9a1d5c3a88dff0e2a022421c87190dce167c4138f9f12562bfc2c784fd07d23e6404385130c120be410b823081132c2402a86010e9e15042ec87130e2d015602a8b031612050402a8b090bb218043a880890e322c0c2d289d101862c24519808b1571030e58486010e9a37fc0c387c107162bec58284e5086a2c02050c2b91e41027609a89a4811720bc4bd40898e662c0a02acb090bb218043a880551466022405c8afa81130b2c58486010e9e1a644bd8a7b06aa0fb404d808b0012190c044408b96122bfc04e8b00811304f4485405580262742022c249207d010e6e08288808339147078bac80770c8432440399226168c46c402f8c020d4c3a7824f0d321c5c01d8ec70656118c2d08290802f1df401c401380aa05942ba80131a02005a009c013050a01540038165049e15e42ba8041005e10340218b3d1486011434e8729167e093458b40458bbe3b1c57c8b8f15b1010e206824f0c021d3c34c86f10e0a010c1928ec70b8e170481b8045207e07ea022c293130e0a6c14840438bb229044a187168083205c2ec860100821d3c3ab870500860e8c13d404386220a02020c6010e9e1a6438b83250077250c520402f805e0a140b2801300aa001c1338269049e15e42ba82cb0baa0c3418f876301d23c2c1f8804101b2031c06b89450d5201140d082c91e4a3c0c30c804302d2043c1968b3d1612) (ReplayFast.packedGroup 6 0x1f12062c09f00ba18043a786991d8e097c05f8efb1339027e02e809f04be02fc77d8976813f18043a780bf019a011402a871b087241f404f8ae8817f01a405f8ab1008a1632006c451001902fe05f836d008a031408380ce81ab0fbc7108f40819f1344111895f120102fe03482dd00d202fc15b845312da10941718407015a0032063c08d030e0ae40868111124a03062108478817f011402a86010e9e1bc42a0857b1e82109c041c0cd12a600f2022c0bf00ba18043a786990106390419285c7019a18043a787050089020e0038083007902fe05f80c5000e0174300874f0d321c6c83e8ec720fe118c19280090b8e0334290831b0c021bcc062800700ba18043a786f10d32158c0388b78817f0314003805d0c021d3c3a885d904be02fc2cf8718817f266414588d281071804062805d04be1d3c14588ca80bb0314060852100d21efc02e84270012031c7a089c7067217f47c88f8720e605ac79b8e5b0b96036411b836280bb148406080c500d2033430087570e2a1d3437d8dff0e9e1c145428075103e0e2c17c87c100ba14dc7a086d3081a123c0bc84de80bb033440f8a85087226a405f8fa910fe0aa4077808300ba018426487c8818f0adc08f40c59f3e01a2060cefb148102fe0668a3f12d6005a03ac6010e9a37fc731905700e902ee27680cc814730a4066408f8bce214a034c733134618043a7869900d2257476340698e6627142a080690e6617bc04780a3019a169430087570e2a002406287070b9227c2051c16d0c021d5c38a8fa8811f17bc05180cd02820234047880b20ae0e2c3c040a38f72202a04fc74d0df637fc3a7870513ee140c05182f91cc501a604f82d900d2023c0f183170afa001c07880090e660154300874d0df637fc3a78705015f03341ce8e630a560be44eb80a3891e106c72e81e71be9023e300874f0bb20ab438b4069811e027c2a081410e66180418d88e30eb21ee4066806913f5023e09a8ba7004e3e6c051837b1ed6051404780310abd028e0a086010ea2033418d87330bb21c642d2806913e1027e04f873311b6382c4d1409f8196009c30087570e2a027c05180cd036204b41ff803b006e05ec1088f99002d028e0a0831b02fa180204fc1410c021d3c38280cb0dde03347b58357091a0e6c04f803b006e054408985d1043a188204fc19f035a0df40f28f4e812716944c7408b9c76180203cca3d153a2c4433289da80eb1e4c066406780120332015c2ed05ee0a82011c0750816015200bcb2d0bb228e40338055005618043a7871b0d32005c5868317049e3b1c1928abf0b8a411c593828f11c2275c2a88b2a802f28e400b8b2700462cb451c806700f201ec300874f03fe275c34c871b20fa3b1c5958abf0f820a4c194401780f22cb4300874f0d3228e40158017112a25f412785550656239c08a80531f3601fe36980cc80f328e4015891d00822cb2015c06700f200ac596407981362c9a033c067165a15e4593802b805628e203bcec71d96093c03c4067965a15e45938a39123a18043a786990de2019c003803d00e324444714067965a15e459386010e9e1a6438d8a39161a0c5c2d2824f03e10106705803c802f005c0208b26802f0a1400b404194722cb400b802b8ffa1ccc0a089d70c021d3c34c802b1656008c7638089157d00ae59686010e9e1c6c83e80231471005e48e8017007a0474300874f0d321bc425485c7064e28e200bc91d002e28e408d8ebb049e0c5c0248b270047097c4c04017923a001c18b824f0c021d3c34c86631471001e2bc8007004604cc4f48077002e01fc06680710bf600ac3a7402380fe227400380770082005c0668453081a008c80080670b7901fe09e8451033a16242298007002e11440ce853500e2141453984cb0962228c02084371c620f343d0818b00de281c6cb40778af2005c020800715021414038839f00ed01c603887d880ef0dac2ae8d9680e304cc2a54041808201c422884b70ba2127403b845b015e186c013407d857e157a03bce6b150202ac51281e10352089a038c04108a204c409c8071006e116c0578357004d01c622d80af03b200ec0134041802e1414066800708a201043ec857900e2132c539819d096224bc2428453081a136c38580770eee1d1a03bc0110a6501c61b5877d04463452035c0bb15390106003813308a2005c0668453081a01bc0088579033a02ec49e9001155d00ae3828453081a136c6fa85c714de25042fc88bc802f26e43f0800700560024020801680cf08540608906808308844b7402b9f3e3ed43dc80ff1f3626e400387e100ce116c049884500de0dac503839f01aa335455183e7020205346b98b9f054e282200bc06f06d6005a011ca75128e09e457540078046114422d80771f3e3c5c015809f01fe02b42298007008200343fc81150126040c1b68223142a01ac20f8009108a04a406a82ba80d7141445287d90a962a142b1845f0f2d010603b802308b63c5c015809f01fe114c7cf846b1f3611ac01888ff015a3c5c1b682230c6e058406b84370b1206ba015c02b0046116c056845308a23e7c03b88ff00ca010429b8589121101060358e31086e035c0928041096e3d540064041895e0db447885670f5500ae011845b014e02b422884531f3e01dc7cd8499135e107c1b0803700560db4094828c807f126413a88b71ee1)) (q (ReplayFast.packedGroup 6 0x1e1475d402b82d2000402282590046000c1368317004a002c3008af50e123aec3a787550eae1a6433e8715142201d42e3804b03d601344ab84fd0b2200ac3048e3d01de092a026c94102462dea025c025000609b418b808b1f3203ac2a540458046000c01288e51c1627fa011c00304da0c5c003800f802a15ea001c00f0002096400580030c021d3c34c83250b8e14c43698e410199000e001800b062e0424011802f9c02142a011c0030002003c12c85d90c021d4405c80828007003c2ec86010ea200bc00180b90a91000e007800104b218043a78699065604547cd802f062e002c00a85790cee01542988045131602dc007800104b218043a786990656045419285c70e0a1a2c3a8832d06de17642cc8505054a3b8411e80b9009e0cc4011841307f60db40c1819300be158c1f980030cfe03f40318fcb08d203b416a402f8016003c2988009019a000412c86010e9e1a6419285c70da6002a007c02f0872002c2be857900aa18043a7874d0e0a37fc37d800f015d00be18b86010e9e1bc40178579053900be1278015001615e433b82930af201542988599073a1414770804f07f500562ba8025005e012c00a8078809715d40128015009a002c00386010e9e1c147a0840d084e03342a5886e809303342a584dd12c6206a01cc537057a1662017c00b030e15d40128015134e00662c78016802b006400a831f00160c747a081af005e02b428780cd081a0c34300874f0d3215d40aa802505c6093c1928a6e805f0064005850f019a005418f831d1e8206bc2068357101a14dc4a4831b0aea09b4707831f063a002c00081db004a116c0328051009603a40b84019802a0c6c300874f0d3215d400080250bb2006438b804105a1006600580151e8236ac18685d50c021d3c34c85f70aea00bc18b8019067607cc4e180a905c500be012824f064a28f200cc00b1e8236ac00a831705c602a43b183b30aee020402a4015802a15d400585f70a6e175c7a0840d090a18043a78705004a00644948a8c803317dc29b85d7090a180401c8577053e116200ac00b0a6e17dc2eb84850c0215d401780490072014c00c80150572204a00cc00b0a6e17dc2eb84850c021d3c37886990e9a15d42ac857d000200942f184fd16f620ec5738a6f16c612a425384e30fae046438483c1046614b400c4053801615d430085370bee175c24285590afa1d5c38a85150a2603bc3a686fb1bfe00942f190751cc60be430485b7164e1c3412384c480731d3c38280250071012629b85f70bae1214300874f0e0a00944948039819a3d04206854b09b500be00585370bee175c24286010a1e01fa005c00b11c600bc0098a59148100be00588e300d201bc0178001002618043a786990af2012401c8a7b11b61d3c34c863b007900e601c8e0b1392168c57140498c021d3c34c8053022a0cac1278048805f18043a786990bb2004c132837f00ba00ba037c00b010a002c009843111c501a6142800a80cf13443cf80f88017009459c800b00ce18043ab87150e9e1ab434c88e3002e00944ab8f990b062b0c3fa8a3c80cf18043a68dff0ea2178c037831b00ce033440f8ddd0b0240da033c02500120702005c00b004a248202dc0251585010601289db14f628f2005c9e51f3e18043a780250bb22ce44648b10800301a400980410016019c27d800b000201041b7860110fe1db4295874f0eae11941c582f90e0a1c547d480ef03d6114c206809109b6137c24b81a31d2202f43ff879a801701a41428001118e23342d488e28003178c03485d911c600041a9824f0c021d3c3ab86990e0a002c38a8e0b210e0c9446285c700b611c4066405b80d20d4c1278292801723cc4ac400180d200042bc8054800301a430087570e2a1d346ff87550dae1d3c38286f1087201041b7802503be021c0228009065a033443f9057103e120417c83970d721adc35d86c90cb602f429c805b0002002c03083d3080101a60128984808300944c28965008218043a7869912e20176763824f019101062bc8055050a18043ab8041119e1c04468404180822592022c57900f50096300874f06ba009201fcfd1138500960228069007e009409083170c02093c3a7871b20fa2c340718b14804b017401f8045014a050400b8b130636255c01285ad011d00fe02e804500d201c405287f1161a2c4c300874d1bfe13f41438b150b12023c01f8774811f1fac06681e902b901c60228317049e2aec3848a3480bb0504300874f0e360174127907d0de21a640228069007a024c51a8b1500e23b1c04f8918810718043a786991d8e0a4202ec8e3008a16940418069008a180418b805d0b3e1694047806905ca2c5404fc0b31575023e4c9864712e50176034804512da18043a885d9019a238c340805d0bb218043a88681008a2aec0228083946a01142a0882f0db101762cf8069062e180418d80df09f61bd45af40458c021d3c378804500aa023c02e8009010501760348f9f00d2023c290808d00ba18043a7809f049e41fc08a837b1f3612dc22d849d015a072a04fc069011e148418d808d008a0b8c16e80ad014e0ad43a2800d096203744a5805501a23f440c789550661023e00b86010e9e1bc402280551ff202fc02e86990a82238c01e808f022a3b2c498846e811f3e6c02e86010e9e1a643a680cd013e3b1c062808f0a8a) (ReplayFast.packedGroup 6 0x463a3870b002100be01480270062032c01780350b9e0c6c3ae8537101a3d0406983b3146100d6014802b0002169c01380310016032c0178273085213ec00085db016a3d046a0840d06ce3854242803e806301940148027005600042d385db0196002c3a3870b005e00dc00784890bd640cc396830d008500be0188035005d00de000802b0052032c01381450a7a00dc3a28730806f000401580290016169c2ed87470e16009c27d8597081a37d40294021801613ec010800f091200a4013802b0002169c2ed803712c23d0201bc065000200ac0c080188043002c0148027085200dc4aa80c10052009c01c8021006214fc0384039800e00a40138357019622cc46b814509a21744055878105fa027201bc0070052032c0138005007220347a082bf084a22cc0a284d10ed61aba017c07d006d00ae01480248023146c311400f805200bc0078285002200040c08064802300a4017800b004e0a147a080010bba103427d85a70082098430180951c29002e03c80cb0052009c008800b00fe15ac041401181a600ac1c3400b8052009c03a803b002205ec33c875d006e0e1c005858b060d00460088ed10109004601480270ed601d401d808100221d7401b850d0015004601480270c3e059c1aa800100ba0044032851d016a1be2008c57706da02d4008407580ea01ec041409f9bee005a027c48f009e104448b404f809e17d43b9404d8a3e167c2ed87190f0610440278373009900a60068028810b01e4042409b80121e9411540978002097c0224093881a3d04032409187ea0f8202ac3d900a9023e1fb8054811b120402a408b88f60152044c3fd00a9021e1ed8054810b13c4066408389e60332040c427019901fe21580cc80f710b406640798362033203ac49f019901c64a4861a80d300242ef86030d4219a45cc884d10461714186838307023d840cf82a50066015c0e681d10c263e5410980e1012e16bc2d8840f0469018e1e3805480bf02d43d7401180aa34f408580630ada20c2004c00d04560024006838b0026017c00085db00d22a3c00b400d80e20034406806517be093c00980010a3a1be2006c00900e201d4003859d17be3f34063817700260284008800d05620e942ea81b8801b004404880ad006e003408280b080eb154403c8000801301c400482dc803b11f402a4009801201c400e8013000201d403cc5a5009501d6406806500021474127804b018600f200ec009049e00cc009800100960dd401e400980e23c8403a8079002600740048d230c0a05fc07b8333006d01e603882dc80eb2f7c03a8071005615e400488f9024e0e1a03ac07500ef004c000407580aa0024066807100ea00cc40680650a3a01dc01e8bdf049e153c39086f712a501de1e4803c80eb15f411540738eee1c5c3b88ec9002d01c615c803300e2015403980130002017c28f804b078e20ca039c2b9045501c62bb80650572004c3bb8001054a00cc2cf8019008e08e412f89ba80d313dc2b78a1c805301a403880090a0a00a4475407180d2004c01980010eee167c02280510d3619d4763406f8d321ab403b40698066004c0008069009501ae0fc80cc80d3005c27e851f0f2201942bb8055208e287c46e400180022cea032c0011679018e0008aac80bf0004095405d8002153202dc00110bd015e000881080a7000453a405180022b22027c001154d01360008b668097000458b4049800224ca022c001148501060008a6a8067000459f402f80022812012c00113c1008e0008926803f0004504401b800223f200cc001131100560008946801f00044cd400b8c4e0332001c49901990006007800300363e7c000800b00b500062f18025002a000459b8803162228f430087091772055c3aa874d206e097412886fb00320e3c1c8801f002e1e2471f843d088a11fc11a84910a4e0f741d8401f89fa005a00dc003050a002c300874f0d320004020805a8017002c007c2850005002e00f801b001e0054000826d06ce002c803883108120662005c01f0036002c001826d002a008c015c5d30b31008e1c08387052a2da40d681b10506076c46f401f8006002c15c8bdf00e6075a00dc003011a0c6c00580150002008c0159007057e0af400f81b10e46277c1c5839b0eda13dc11484f10036187c215874b00ae3b7c418401f803e00540128003001e18043a787050056401c18d854b0eda0e2c1c1819f035201247ba8bad1502049200fc02500160054001800f0c021d3c382801f00560afc803808d0636152c3b6838b0706067c0d480490cc2186200fc0250016000c046801f006612342a58ff2805718043a7870500160c6c0018387033e06b40d880cd0b32166c2af85d1081a3dd47a7803c80470234044400f802a15ec04d8003801e18043ab87150e9e1a64012801510e2008c00182cb001615f40158b3710062b0c5938ec7049e03c481b815709fa255c2c785ab1f3238f417c823e8057002c01580030f820e2c012887a805700940354023801e009451e400f8026000e011826d01e2000c012801514fe1f44537800f07ea0572007c00f0047002c1aa80031346008c087800a804700542bc8055000618043a686fb0046238c2d48a5b14a621244b44023800615e402a800b0c021d5c38a857d004603340f484fb11ba2952011c02f0015000e00080030046011412c802b004a))) (q (q (ReplayFast.packedGroup 5 0x14400b800500de1bf420d806a800b00040088061000a011400a801b003e001c03787110ee2005c02a808709fa3b241f485130a2a0e3c047823f09561ce200fc0450002012c11d8018803700140058050802b000402281470049003e13081ce800b003c00680050002176c0228023009601442d283110022005c5cc82f3022a046c0018026801f009400f800500ba00042ed80110042005402487350e321d7c3468e491ca2006c130802f064a00b46fb850320620c541898443001e1d241b2402d84c2036a010c0050096007c002805d0002176c00880990042018c1e187350c061d7c38f86e30cd23944018844d08c200b40e98115013e03d2018c0010bb6001402e801100421c5c38886030cd21cd438f83c300c6026400f8467087600b40e981150a2e03d2016c0610bb607ac00c8d2f04b602447d58297042e1b3c1734021800a017400085db0042006200fc00500ba01ca002c0050022001c00f808f005a009400085a7016a154a016c0050e3a00042ed835b0049007e0028011000e00040228147003e021c032802d13c602d4023402d803e3d042068b5d010100160168011000e005c011808700ca004400b80450002006404b83791d8e00cc34b8e5110b60012015c0110006176c051808309ee0204759859f00650016002802a805f000c227402b8006020444080298102000c05d4011807a0044014866f002d004602280290022009400680510056016c358402b8022009401e8f9f0056012a008c045043600a4017801100a21a6c53d8018805f00f410d802900b61d1c37b8fbd002d00ae1e580768043096c0c0806d01260082014c02b005216a401240298052012a015c0290096169403b4029805200ac00085a7004900ae015802d801a0142015c017007a00ac7cf802280571cf40224029850a00ac0228017007a00a4011402b805600cc2d1800d004900ae2bc84cd0026363c06a802d005615d40328087002d00b60408f8a805713ec2148de68053048c02c8050801b004c006800900520004019859f008a00f402d8244801300240098001001a00cc2cf85db0052000c022822b0e8e012c01180170e2a01a42e48115004f12cc07f801d803a1912004c09b001200ac18d8381054a009c0cf801300020034019804b0b3e16e2015c0450026000400680330a3e167c2ed822b009e005a013c00d00660024009800120a20e1402282a504560132010c0f300650046142800a801f177c30180950059002e0158001005e002c00785a70272176c47d84fb0e8e1c54016819f1f8205ea007c0290016009c01580010b4e003c010805f0b4e176c0084021801e008400083cb0095) (ReplayFast.packedGroup 3 0x16a400e85790001000e0088003096e12c40038066800b000400880070b0a374461980891bc9000600f80050002176c004800b002e00942d3800e8017003400484fb0016001400b802300a2123c2f6820d0985002600080110006005400480450e62009200ac04500a2002c0088003000e000400a8391071e015c00b8023003600cc04080290106304407a401b8bda0c442ed851f0b3e191481086b11c220234045825704c6045c2488234802b000400a85ed002d00562ed80110056067c42086b30ef2180c306859f09ee00a4019400b80160112007c7190dfe106a005c00b00a2000400a800f0049005600880070016)) (q (ReplayFast.packedGroup 1 0x2001c0010012012c0088007008a177c01280170aea000c03289550032140c214808704b203946d48de71a8600cc5178004801301142ef8025002e) (ReplayFast.packedGroup 0 0x30026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27520 : (runProg 6 (evenMask 217) (s27520,get4 s27520 0) p27520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h46 h48 h63 h64 h84 h90 h98 h107 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u128 (R u120 (R u116 Z2909 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2921 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2922 116) 120) 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4439 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z740 71),Z5272,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6813 u104 104),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R Z192 u84 84),(R (R Z4797 u90 90) u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z938,(R Z5404 u90 90),Z938,Z938⟩,⟨(R u48 Z2048 48),(R Z6998 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3519⟩,⟨⟨(R u1 Z398 1),Z4958,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5590 u32 32) u96 96),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7378 u104 104),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3722⟩,⟨⟨Z581,(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),Z581,Z581⟩,⟨(R (R Z1495 u94 94) u125 125),Z5764,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2722,(R (R (R Z7693 u28 28) u44 44) u88 88),Z2722,Z2722⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4482,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u112 112),(R Z5319 u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1900,(R Z6848 u98 98),Z1900,Z1900⟩,Z3333⟩,⟨⟨Z272,Z4839,Z272,Z272⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5439 u32 32) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z7082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570⟩,⟨⟨Z457,(R (R Z4985 u32 32) u96 96),Z457,Z457⟩,⟨(R u121 Z1279 121),(R (R Z5613 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2515 57),(R Z7469 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨Z609,(R Z5193 u90 90),Z609,Z609⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5826 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2780 62),(R (R Z7745 u28 28) u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4641 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1930,Z6885,Z1930,Z1930⟩,Z3384⟩,⟨⟨(R u71 Z319 71),Z4877,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R (R Z5513 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2209,Z7155,Z2209,Z2209⟩,Z3620⟩,⟨⟨(R Z490 u90 90),(R Z5023 u107 107),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1373,Z5653,Z1373,Z1373⟩,⟨Z2560,(R Z7528 u28 28),Z2560,Z2560⟩,Z3833⟩,⟨⟨Z651,Z5218,Z651,Z651⟩,⟨Z1717,(R Z6727 u44 44),Z1717,Z1717⟩,⟨(R u57 Z2941 57),Z7776,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4770,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R Z5373 u90 90) u107 107),Z882,Z882⟩,⟨(R u7 Z1984 7),Z6911,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3451⟩,⟨⟨(R u7 Z336 7),Z4927,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5546,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7266 u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3670⟩,⟨⟨(R Z541 u107 107),(R Z5069 u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1392,(R Z5715 u124 124),Z1392,Z1392⟩,⟨(R Z2635 u52 52),(R Z7601 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3874⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5245 u32 32) u96 96) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1788,(R Z6760 u44 44),Z1788,Z1788⟩,⟨Z3018,(R Z7822 u119 119),Z3018,Z3018⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4450 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R Z5283 u107 107) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1864 116),(R (R Z6829 u28 28) u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4815,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z954,(R (R Z5418 u32 32) u96 96),Z954,Z954⟩,⟨(R u57 Z2089 57),(R Z7031 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3525⟩,⟨⟨(R u65 Z424 65),(R (R Z4966 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z5596 u32 32) u96 96) u124 124),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7413 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3738⟩,⟨⟨Z585,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z585,Z585⟩,⟨(R Z1499 u125 125),(R Z5777 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2732,(R (R (R Z7707 u88 88) u98 98) u104 104),Z2732,Z2732⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1908,(R (R Z6858 u98 98) u104 104),Z1908,Z1908⟩,Z3351⟩,⟨⟨Z290,(R Z4850 u107 107),Z290,Z290⟩,⟨Z1044,Z5467,Z1044,Z1044⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7097 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3579⟩,⟨⟨Z462,Z4991,Z462,Z462⟩,⟨(R Z1312 u28 28),(R (R (R Z5620 u32 32) u96 96) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2522 57),(R Z7483 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3801⟩,⟨⟨Z628,(R (R Z5199 u90 90) u107 107),Z628,Z628⟩,⟨Z1659,(R Z5858 u124 124),Z1659,Z1659⟩,⟨(R u62 Z2792 62),(R Z7751 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4736,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z5354 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1943,Z6889,Z1943,Z1943⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R (R Z4905 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1075,Z1075⟩,⟨(R Z2214 u44 44),(R (R Z7169 u44 44) u119 119),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3635⟩,⟨⟨Z499,Z5030,Z499,Z499⟩,⟨Z1377,Z5668,Z1377,Z1377⟩,⟨Z2579,(R Z7568 u28 28),Z2579,Z2579⟩,Z3840⟩,⟨⟨Z657,Z5225,Z657,Z657⟩,⟨Z1726,Z6735,Z1726,Z1726⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7787 u44 44) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4277 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R Z5378 u90 90),Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z6927 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3458⟩,⟨⟨(R u7 Z340 7),(R Z4935 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5555 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2336,(R Z7278 u104 104),Z2336,Z2336⟩,Z3690⟩,⟨⟨Z546,(R (R Z5083 u84 84) u90 90),Z546,Z546⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5726,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u116 Z2647 116),(R Z7613 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3878⟩,⟨⟨(R u7 Z710 7),Z5253,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R Z6785 u98 98),Z1797,Z1797⟩,⟨(R u57 Z3022 57),(R (R Z7829 u44 44) u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4423 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z5299,Z758,Z758⟩,⟨Z1879,(R (R Z6835 u44 44) u88 88),Z1879,Z1879⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4827 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z966 u84 84),(R Z5429 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2097 57),(R Z7060 u98 98),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3545⟩,⟨⟨(R u65 Z431 65),Z4973,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2463 48),(R Z7446 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3759⟩,⟨⟨Z590,(R Z5140 u84 84),Z590,Z590⟩,⟨(R u63 Z1569 63),(R Z5791 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2744 u61 61),(R (R Z7727 u44 44) u88 88),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R Z5336 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1920,(R Z6865 u44 44),Z1920,Z1920⟩,Z3357⟩,⟨⟨Z294,Z4855,Z294,Z294⟩,⟨Z1051,(R Z5477 u107 107),Z1051,Z1051⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z7133 u28 28) u44 44),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3595⟩,⟨⟨Z473,Z5008,Z473,Z473⟩,⟨Z1358,(R (R Z5627 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u121 Z2538 121),(R Z7497 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3808⟩,⟨⟨Z635,(R (R Z5206 u90 90) u124 124),Z635,Z635⟩,⟨Z1680,(R Z6557 u28 28),Z1680,Z1680⟩,⟨(R u63 Z2840 63),(R Z7756 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4742 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z866,(R (R Z5361 u90 90) u124 124),Z866,Z866⟩,⟨(R Z1950 u46 46),(R Z6893 u98 98),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3425⟩,⟨⟨(R u71 Z328 71),(R (R Z4912 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1083,Z5534,Z1083,Z1083⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7217 u28 28),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3647⟩,⟨⟨Z515,(R Z5045 u124 124),Z515,Z515⟩,⟨Z1384,Z5694,Z1384,Z1384⟩,⟨Z2585,(R Z7588 u28 28),Z2585,Z2585⟩,Z3860⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5235 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,Z6741,Z1735,Z1735⟩,⟨(R u121 Z2961 121),(R Z7800 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4785 u90 90),Z162,Z162⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5385 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6961 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3488⟩,⟨⟨(R u7 Z344 7),(R Z4942 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5564 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7299 u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3708⟩,⟨⟨Z557,(R (R (R Z5102 u32 32) u84 84) u96 96),Z557,Z557⟩,⟨Z1461,Z5739,Z1461,Z1461⟩,⟨Z2659,(R Z7636 u88 88),Z2659,Z2659⟩,Z3882⟩,⟨⟨(R u7 Z719 7),(R Z5259 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u107 107),(R Z6796 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3032 57),(R (R Z7843 u44 44) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u32 32),(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1895,(R (R Z6843 u28 28) u104 104),Z1895,Z1895⟩,Z3323⟩,⟨⟨Z267,(R (R Z4832 u32 32) u96 96),Z267,Z267⟩,⟨Z971,(R (R (R Z5434 u32 32) u96 96) u107 107),Z971,Z971⟩,⟨(R u121 Z2115 121),(R Z7074 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3564⟩,⟨⟨Z450,(R (R Z4980 u32 32) u96 96),Z450,Z450⟩,⟨(R u57 Z1250 57),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z7457 u44 44),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,Z3774⟩,⟨⟨Z594,(R Z5153 u84 84),Z594,Z594⟩,⟨Z1590,(R Z5803 u107 107),Z1590,Z1590⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z7741 u28 28) u98 98),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4590 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,(R Z6878 u44 44),Z1924,Z1924⟩,Z3375⟩,⟨⟨(R u7 Z304 7),Z4864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5509 u32 32) u96 96),Z1058,Z1058⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7146 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3609⟩,⟨⟨Z484,Z5016,Z484,Z484⟩,⟨(R Z1365 u28 28),(R (R Z5639 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R (R Z7518 u44 44) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨Z644,Z5212,Z644,Z644⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2935 57),(R (R Z7767 u28 28) u119 119),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z88,Z4747,Z88,Z88⟩,⟨Z875,(R Z5367 u90 90),Z875,Z875⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6897 u44 44),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3441⟩,⟨⟨(R u71 Z332 71),Z4923,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1102 u30 30),(R Z5540 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2313,(R (R Z7253 u28 28) u44 44),Z2313,Z2313⟩,Z3661⟩,⟨⟨Z522,(R (R Z5057 u84 84) u90 90),Z522,Z522⟩,⟨Z1388,Z5709,Z1388,Z1388⟩,⟨Z2613,(R (R Z7592 u28 28) u104 104),Z2613,Z2613⟩,Z3864⟩,⟨⟨Z683,(R (R Z5239 u32 32) u96 96),Z683,Z683⟩,⟨Z1770,(R Z6754 u28 28),Z1770,Z1770⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7812 u44 44) u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4791 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z919,(R Z5392 u90 90),Z919,Z919⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6994 u28 28),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3505⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z4947 u90 90),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u7 Z1149 7),(R Z5582 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2402 48),(R Z7322 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3715⟩,⟨⟨Z576,(R (R Z5113 u84 84) u124 124),Z576,Z576⟩,⟨Z1484,(R Z5753 u107 107),Z1484,Z1484⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7656 u44 44),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3886⟩,⟨⟨(R u7 Z725 7),(R Z5266 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6803,Z1822,Z1822⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4445 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z5273,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1852 116),(R Z6814 u44 44),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4800 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R (R Z5406 u90 90) u124 124),Z940,Z940⟩,⟨(R Z2053 u56 56),Z7002,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3521⟩,⟨⟨(R u65 Z415 65),Z4960,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1194,(R (R Z5592 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u63 Z2413 63),(R Z7392 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3733⟩,⟨⟨Z582,(R (R (R Z5119 u32 32) u84 84) u96 96),Z582,Z582⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5766 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2723,(R (R Z7694 u28 28) u88 88),Z2723,Z2723⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4490,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5321 u90 90),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1902,Z6849,Z1902,Z1902⟩,Z3337⟩,⟨⟨Z286,Z4841,Z286,Z286⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2131 u107 107),(R Z7084 u88 88),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3572⟩,⟨⟨Z459,(R (R Z4986 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2516 57),(R Z7470 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3784⟩,⟨⟨Z620,(R (R (R Z5195 u32 32) u90 90) u96 96),Z620,Z620⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5830 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2781 62),(R (R (R Z7747 u28 28) u98 98) u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4642 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6886,Z1931,Z1931⟩,Z3385⟩,⟨⟨(R u71 Z320 71),Z4879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,(R (R Z5515 u32 32) u96 96),Z1072,Z1072⟩,⟨(R Z2210 u44 44),(R Z7158 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3627⟩,⟨⟨(R Z491 u90 90),(R Z5024 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1374,Z5657,Z1374,Z1374⟩,⟨Z2566,Z7549,Z2566,Z2566⟩,Z3835⟩,⟨⟨Z652,(R Z5220 u124 124),Z652,Z652⟩,⟨Z1718,Z6732,Z1718,Z1718⟩,⟨(R u57 Z2945 57),(R Z7777 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4771 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R Z5374 u90 90),Z884,Z884⟩,⟨(R u7 Z1986 7),(R Z6912 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3452⟩,⟨⟨(R u7 Z337 7),(R Z4928 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5547,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R Z2321 u61 61),(R (R Z7267 u98 98) u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3675⟩,⟨⟨(R Z543 u107 107),(R (R Z5071 u84 84) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1393,(R Z5719 u107 107),Z1393,Z1393⟩,⟨(R Z2637 u52 52),(R Z7605 u98 98),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3875⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5247,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1790,Z6764,Z1790,Z1790⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7823 u44 44) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4453 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z749 71),Z5286,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z6831 u88 88) u98 98),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4822,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,Z5423,Z958,Z958⟩,⟨(R u57 Z2091 57),(R (R Z7033 u44 44) u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3528⟩,⟨⟨(R u65 Z427 65),Z4967,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5598 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7420,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3739⟩,⟨⟨Z586,(R Z5128 u84 84),Z586,Z586⟩,⟨Z1553,(R Z5781 u124 124),Z1553,Z1553⟩,⟨Z2735,(R Z7712 u88 88),Z2735,Z2735⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4506 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z5330 u90 90),Z811,Z811⟩,⟨Z1911,(R (R Z6859 u44 44) u98 98),Z1911,Z1911⟩,Z3352⟩,⟨⟨Z291,Z4851,Z291,Z291⟩,⟨Z1046,Z5469,Z1046,Z1046⟩,⟨(R Z2161 u46 46),Z7104,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3589⟩,⟨⟨Z464,Z4998,Z464,Z464⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5621 u32 32) u96 96) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2524 57),(R (R Z7485 u44 44) u119 119),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3803⟩,⟨⟨Z629,(R Z5200 u90 90),Z629,Z629⟩,⟨(R u1 Z1663 1),(R Z5864 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2795 u56 56),(R (R Z7753 u28 28) u119 119),(R Z2795 u56 56),(R Z2795 u56 56)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5355 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u46 46),(R Z6890 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z5522,Z1076,Z1076⟩,⟨Z2283,(R Z7192 u28 28),Z2283,Z2283⟩,Z3642⟩,⟨⟨Z500,Z5032,Z500,Z500⟩,⟨Z1378,(R Z5670 u124 124),Z1378,Z1378⟩,⟨(R Z2581 u52 52),(R (R Z7578 u28 28) u88 88),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3854⟩,⟨⟨Z663,Z5229,Z663,Z663⟩,⟨Z1729,(R Z6737 u88 88),Z1729,Z1729⟩,⟨(R u121 Z2955 121),(R Z7791 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5380 u90 90) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6938 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3469⟩,⟨⟨(R u7 Z341 7),(R Z4937 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5557 u107 107) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2339,(R (R Z7283 u44 44) u104 104),Z2339,Z2339⟩,Z3691⟩,⟨⟨Z547,(R (R Z5084 u84 84) u90 90),Z547,Z547⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5727,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u116 Z2648 116),(R (R Z7623 u44 44) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3879⟩,⟨⟨(R u7 Z713 7),Z5254,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u107 107),Z6786,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7831 u119 119),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z762 48),(R Z5301 u124 124),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1883,(R Z6839 u28 28),Z1883,Z1883⟩,Z3318⟩,⟨⟨Z247,(R (R Z4828 u32 32) u96 96),Z247,Z247⟩,⟨(R Z967 u84 84),(R (R Z5431 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2099 57),Z7061,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3546⟩,⟨⟨Z436,Z4975,Z436,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R Z7449 u28 28) u44 44),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,Z3760⟩,⟨⟨Z591,(R Z5144 u84 84),Z591,Z591⟩,⟨(R u63 Z1571 63),(R Z5792 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2745 u61 61),(R (R (R Z7729 u44 44) u88 88) u119 119),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1921,Z6866,Z1921,Z1921⟩,Z3359⟩,⟨⟨Z295,Z4860,Z295,Z295⟩,⟨Z1053,Z5482,Z1053,Z1053⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7134 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3596⟩,⟨⟨Z477,(R Z5010 u124 124),Z477,Z477⟩,⟨Z1361,(R (R Z5628 u32 32) u96 96),Z1361,Z1361⟩,⟨(R u121 Z2541 121),(R Z7502 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3809⟩,⟨⟨Z637,Z5208,Z637,Z637⟩,⟨(R u65 Z1698 65),(R Z6689 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2842 63),(R (R (R Z7759 u28 28) u44 44) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4743,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z868,(R Z5363 u90 90),Z868,Z868⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z6894,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,Z3427⟩,⟨⟨(R u71 Z329 71),(R Z4917 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5536,Z1088,Z1088⟩,⟨(R (R Z2294 u112 112) u124 124),Z7224,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3649⟩,⟨⟨Z517,Z5047,Z517,Z517⟩,⟨Z1385,(R Z5696 u124 124),Z1385,Z1385⟩,⟨(R Z2586 u52 52),(R (R Z7589 u28 28) u98 98),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3861⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5236 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1737,(R Z6743 u104 104),Z1737,Z1737⟩,⟨(R u121 Z2962 121),(R (R (R Z7808 u44 44) u98 98) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4786 u32 32) u90 90) u96 96),Z163,Z163⟩,⟨(R Z915 u90 90),(R (R Z5386 u90 90) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),Z6975,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498⟩,⟨⟨(R u71 Z361 71),(R (R Z4943 u90 90) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5573,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7300,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3710⟩,⟨⟨Z573,(R Z5104 u84 84),Z573,Z573⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5741 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2665 u119 119),(R Z7643 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3883⟩,⟨⟨(R u7 Z720 7),Z5260,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),Z6799,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3033 57),(R (R Z7850 u44 44) u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z785,(R Z5315 u90 90),Z785,Z785⟩,⟨Z1897,(R (R Z6844 u28 28) u44 44),Z1897,Z1897⟩,Z3326⟩,⟨⟨Z268,(R (R Z4834 u32 32) u96 96),Z268,Z268⟩,⟨Z973,(R (R Z5435 u32 32) u96 96),Z973,Z973⟩,⟨(R u121 Z2117 121),Z7075,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3566⟩,⟨⟨Z452,(R (R Z4981 u32 32) u96 96),Z452,Z452⟩,⟨(R u121 Z1274 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2507,Z7458,Z2507,Z2507⟩,Z3776⟩,⟨⟨Z597,(R (R Z5155 u84 84) u124 124),Z597,Z597⟩,⟨Z1591,(R (R Z5805 u107 107) u124 124),Z1591,Z1591⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7742 u28 28) u98 98),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4597 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R (R Z6880 u44 44) u119 119),Z1925,Z1925⟩,Z3378⟩,⟨⟨(R u7 Z308 7),(R Z4868 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,(R (R Z5510 u32 32) u96 96),Z1060,Z1060⟩,⟨Z2200,(R (R Z7147 u98 98) u104 104),Z2200,Z2200⟩,Z3610⟩,⟨⟨(R Z487 u90 90),Z5017,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1369,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1369,Z1369⟩,⟨(R u121 Z2548 121),(R Z7524 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨Z646,(R Z5213 u107 107),Z646,Z646⟩,⟨(R u65 Z1704 65),(R Z6721 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2936 57),(R Z7769 u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4749 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,(R Z5368 u90 90),Z877,Z877⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z6898,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,Z3443⟩,⟨⟨(R u71 Z333 71),(R (R Z4924 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R Z5542 u107 107),Z1108,Z1108⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7254 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z525,(R Z5059 u84 84),Z525,Z525⟩,⟨Z1389,Z5711,Z1389,Z1389⟩,⟨Z2630,(R (R Z7593 u28 28) u44 44),Z2630,Z2630⟩,Z3866⟩,⟨⟨Z689,(R (R Z5241 u32 32) u96 96),Z689,Z689⟩,⟨Z1773,(R Z6756 u98 98),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7814 u44 44) u98 98) u119 119),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨Z189,(R Z4793 u90 90),Z189,Z189⟩,⟨Z924,(R Z5393 u90 90),Z924,Z924⟩,⟨(R u48 Z2035 48),(R Z6995 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3506⟩,⟨⟨Z387,(R Z4948 u90 90),Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R Z5587 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z7358 u28 28) u44 44),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3716⟩,⟨⟨Z578,(R (R (R Z5115 u32 32) u84 84) u96 96),Z578,Z578⟩,⟨Z1485,(R Z5755 u107 107),Z1485,Z1485⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),Z7667,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z5268 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R Z6808 u28 28),Z1825,Z1825⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z4435 u32 32) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4446 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z5275 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1853,Z6815,Z1853,Z1853⟩,(R u63 Z3228 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4802,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R (R Z5410 u90 90) u124 124),Z942,Z942⟩,⟨Z2083,(R Z7005 u44 44),Z2083,Z2083⟩,Z3522⟩,⟨⟨(R u65 Z418 65),Z4962,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),(R (R Z5593 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7394 u44 44) u119 119),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3735⟩,⟨⟨Z583,(R (R (R Z5121 u32 32) u84 84) u96 96),Z583,Z583⟩,⟨(R (R Z1497 u94 94) u125 125),Z5774,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2725,(R Z7698 u88 88),Z2725,Z2725⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5323 u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1903,(R Z6851 u104 104),Z1903,Z1903⟩,Z3339⟩,⟨⟨Z288,(R Z4847 u124 124),Z288,Z288⟩,⟨Z1023,Z5460,Z1023,Z1023⟩,⟨Z2136,Z7092,Z2136,Z2136⟩,Z3574⟩,⟨⟨Z460,(R (R Z4987 u32 32) u96 96),Z460,Z460⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5617 u32 32) u96 96) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),Z7471,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨Z621,(R Z5197 u90 90),Z621,Z621⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5833 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2789 62),(R (R Z7749 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4643 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z5352 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,Z6887,Z1936,Z1936⟩,Z3386⟩,⟨⟨(R u71 Z321 71),Z4890,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,(R (R Z5516 u32 32) u96 96),Z1073,Z1073⟩,⟨(R Z2212 u44 44),(R (R Z7163 u44 44) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3632⟩,⟨⟨(R Z492 u90 90),(R Z5025 u107 107),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1375,Z5659,Z1375,Z1375⟩,⟨Z2567,(R Z7561 u44 44),Z2567,Z2567⟩,Z3837⟩,⟨⟨Z653,(R (R Z5222 u32 32) u96 96),Z653,Z653⟩,⟨Z1723,Z6733,Z1723,Z1723⟩,⟨(R u57 Z2946 57),(R Z7778 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4773,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,(R Z5376 u90 90),Z887,Z887⟩,⟨(R u7 Z1987 7),(R Z6924 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3454⟩,⟨⟨(R u7 Z338 7),Z4931,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5549 u124 124),Z1129,Z1129⟩,⟨Z2332,(R Z7273 u104 104),Z2332,Z2332⟩,Z3677⟩,⟨⟨(R Z544 u107 107),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5721 u107 107),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u116 Z2642 116),(R (R Z7607 u98 98) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3876⟩,⟨⟨Z705,Z5250,Z705,Z705⟩,⟨Z1791,(R Z6775 u44 44),Z1791,Z1791⟩,⟨(R u57 Z3020 57),(R Z7824 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4454 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z5288,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z6832 u88 88),Z1871,Z1871⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4824 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,Z5425,Z961,Z961⟩,⟨(R u57 Z2093 57),(R Z7043 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),Z4968,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R (R Z5599 u32 32) u96 96) u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7444 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3756⟩,⟨⟨Z587,(R (R Z5136 u84 84) u124 124),Z587,Z587⟩,⟨(R u63 Z1566 63),(R Z5784 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2740 u61 61),(R (R Z7713 u88 88) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4514,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5331 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z6860 u98 98),Z1914,Z1914⟩,Z3353⟩,⟨⟨Z292,Z4853,Z292,Z292⟩,⟨Z1049,(R Z5473 u107 107),Z1049,Z1049⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7128 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3591⟩,⟨⟨Z467,Z5006,Z467,Z467⟩,⟨Z1341,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),Z1341,Z1341⟩,⟨Z2530,(R Z7491 u28 28),Z2530,Z2530⟩,Z3805⟩,⟨⟨Z631,(R Z5202 u90 90),Z631,Z631⟩,⟨(R u1 Z1666 1),Z6073,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2836 63),(R (R Z7754 u28 28) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4738 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5358 u90 90),Z859,Z859⟩,⟨(R Z1948 u46 46),(R Z6891 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3422⟩,⟨⟨(R u71 Z326 71),(R Z4910 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5530 u124 124),Z1077,Z1077⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7198 u44 44),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3644⟩,⟨⟨Z503,(R Z5034 u124 124),Z503,Z503⟩,⟨Z1379,(R Z5672 u107 107),Z1379,Z1379⟩,⟨(R Z2582 u52 52),(R Z7581 u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3858⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5231,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1732,(R Z6738 u28 28),Z1732,Z1732⟩,⟨(R u121 Z2956 121),(R (R Z7793 u44 44) u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨Z160,Z4779,Z160,Z160⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5382 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3471⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5560,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7287 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3696⟩,⟨⟨Z548,(R (R (R Z5086 u84 84) u90 90) u124 124),Z548,Z548⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z5728,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u116 Z2649 116),(R Z7627 u44 44),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3880⟩,⟨⟨(R u7 Z714 7),(R Z5256 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R Z6788 u104 104),Z1814,Z1814⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7837 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z771 48),(R Z5305 u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1893,(R (R Z6840 u28 28) u98 98),Z1893,Z1893⟩,Z3319⟩,⟨⟨Z263,(R (R (R Z4829 u32 32) u96 96) u107 107),Z263,Z263⟩,⟨(R Z968 u84 84),(R (R Z5432 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2100 57),(R Z7063 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3550⟩,⟨⟨Z440,(R Z4977 u124 124),Z440,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z7450 u28 28),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,Z3762⟩,⟨⟨Z592,(R (R Z5146 u84 84) u124 124),Z592,Z592⟩,⟨(R u63 Z1572 63),(R (R Z5794 u107 107) u124 124),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2764,(R (R Z7737 u28 28) u44 44),Z2764,Z2764⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1922,(R (R Z6874 u44 44) u104 104),Z1922,Z1922⟩,Z3372⟩,⟨⟨Z296,Z4862,Z296,Z296⟩,⟨Z1054,(R Z5486 u124 124),Z1054,Z1054⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z7136 u28 28) u119 119),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3606⟩,⟨⟨Z479,Z5013,Z479,Z479⟩,⟨(R Z1363 u28 28),(R (R (R Z5630 u32 32) u96 96) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3817⟩,⟨⟨Z638,(R (R Z5209 u32 32) u96 96),Z638,Z638⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2843 63),(R (R Z7763 u28 28) u44 44),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4237⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4745,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R (R Z5364 u90 90) u107 107),Z869,Z869⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6895,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,Z3428⟩,⟨⟨(R u71 Z330 71),(R Z4921 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),Z5537,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2295,(R Z7248 u28 28),Z2295,Z2295⟩,Z3651⟩,⟨⟨Z518,(R Z5049 u124 124),Z518,Z518⟩,⟨Z1386,Z5698,Z1386,Z1386⟩,⟨(R u116 Z2590 116),(R Z7590 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3862⟩,⟨⟨Z679,(R (R Z5237 u32 32) u96 96),Z679,Z679⟩,⟨Z1765,(R Z6744 u44 44),Z1765,Z1765⟩,⟨(R u121 Z2963 121),(R (R Z7809 u98 98) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4297 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4787 u90 90),Z164,Z164⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6985 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3501⟩,⟨⟨(R u71 Z362 71),(R Z4944 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5575 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2347 u125 125),(R Z7302 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3712⟩,⟨⟨Z574,(R Z5109 u84 84),Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5745 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7648 u28 28) u44 44),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3884⟩,⟨⟨(R u7 Z722 7),Z5262,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z6801 u104 104),Z1818,Z1818⟩,(R u57 Z3034 57),(R (R Z4430 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,(R Z5316 u90 90),Z795,Z795⟩,⟨Z1898,(R Z6845 u28 28),Z1898,Z1898⟩,Z3327⟩,⟨⟨Z269,(R (R (R Z4836 u32 32) u96 96) u124 124),Z269,Z269⟩,⟨Z976,(R (R Z5437 u32 32) u96 96),Z976,Z976⟩,⟨(R u121 Z2119 121),(R Z7077 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3568⟩,⟨⟨Z453,(R (R (R Z4982 u32 32) u96 96) u107 107),Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),(R Z7461 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨Z598,(R (R Z5161 u84 84) u107 107),Z598,Z598⟩,⟨(R Z1600 u96 96),(R (R Z5809 u107 107) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z7743 u28 28) u98 98) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4606 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,(R Z6882 u119 119),Z1927,Z1927⟩,Z3380⟩,⟨⟨(R u7 Z317 7),(R Z4870 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R (R Z5511 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2204,(R Z7153 u104 104),Z2204,Z2204⟩,Z3611⟩,⟨⟨Z488,(R Z5019 u124 124),Z488,Z488⟩,⟨Z1370,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1370,Z1370⟩,⟨(R u121 Z2550 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3825⟩,⟨⟨Z647,Z5214,Z647,Z647⟩,⟨(R Z1706 u98 98),(R Z6723 u98 98),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u57 Z2939 57),(R (R Z7771 u98 98) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,(R Z5369 u90 90),Z878,Z878⟩,⟨Z1977,(R Z6900 u119 119),Z1977,Z1977⟩,Z3445⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5543,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7256 u28 28) u119 119),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z531,(R (R (R Z5060 u32 32) u84 84) u96 96),Z531,Z531⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,Z3868⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5242 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1779,Z6757,Z1779,Z1779⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7816 u98 98) u119 119),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4794 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z926,(R (R Z5395 u90 90) u124 124),Z926,Z926⟩,⟨(R u48 Z2041 48),(R (R Z6996 u28 28) u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3512⟩,⟨⟨(R u1 Z389 1),(R (R Z4950 u90 90) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5588 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7359 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3718⟩,⟨⟨Z579,(R (R (R Z5116 u32 32) u84 84) u96 96),Z579,Z579⟩,⟨Z1487,(R Z5757 u107 107),Z1487,Z1487⟩,⟨Z2719,(R Z7668 u104 104),Z2719,Z2719⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z736 71),Z5269,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1831,(R Z6810 u98 98),Z1831,Z1831⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4447 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z5281 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1854 116),(R Z6824 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4813 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z5413 u90 90) u124 124),Z943,Z943⟩,⟨(R u57 Z2086 57),(R Z7017 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R Z4964 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R (R Z5594 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7408,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3737⟩,⟨⟨Z584,(R (R (R Z5123 u32 32) u84 84) u96 96),Z584,Z584⟩,⟨(R (R Z1498 u94 94) u125 125),Z5775,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2731,(R (R Z7701 u44 44) u88 88),Z2731,Z2731⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4497,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5325 u90 90) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1905,(R Z6852 u44 44),Z1905,Z1905⟩,Z3341⟩,⟨⟨Z289,Z4849,Z289,Z289⟩,⟨Z1032,(R Z5462 u124 124),Z1032,Z1032⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7096 u88 88),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3575⟩,⟨⟨Z461,(R (R (R Z4989 u32 32) u96 96) u124 124),Z461,Z461⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5619 u32 32) u96 96) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2521 57),(R (R Z7479 u44 44) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3789⟩,⟨⟨Z625,(R Z5198 u90 90),Z625,Z625⟩,⟨(R Z1605 u127 127),(R Z5855 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2790 62),(R (R Z7750 u28 28) u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4734,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z5353 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z4904 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R (R Z5517 u32 32) u96 96),Z1074,Z1074⟩,⟨(R Z2213 u44 44),(R Z7167 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3633⟩,⟨⟨Z493,(R (R Z5027 u107 107) u124 124),Z493,Z493⟩,⟨Z1376,(R Z5661 u124 124),Z1376,Z1376⟩,⟨Z2570,(R (R Z7563 u44 44) u119 119),Z2570,Z2570⟩,Z3839⟩,⟨⟨Z654,Z5224,Z654,Z654⟩,⟨Z1724,Z6734,Z1724,Z1724⟩,⟨(R u57 Z2947 57),(R Z7783 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4774,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z5377 u90 90),Z897,Z897⟩,⟨(R u7 Z1990 7),Z6925,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3456⟩,⟨⟨(R u7 Z339 7),Z4933,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5553 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2334,Z7275,Z2334,Z2334⟩,Z3689⟩,⟨⟨(R Z545 u107 107),(R (R Z5077 u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5723 u107 107) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u116 Z2643 116),(R (R Z7608 u44 44) u98 98),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3877⟩,⟨⟨(R u7 Z707 7),Z5252,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R Z6783 u28 28),Z1794,Z1794⟩,⟨(R u57 Z3021 57),(R Z7827 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4422 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4455 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z754,(R Z5290 u124 124),Z754,Z754⟩,⟨Z1877,(R (R Z6834 u88 88) u104 104),Z1877,Z1877⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4826 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z964 u84 84),Z5427,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2095 57),(R Z7049 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),Z4971,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5600 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7445 u28 28) u98 98),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3758⟩,⟨⟨Z588,(R Z5138 u84 84),Z588,Z588⟩,⟨(R u63 Z1568 63),(R Z5790 u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2741 u61 61),(R (R (R Z7723 u44 44) u88 88) u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4554 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5334 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R Z6864 u104 104),Z1919,Z1919⟩,Z3355⟩,⟨⟨Z293,Z4854,Z293,Z293⟩,⟨Z1050,(R Z5475 u107 107),Z1050,Z1050⟩,⟨Z2166,(R (R Z7132 u28 28) u104 104),Z2166,Z2166⟩,Z3593⟩,⟨⟨Z470,Z5007,Z470,Z470⟩,⟨Z1355,(R (R Z5626 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u121 Z2535 121),Z7494,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨Z632,(R Z5204 u90 90),Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z6409 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2839 63),(R (R Z7755 u28 28) u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4740,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z5359 u90 90),Z864,Z864⟩,⟨(R Z1949 u46 46),Z6892,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3424⟩,⟨⟨(R u71 Z327 71),(R Z4911 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5532,Z1082,Z1082⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z7212,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3645⟩,⟨⟨Z514,Z5043,Z514,Z514⟩,⟨Z1381,(R Z5685 u124 124),Z1381,Z1381⟩,⟨(R Z2584 u52 52),(R (R Z7584 u44 44) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3859⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5233 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1734,(R Z6740 u98 98),Z1734,Z1734⟩,⟨(R u121 Z2957 121),(R (R Z7799 u44 44) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4784 u90 90),Z161,Z161⟩,⟨(R Z913 u84 84),(R (R Z5384 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6941 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3472⟩,⟨⟨(R u7 Z343 7),(R Z4941 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5562,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7289 u44 44) u119 119),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3707⟩,⟨⟨Z551,(R (R (R Z5089 u32 32) u84 84) u96 96),Z551,Z551⟩,⟨Z1447,(R Z5730 u124 124),Z1447,Z1447⟩,⟨Z2655,(R (R Z7629 u44 44) u119 119),Z2655,Z2655⟩,Z3881⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),(R Z6789 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7839 u44 44) u119 119),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z773 48),(R Z5308 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1894,(R Z6841 u28 28),Z1894,Z1894⟩,Z3321⟩,⟨⟨Z265,(R (R Z4830 u32 32) u96 96),Z265,Z265⟩,⟨Z969,(R (R Z5433 u32 32) u96 96),Z969,Z969⟩,⟨(R u57 Z2102 57),(R Z7072 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3563⟩,⟨⟨Z446,(R (R Z4979 u32 32) u96 96),Z446,Z446⟩,⟨(R u57 Z1248 57),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R Z7452 u28 28) u119 119),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3763⟩,⟨⟨Z593,(R Z5151 u84 84),Z593,Z593⟩,⟨(R Z1574 u32 32),(R Z5802 u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7738 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4582 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1923,(R Z6875 u104 104),Z1923,Z1923⟩,Z3373⟩,⟨⟨Z298,Z4863,Z298,Z298⟩,⟨Z1056,(R Z5504 u124 124),Z1056,Z1056⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7145 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3608⟩,⟨⟨Z481,Z5015,Z481,Z481⟩,⟨(R Z1364 u28 28),(R (R Z5638 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2544 121),(R Z7515 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3821⟩,⟨⟨Z641,Z5211,Z641,Z641⟩,⟨(R u65 Z1701 65),Z6715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),(R (R (R Z7765 u28 28) u44 44) u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4239⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4746,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z873,(R Z5365 u90 90),Z873,Z873⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z6896 u104 104),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3430⟩,⟨⟨(R u71 Z331 71),Z4922,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1101 u30 30),Z5538,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2310,(R (R Z7249 u28 28) u98 98),Z2310,Z2310⟩,Z3656⟩,⟨⟨Z519,(R Z5052 u124 124),Z519,Z519⟩,⟨Z1387,(R Z5703 u124 124),Z1387,Z1387⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7591 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3863⟩,⟨⟨Z680,(R (R (R Z5238 u32 32) u96 96) u107 107),Z680,Z680⟩,⟨Z1767,Z6745,Z1767,Z1767⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z7811 u98 98) u104 104) u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4790 u90 90) u107 107),Z166,Z166⟩,⟨Z917,(R Z5391 u90 90),Z917,Z917⟩,⟨(R u71 Z2021 71),(R (R Z6993 u28 28) u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3503⟩,⟨⟨(R u71 Z365 71),(R Z4946 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5579 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,(R Z7310 u28 28),Z2401,Z2401⟩,Z3713⟩,⟨⟨Z575,(R Z5111 u84 84),Z575,Z575⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5748 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7649 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3885⟩,⟨⟨(R u7 Z723 7),Z5264,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z6802 u44 44),Z1819,Z1819⟩,(R u121 Z3059 121),(R (R Z4431 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4478 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z805 u96 96),(R Z5317 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1899,(R (R Z6847 u28 28) u119 119),Z1899,Z1899⟩,Z3328⟩,⟨⟨Z270,Z4838,Z270,Z270⟩,⟨Z982,(R (R Z5438 u32 32) u96 96),Z982,Z982⟩,⟨(R u121 Z2126 121),(R Z7078 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569⟩,⟨⟨Z456,(R (R Z4983 u32 32) u96 96),Z456,Z456⟩,⟨(R u121 Z1277 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),(R (R Z7463 u98 98) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨Z599,(R (R Z5181 u84 84) u124 124),Z599,Z599⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5812 u107 107) u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2777 62),(R (R (R Z7744 u28 28) u44 44) u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4614 u107 107) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6884,Z1928,Z1928⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R (R Z4874 u107 107) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1067,Z1067⟩,⟨Z2207,(R Z7154 u44 44),Z2207,Z2207⟩,Z3613⟩,⟨⟨(R Z489 u90 90),(R Z5021 u107 107),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1372,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1372,Z1372⟩,⟨(R u121 Z2551 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨Z650,Z5217,Z650,Z650⟩,⟨Z1714,(R Z6726 u104 104),Z1714,Z1714⟩,⟨(R u57 Z2940 57),(R (R Z7772 u44 44) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4264 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4768 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,(R (R Z5371 u90 90) u124 124),Z879,Z879⟩,⟨(R u7 Z1981 7),(R Z6909 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3446⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5545,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7265 u98 98),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3668⟩,⟨⟨Z540,(R Z5063 u84 84),Z540,Z540⟩,⟨Z1391,Z5713,Z1391,Z1391⟩,⟨(R Z2634 u52 52),(R (R Z7596 u28 28) u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3873⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5243 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1787,(R Z6759 u104 104),Z1787,Z1787⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7819 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4795 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z935,(R Z5403 u90 90),Z935,Z935⟩,⟨(R u48 Z2045 48),(R (R Z6997 u28 28) u44 44),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3517⟩,⟨⟨(R u1 Z392 1),(R (R Z4953 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7370 u98 98),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3719⟩,⟨⟨Z580,(R (R (R Z5117 u32 32) u84 84) u96 96),Z580,Z580⟩,⟨Z1490,Z5762,Z1490,Z1490⟩,⟨Z2720,(R Z7682 u44 44),Z2720,Z2720⟩,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z739 71),Z5271,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6811,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4438 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27520 ok27520)
