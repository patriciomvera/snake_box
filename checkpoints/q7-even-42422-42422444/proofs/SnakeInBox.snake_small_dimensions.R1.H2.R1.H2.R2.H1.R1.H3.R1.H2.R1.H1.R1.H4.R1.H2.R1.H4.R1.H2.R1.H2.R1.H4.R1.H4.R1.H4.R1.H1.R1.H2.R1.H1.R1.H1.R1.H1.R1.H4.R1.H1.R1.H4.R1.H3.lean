import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s31966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85766739034123) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 8633895967397272535068) (lf 12953329823) (lf 12953329823)) (node (lf 4362575905) (lf 105558754000960) (lf 4362575905) (lf 4362575905)) (node (lf 15772442795) (lf 7453277316283856453644) (lf 15772442795) (lf 15772442795))) (node (node (lf 1138699) (lf 837769590141796363) (lf 1138699) (lf 1138699)) (node (lf 97318121808009) (lf 8855256902879259574312) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477220814650114056) (lf 1080983764853276744) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3260675) (lf 7453376400973216923670) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 9060384840) (lf 3288604689) (lf 3288604689)) (node (lf 1433767) (lf 837764093523214380) (lf 1433767) (lf 1433767)) (node (lf 62128917192783) (lf 131948912345184) (lf 62128917192783) (lf 62128917192783)) (node (lf 3440941) (lf 7453367401470543560740) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957988797898440714) (lf 9060515926) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015642742935) (lf 8633995060882726027318) (lf 105015642742935) (lf 105015642742935)) (node (lf 990912328639266970) (lf 7453250292487068925960) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440987))) (node (node (node (lf 1138823) (lf 774711504212951080) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 918820090991411228) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1035933474257272896) (lf 14161584323) (lf 14161584323)) (node (lf 1925351) (lf 6125012668180596998164) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136196747268) (lf 100064618610742) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 8633941009990616088616) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1080976068271833164) (lf 1679437) (lf 1679437)) (node (lf 3293453) (lf 7674593216869081333786) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 128649974579211) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 981879282807144492) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422757008) (lf 792723702625468452) (lf 131955422757008) (lf 131955422757008)) (node (lf 3359035) (lf 7674728331454972461094) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 9060515936) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 8855419040162426601526) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 8191264170624869285896) (lf 122610177917086) (lf 122610177917086)) (lf 3424613))) (node (node (node (lf 1409392645) (lf 92368305684520) (lf 1409392645) (lf 1409392645)) (node (lf 94569275629700) (lf 1080949679992766492) (lf 94569275629700) (lf 94569275629700)) (node (lf 55531042086981) (lf 1080969471202164800) (lf 55531042086981) (lf 55531042086981)) (node (lf 16174948529) (lf 7453367392674450538516) (lf 16174948529) (lf 16174948529))) (node (node (lf 647185) (lf 981886979388424203) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 981877083783987240) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1053962166686400596) (lf 130306155323533) (lf 130306155323533)) (node (lf 3326231) (lf 7305649331493499338784) (lf 3326231) (lf 3326231))) (node (node (lf 10182981046450943836164) (lf 1035940073541779532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855301943827497320592) (lf 1080958476085805100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531270608053633044) (lf 7674476113383164837896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227973) (lf 7453367408067613327408) (lf 3227973) (lf 3227973))) (node (node (lf 990879889489084556) (lf 131950724382820) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124077) (lf 918836583665827898) (lf 4094124077) (lf 4094124077)) (node (lf 1603336999258325028) (lf 5903633720499123699724) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441009))) (node (node (node (lf 188423) (lf 918828891312324652) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 774711500656181288) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630151012419) (lf 119852807913544) (lf 56630151012419) (lf 56630151012419)) (node (lf 7986667575) (lf 7453223278585886048278) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 105562445086784) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 92365688406056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 128649974775894) (lf 14027448523) (lf 14027448523)) (node (lf 3277089) (lf 8191264183819008819232) (lf 3277089) (lf 3277089))) (node (node (lf 10805764233) (lf 9060515924) (lf 10805764233) (lf 10805764233)) (node (lf 499749) (lf 864791190456238134) (lf 499749) (lf 499749)) (node (lf 12765696389844703002698) (lf 6125039683181291503624) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3539277) (lf 8191291226307494019142) (lf 3539277) (lf 3539277))) (node (node (lf 14966595743) (lf 756690506016423964) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 102261292957754) (lf 106115691405495) (lf 106115691405495)) (node (lf 15503777959) (lf 7305631306099873546252) (lf 15503777959) (lf 15503777959)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 85767544340491) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 837755299040804892) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 105559827742784) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177963) (lf 7674728317161321299980) (lf 16175177963) (lf 16175177963))) (node (node (lf 614411) (lf 100060390408203) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 837761896110571560) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829979623499) (lf 131948912312392) (lf 58829979623499) (lf 58829979623499)) (node (lf 3482023) (lf 8191291199919214952470) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 9328836680) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 7527136367765052981292) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 8855491124144743727206) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178801) (lf 7674755351953225105444) (lf 3178801) (lf 3178801))) (node (node (lf 120409073885339) (lf 128652189450326) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 100062001266742) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832738461) (lf 7453277314084833198088) (lf 14832738461) (lf 14832738461)) (lf 3162463))) (node (node (node (lf 1204363) (lf 837761898996252712) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 85768350007324) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 105559559422016) (lf 15235342531) (lf 15235342531)) (node (lf 1892527) (lf 7674539170375017906196) (lf 1892527) (lf 1892527))) (node (node (lf 95118293049477) (lf 100062269456395) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 92364748685352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 981896875664425036) (lf 44535388872717) (lf 44535388872717)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 131948912115723) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 1053936877918814252) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704933443) (lf 909831586588475454) (lf 5704933443) (lf 5704933443)) (node (lf 3522875) (lf 8191264187117543702566) (lf 3522875) (lf 3522875))) (node (node (lf 10478020865789331144716) (lf 126450683084811) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178115550791936065562) (lf 1080963973644025910) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457250336) (lf 5903624713299868942348) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359079))) (node (node (node (lf 4630814725) (lf 1080956278606266408) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 981870487385358364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163408068740) (lf 8634112159970596012096) (lf 112163408068740) (lf 112163408068740)) (node (lf 1007699) (lf 7674755343157132083220) (lf 1007699) (lf 1007699))) (node (node (lf 385031) (lf 102261292744715) (lf 385031) (lf 385031)) (node (lf 11068316686594672459788) (lf 1053934678895657000) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8117504253868195217548) (lf 128649974775892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3277083) (lf 7453232291282698944544) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 1080976069815566412) (lf 1237015) (lf 1237015)) (node (lf 450611) (lf 1035922479141093420) (lf 450611) (lf 450611)) (node (lf 52232641470487) (lf 7453151213295266594824) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260743) (lf 7674755358550294872112) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 1080990361923141643) (lf 2214846491) (lf 2214846491)) (node (lf 4362575901) (lf 102261024423994) (lf 4362575901) (lf 4362575901)) (node (lf 65427854647335) (lf 7674521151578461880332) (lf 65427854647335) (lf 65427854647335)) (lf 3359091))) (node (node (node (lf 1237127) (lf 94567328825388) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 8633850937998068514856) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768226848774) (lf 128649974677576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007677) (lf 7674593214670058078230) (lf 1007677) (lf 1007677))) (node (node (lf 1433759) (lf 105562176749632) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1035920280117870632) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1080990361923141718) (lf 13893198023) (lf 13893198023)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407))) (node (node (lf 1319061) (lf 126450682986507) (lf 1319061) (lf 1319061)) (node (lf 1499191) (lf 8855301946572114755638) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 7674566185375712411656) (lf 122610379350227) (lf 122610379350227)) (lf 3375445)) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 102261024538682) (lf 12953575599) (lf 12953575599)) (node (lf 1974441) (lf 7231862344203410636812) (lf 1974441) (lf 1974441)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 981870486713761803) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 7527136358968959959068) (lf 2885984291) (lf 2885984291)) (node (lf 12953452704) (lf 918839882737614912) (lf 12953452704) (lf 12953452704)) (node (lf 16175177901) (lf 5682272796012252938260) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 918834388870463542) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 864783492264230952) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416455883) (lf 1053968763756265544) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227913) (lf 7231844337501482516506) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 9060483144) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 864785692898099244) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 693631316683603980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3309873) (lf 8191120071929467584550) (lf 3309873) (lf 3309873))) (node (node (lf 8043618172539944263818) (lf 119856096346202) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362526761) (lf 1080963973643927606) (lf 4362526761) (lf 4362526761)) (node (lf 53332690034767) (lf 7305793433487435923464) (lf 53332690034767) (lf 53332690034767)) (lf 3375457))) (node (node (node (lf 1597587) (lf 92368305455144) (lf 1597587) (lf 1597587)) (node (lf 6778331173) (lf 1080949679992668188) (lf 6778331173) (lf 6778331173)) (node (lf 1613893) (lf 1080969471202082880) (lf 1613893) (lf 1613893)) (node (lf 24696987696) (lf 7453205263087864905748) (lf 24696987696) (lf 24696987696))) (node (node (lf 6346382602072256233604) (lf 864793387331960843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1035920280117641256) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 1080976068271964236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3178773) (lf 7453340374375221149722) (lf 3178773) (lf 3178773))) (node (node (lf 10403111059) (lf 112159514869836) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 981879282807242796) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 999913474740699216) (lf 6107586627) (lf 6107586627)) (node (lf 3277119) (lf 7453367404769078444074) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230805) (lf 131950455947360) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 8855473083357955145782) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 6493920523659648335884) (lf 7181475939) (lf 7181475939)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 837764092583575563) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707747) (lf 1053928081826021404) (lf 100616656707747) (lf 100616656707747)) (node (lf 13691822212) (lf 112155958018120) (lf 13691822212) (lf 13691822212)) (node (lf 679987) (lf 7453178242589612261398) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 1053944574500093963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 92365688324136) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 131948912345172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3391773) (lf 8191120068630932701216) (lf 3391773) (lf 3391773))) (node (node (lf 10256777044239291965446) (lf 9328836692) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 8855491092258906521644) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457353) (lf 7674737351848366751806) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 6346436651858344083484) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1080966172667084858) (lf 1564735) (lf 1564735)) (node (lf 1612353544697462822) (lf 6272586616372495335436) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3539315))) (node (node (node (lf 9740061023700435124228) (lf 94564711235595) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 819747495990444072) (lf 2751766537) (lf 2751766537)) (node (lf 126457193447558) (lf 6711590984) (lf 126457193447558) (lf 126457193447558)) (node (lf 1827007) (lf 7453277321781414592534) (lf 1827007) (lf 1827007))) (node (node (lf 1187857) (lf 105562445217856) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8855473075661373751336) (lf 11879702699) (lf 11879702699)) (node (lf 1695943) (lf 1053962166686449754) (lf 1695943) (lf 1695943)) (node (lf 3309863) (lf 7231889378995314442276) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 131950455947348) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 981884780365283382) (lf 3691307031) (lf 3691307031)) (node (lf 121510733373595) (lf 7305649318299359805448) (lf 121510733373595) (lf 121510733373595)) (lf 3490133)) (node (node (lf 35736342732817) (lf 6863008536317934354460) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819325087) (lf 102261293056058) (lf 12819325087) (lf 12819325087)) (node (lf 1630370142498865226) (lf 7305658327697637818380) (lf 1630370142498865226) (lf 1630370142498865226)) (lf 774704907143184412)))) (node (node (node (node (lf 1138821) (lf 1035913683047514123) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 864776897073512476) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 105558888316992) (lf 5033746499) (lf 5033746499)) (node (lf 16175161551) (lf 6493929535256949604372) (lf 16175161551) (lf 16175161551))) (node (node (lf 42334217805837) (lf 100064618528822) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8043645199630836695080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 981896874993287244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3178765) (lf 6125057707475405668378) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 9328951368) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491191824) (lf 8855301941074556616748) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 114912791199888) (lf 909811795379175450) (lf 114912791199888) (lf 114912791199888)) (node (lf 3506485) (lf 7453340380972290916390) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 1035947767908483083) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 1080963973643943990) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913153249393756454942) (lf 7453376393276635529224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490145))) (node (node (node (lf 872488965) (lf 92368037134376) (lf 872488965) (lf 872488965)) (node (lf 94569275629730) (lf 8486421093999130017820) (lf 94569275629730) (lf 94569275629730)) (node (lf 46734412161093) (lf 8855419045659984740416) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974481) (lf 7453250299084138692628) (lf 1974481) (lf 1974481))) (node (node (lf 7527046286980775231620) (lf 102260219002891) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538124898341) (lf 918826689403387944) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871693) (lf 128649974693972) (lf 130305886871693) (lf 130305886871693)) (node (lf 3211543) (lf 7453376403172240179226) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 112159514951756) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1053936877918912556) (lf 132504104607889) (lf 132504104607889)) (node (lf 119860928987282) (lf 6051162634893771505672) (lf 119860928987282) (lf 119860928987282)) (node (lf 3522881) (lf 7674755355251759988778) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682637) (lf 126453166162020) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816283967642) (lf 864793388808405050) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772442787) (lf 7453151215494289850380) (lf 15772442787) (lf 15772442787)) (lf 3506539))) (node (node (node (lf 11074183301) (lf 94567060275244) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 6862963506918730334248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 1035940071326974024) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 7231844335302459260950) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 105562176553024) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 981877084186689576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 119853479051350) (lf 6376005711) (lf 6376005711)) (node (lf 3522845) (lf 7674728328156437577760) (lf 3522845) (lf 3522845))) (node (node (lf 819742003734659206) (lf 6443139079) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 837769598262853778) (lf 8855274924974350483510) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 7231817306008113594376) (lf 1794139) (lf 1794139)) (node (lf 3244363) (lf 7674755369545411149892) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 756690504137375772) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893935570974) (lf 8855355991966666555450) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892551) (lf 7674539165976971395084) (lf 1892551) (lf 1892551)) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 1053936877918584843) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11342766245) (lf 819747497601056808) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 119853210615880) (lf 40136939708425) (lf 40136939708425)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 1080969472745799744) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 819749696892747820) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 8855473103149164445786) (lf 53331750412365) (lf 53331750412365)) (node (lf 3244331) (lf 7453277329477995986980) (lf 3244331) (lf 3244331))) (node (node (lf 32437673615379) (lf 119856096297046) (lf 32437673615379) (lf 32437673615379)) (node (lf 65425170161703) (lf 1053942375476953142) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410684874907) (lf 7231871349203642138632) (lf 120410684874907) (lf 120410684874907)) (lf 3424599)) (node (node (lf 87046201075363972919820304) (lf 819740899860201500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 1053944574500438074) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 7231889365801174908940) (lf 15906726091) (lf 15906726091)) (lf 837755296490422283))))) (node (node (node (node (node (lf 155653) (lf 85771235688476) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 8855256896282189807644) (lf 10805813393) (lf 10805813393)) (node (lf 35738221944865) (lf 105558888218688) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772246187) (lf 7674638245168773726220) (lf 15772246187) (lf 15772246187))) (node (node (lf 106507) (lf 837769595577647158) (lf 106507) (lf 106507)) (node (lf 11879653541) (lf 7084387486198430908456) (lf 11879653541) (lf 11879653541)) (node (lf 1477224663142154248) (lf 6711672904) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3293443) (lf 7674737329858134196246) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 5637734411) (lf 5436088337) (lf 5436088337)) (node (lf 1564847) (lf 837764094328520748) (lf 1564847) (lf 1564847)) (node (lf 53331750395977) (lf 1053968763756265568) (lf 53331750395977) (lf 53331750395977)) (node (lf 3457325) (lf 7674728330355460833316) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 9328951382) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104465887019174) (lf 8855355989767643299894) (lf 104465887019174) (lf 104465887019174)) (node (lf 999919527894007962) (lf 7674611221371986198536) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473755))) (node (node (node (lf 1204359) (lf 819747500218302504) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 85767544700956) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1053947873035190336) (lf 15235326147) (lf 15235326147)) (node (lf 1925327) (lf 7231817312605183361044) (lf 1925327) (lf 1925327))) (node (node (lf 95118293082253) (lf 100062001020939) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 8855301938875533361192) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 112156629188684) (lf 44535388921925) (lf 44535388921925)) (node (lf 3162383) (lf 8191102050933888303130) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 128652189450312) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 94564443029548) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728595) (lf 891802894427799588) (lf 1728595) (lf 1728595)) (node (lf 3440955) (lf 7453376409769309945894) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477269) (lf 6711672843) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665770) (lf 100062269800502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332689952801) (lf 8191291192222633558024) (lf 53332689952801) (lf 53332689952801)) (lf 3457381))) (node (node (node (lf 2483134469) (lf 1035920282332479528) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 85768350122012) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 1035933474257403968) (lf 55531042021381) (lf 55531042021381)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 981886982677020730) (lf 253963) (lf 253963)) (node (lf 11068316686594672508964) (lf 92365419872296) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 121509793800333) (lf 1080983764853276756) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162395) (lf 7453223284083444187168) (lf 3162395) (lf 3162395))) (node (node (lf 10537312403) (lf 1035940071326973963) (lf 10537312403) (lf 10537312403)) (node (lf 8855301943827497287824) (lf 981879283209945132) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531270608053633044) (lf 8190984947447971807240) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439))) (node (node (lf 990878240020267148) (lf 1053968765702455398) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124061) (lf 102260219117626) (lf 4094124061) (lf 4094124061)) (node (lf 195719848296484) (lf 6272568601973985820684) (lf 195719848296484) (lf 195719848296484)) (lf 3457393))) (node (node (node (lf 319495) (lf 94567060373548) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 774711501327269928) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 6443139144) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007723) (lf 7674584207470803320854) (lf 1007723) (lf 1007723))) (node (node (lf 1302663) (lf 105562176667712) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1035920280117837864) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 126450683117654) (lf 14027448519) (lf 14027448519)) (node (lf 3293473) (lf 8191291205416773091360) (lf 3293473) (lf 3293473))) (node (node (lf 1319063) (lf 6711574539) (lf 1319063) (lf 1319063)) (node (lf 499733) (lf 864791190724673590) (lf 499733) (lf 499733)) (node (lf 12765696389844703002650) (lf 7231844327605877866504) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178833) (lf 8191291228506517274698) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 8486258964412544385052) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1035930175722389562) (lf 12953575611) (lf 12953575611)) (node (lf 1974503) (lf 7453205258689818394636) (lf 1974503) (lf 1974503)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 85771235786780) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 837755299309240348) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624206496) (lf 1035933474257174592) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906726093) (lf 7453376395475658784780) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155211) (lf 100064886849590) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 837761896379007016) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 126450683117640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3383707) (lf 6051252716781923729434) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 119855827861576) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 864785692092792876) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 882780302010253320) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211569) (lf 8191264186018032074788) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 131950455947350) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 100062269702198) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510666272924) (lf 7674638242969750470664) (lf 121510666272924) (lf 121510666272924)) (lf 3277151))) (node (node (node (lf 1335435) (lf 864783496492089384) (lf 1335435) (lf 1335435)) (node (lf 6778298403) (lf 85768618442780) (lf 6778298403) (lf 6778298403)) (node (lf 14161633475) (lf 105559827857472) (lf 14161633475) (lf 14161633475)) (node (lf 1080992568866095278) (lf 6051252713483388846100) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 112710479093893) (lf 100064887078966) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695816810634) (lf 981877083783888936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104516) (lf 112156897706060) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3293455) (lf 7674611231267590848538) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 131950724382792) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 1080958476085690412) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 891820486613844036) (lf 6107619411) (lf 6107619411)) (node (lf 3162431) (lf 8191291208715307974694) (lf 3162431) (lf 3162431))) (node (node (lf 10478020867438799912972) (lf 128651921014880) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911276715) (lf 1035927976699265078) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556703776) (lf 6051198665889813790732) (lf 193520556703776) (lf 193520556703776)) (lf 3408231))) (node (node (node (lf 9463472261) (lf 1080956278874701864) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 85768618639388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112163408068740) (lf 8855473088855513284672) (lf 112163408068740) (lf 112163408068740)) (node (lf 1007667) (lf 8191264177221939052564) (lf 1007667) (lf 1007667))) (node (node (lf 385055) (lf 102263910334522) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 1080956277062533160) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 131948912312404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3293467) (lf 8191102054232423186464) (lf 3293467) (lf 3293467))) (node (node (lf 47832447049751) (lf 1080976070084001868) (lf 47832447049751) (lf 47832447049751)) (node (lf 483379) (lf 1053936877919010860) (lf 483379) (lf 483379)) (node (lf 47834326425623) (lf 7674512142180183867400) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293511) (lf 8191264192615101841456) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 1080990363735162982) (lf 2214846487) (lf 2214846487)) (node (lf 499757) (lf 102261292859450) (lf 499757) (lf 499757)) (node (lf 1612353544697692230) (lf 8191029985643268849676) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3424627))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 8855211866882985787432) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821735768159698950) (lf 131948912214088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 25502367804) (lf 7453250300183650320406) (lf 25502367804) (lf 25502367804))) (node (node (lf 1695903) (lf 105559559241739) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1053934678895788072) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1080992560946430038) (lf 14966972619) (lf 14966972619)) (node (lf 3211559) (lf 7453232293481722200100) (lf 3211559) (lf 3211559))) (node (node (lf 1220745) (lf 126453166162004) (lf 1220745) (lf 1220745)) (node (lf 3691405351) (lf 918834384642572342) (lf 3691405351) (lf 3691405351)) (node (lf 122610379350219) (lf 6125057697579801018376) (lf 122610379350219) (lf 122610379350219)) (lf 3391829)) (node (node (lf 14966579351) (lf 774704902646890524) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 102261292974138) (lf 12953575583) (lf 12953575583)) (node (lf 16108011688) (lf 7305649320498383061004) (lf 16108011688) (lf 16108011688)) (lf 9060286475)))) (node (node (node (node (lf 548899) (lf 85768349646859) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 864776895999770652) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 918839882871832640) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 5903633724897170210836) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 100064618512438) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 7527136365566029725736) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 1080990361923141704) (lf 129206509478091) (lf 129206509478091)) (node (lf 3260681) (lf 7305631313796454940698) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 6443040779) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446953) (lf 864785693166534700) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298454544) (lf 909804098797781004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3391797) (lf 7453277330577507614758) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539877081226) (lf 119855827943514) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 532521) (lf 981884780365398070) (lf 532521) (lf 532521)) (node (lf 53332690001999) (lf 7453367386077380771848) (lf 53332690001999) (lf 53332690001999)) (lf 3408225))) (node (node (node (lf 1597603) (lf 918826692289069096) (lf 1597603) (lf 1597603)) (node (lf 6778363941) (lf 918820091528314908) (lf 6778363941) (lf 6778363941)) (node (lf 55530236715075) (lf 981890278594658368) (lf 55530236715075) (lf 55530236715075)) (node (lf 202317723467824) (lf 7674566191972782178324) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7526974222789667537028) (lf 102263641669690) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 1053934678895558696) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 6443155540) (lf 114912724082885) (lf 114912724082885)) (node (lf 3195157) (lf 7305793443383040573466) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 981896874993221643) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 94564443127852) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107586579) (lf 5460866824533992112136) (lf 6107586579) (lf 6107586579)) (node (lf 3309887) (lf 7674728333653995716650) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 131948912312331) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466155454634) (lf 8855491097756464660534) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 7010429357724455305228) (lf 7181492323) (lf 7181492323)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 1080949679992897564) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 981896874993221704) (lf 1630279) (lf 1630279)) (node (lf 13651140118577370775602) (lf 7674539171474529533974) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187979) (lf 1053944576715079738) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 1035920280117755944) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1080990361923141716) (lf 1695823) (lf 1695823)) (node (lf 3440925) (lf 7453277327278972731424) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279781031942) (lf 119855827861588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 837769591081353270) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 7453160220494521352200) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490121) (lf 7674755366246876266558) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 6715371533333206204444) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 918836584202731578) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892579) (lf 7231817308207136849932) (lf 1892579) (lf 1892579)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 94567328940076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288670217) (lf 7527091329569755938856) (lf 3288670217) (lf 3288670217)) (node (lf 126457663250566) (lf 126450683002952) (lf 126457663250566) (lf 126457663250566)) (node (lf 1818814) (lf 8191147084731138834454) (lf 1818814) (lf 1818814))) (node (node (lf 1140957193) (lf 1035933476472012864) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 8855491090059883266088) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 1035947767908565082) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 7305676355290286866468) (lf 3326247) (lf 3326247))) (node (node (lf 32437673631771) (lf 131948912214027) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986405415) (lf 100062001168438) (lf 7986405415) (lf 7986405415)) (node (lf 122610245066955) (lf 7453223270889304653832) (lf 122610245066955) (lf 122610245066955)) (lf 3539285)) (node (node (lf 53330676293661) (lf 819740898920677404) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 1035930175722487866) (lf 12819292335) (lf 12819292335)) (node (lf 1630370142498865194) (lf 7453232280287582666764) (lf 1630370142498865194) (lf 1630370142498865194)) (lf 819740903148535836)))) (node (node (node (node (lf 1204357) (lf 1053928081825431563) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8486367050803601473564) (lf 15235063971) (lf 15235063971)) (node (lf 97322144410151951708749891) (lf 981890277923520576) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1974503) (lf 7010438369321756573716) (lf 1974503) (lf 1974503))) (node (node (lf 80999653353768227677749252) (lf 100064886964278) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 864783493874843688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 112156629172300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 7674638256168252833928) (lf 126452897726536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494649641645491159056) (lf 918828887084433452) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080978823360118928) (lf 936833393143447578) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3522869) (lf 7674701309857208188966) (lf 3522869) (lf 3522869))) (node (node (lf 33537319477275) (lf 1053962166686400523) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064422427) (lf 981884780768084022) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913148743045081579550) (lf 7674737322161552801800) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 92368305569832) (lf 1409359877) (lf 1409359877)) (node (lf 774711505958748292) (lf 85768350105628) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530505183301) (lf 105559827939392) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974449) (lf 7453277320681902964756) (lf 1974449) (lf 1974449))) (node (node (lf 139275) (lf 102263910203450) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 918826689671823400) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 131948912230484) (lf 121510062301381) (lf 121510062301381)) (node (lf 3227927) (lf 7674737332057157451802) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 112159246549068) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 1080958476085788716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 8191264189316566958122) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 128649974808587) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 864793389747929146) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1053968771877191842) (lf 7674512144379207122956) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 94562832187403) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447494) (lf 7084324435803647606824) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630151028807) (lf 1053954470104891464) (lf 56630151028807) (lf 56630151028807)) (node (lf 15168323762) (lf 7453205264187376533526) (lf 15168323762) (lf 15168323762))) (node (node (lf 1695889) (lf 918839882200645643) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 981877084455125032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 1080983764853276758) (lf 5302214727) (lf 5302214727)) (node (lf 3178785) (lf 7453376406470775062560) (lf 3178785) (lf 3178785))) (node (node (lf 10805764245) (lf 9060483156) (lf 10805764245) (lf 10805764245)) (node (lf 417829) (lf 864791189650931766) (lf 417829) (lf 417829)) (node (lf 52232909905995) (lf 7305604282303086018568) (lf 52232909905995) (lf 52232909905995)) (node (lf 3342667) (lf 8191291225207982391364) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 7527028272577902870556) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 102260353433658) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892519) (lf 6051252709085342334988) (lf 1892519) (lf 1892519)) (lf 3375485))) (node (node (node (lf 11342520453) (lf 1080958477629521964) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 819747497869492264) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 119853479051336) (lf 44535120453641) (lf 44535120453641)) (node (lf 3219847) (lf 7453367393773962166294) (lf 3219847) (lf 3219847))) (node (node (lf 2214731785) (lf 112159246352456) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 8633895976193365557292) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 8855491117547673960538) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260715) (lf 7674638258362913259556) (lf 3260715) (lf 3260715))) (node (node (lf 85231410240267290920763402) (lf 9060483158) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 1080963973643829302) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 7305658325498614562824) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490135)) (node (node (lf 10625756967207516225552) (lf 819740900531290140) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592305) (lf 1080966172667314234) (lf 4362592305) (lf 4362592305)) (node (lf 15906726059) (lf 7305676342096147333132) (lf 15906726059) (lf 15906726059)) (lf 837755301926486044))))) (node (node (node (node (node (lf 286725) (lf 918820090991050763) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 837755297430192156) (lf 12953329821) (lf 12953329821)) (node (lf 4362477601) (lf 981890277923422272) (lf 4362477601) (lf 4362477601)) (node (lf 129207851638955) (lf 7453340366678639755276) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 864791188308672523) (lf 221195) (lf 221195)) (node (lf 11342749833) (lf 837761894499958824) (lf 11342749833) (lf 11342749833)) (node (lf 1477224663142137864) (lf 126450683084872) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 9328820296) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8855274919476792344620) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1080990361923141732) (lf 62127843418185) (lf 62127843418185)) (node (lf 3506477) (lf 7453376408669798318116) (lf 3506477) (lf 3506477))) (node (node (lf 102815008792731) (lf 126452897726550) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465887019158) (lf 100061330178102) (lf 104465887019158) (lf 104465887019158)) (node (lf 14832853197) (lf 7231916385199915925512) (lf 14832853197) (lf 14832853197)) (lf 3490139))) (node (node (node (lf 1335431) (lf 819747494782369803) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 85767678918684) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1080969471202066496) (lf 13624729795) (lf 13624729795)) (node (lf 1925295) (lf 7305604288900155785236) (lf 1925295) (lf 1925295))) (node (node (lf 112710479126669) (lf 100064887046198) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 918826688061177896) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 112156897624140) (lf 44535388921869) (lf 44535388921869)) (node (lf 3211535) (lf 6494019610548032061466) (lf 3211535) (lf 3211535))) (node (node (lf 5570256915) (lf 131948912115719) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 94564711465004) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 909818392448942118) (lf 5839167571) (lf 5839167571)) (node (lf 3473723) (lf 7674737338654227218470) (lf 3473723) (lf 3473723))) (node (node (lf 10478020867438799962132) (lf 9328951392) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124558541550665754) (lf 1035927976699232310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556818512) (lf 5534689831825006821388) (lf 193520556818512) (lf 193520556818512)) (lf 3506533))) (node (node (node (lf 4630618117) (lf 1035920282600914984) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 85768618557468) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926090784102505085681668) (lf 1053947873035321408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974931) (lf 7453376399873705295892) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 102263641866298) (lf 385035) (lf 385035)) (node (lf 11068316686594672508940) (lf 92365688307752) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130305886822541) (lf 6711672916) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195163) (lf 7231871362397781671968) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 1053954470104891403) (lf 10537312389) (lf 10537312389)) (node (lf 8855301943827363070096) (lf 8634058105779951190060) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 186922681532436) (lf 7231790284410349322248) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211591) (lf 7453376415266868084784) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489035404) (lf 1053968763756265483) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 532541) (lf 102260353335354) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 7231799293808627335180) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 581639) (lf 94563637493771) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 774711501595705384) (lf 22542605918217) (lf 22542605918217)) (node (lf 98530627489893313900199942) (lf 6711574600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007707) (lf 8191093041535610290198) (lf 1007707) (lf 1007707))) (node (node (lf 1433735) (lf 105558888153099) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1053934678895755304) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 128649974808662) (lf 14966989007) (lf 14966989007)) (node (lf 3326241) (lf 6272640672762163413028) (lf 3326241) (lf 3326241))) (node (node (lf 1237129) (lf 9328951380) (lf 1237129) (lf 1237129)) (node (lf 303125) (lf 8486367065097252634678) (lf 303125) (lf 303125)) (node (lf 12765696389844702937114) (lf 7305631303900850290696) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244369)) (node (node (lf 12819095707) (lf 8633832917002489233436) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1053944574500307002) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175128745) (lf 7674566187574735667212) (lf 16175128745) (lf 16175128745)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 85767678558219) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8855274910680699322396) (lf 1335331) (lf 1335331)) (node (lf 12953567408) (lf 1053947873035092032) (lf 12953567408) (lf 12953567408)) (node (lf 15906726061) (lf 7674737324360576057356) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 918834388602028086) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 8633913988392851816488) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 128649974808648) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 119852807815179) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 864785692227010604) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 909801899774525448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244337) (lf 7453250308979743342630) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 131950724382806) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 532535) (lf 1035927976699134006) (lf 532535) (lf 532535)) (node (lf 1826911) (lf 7453340364479616499720) (lf 1826911) (lf 1826911)) (lf 3318163))) (node (node (node (lf 1597579) (lf 864783491727163403) (lf 1597579) (lf 1597579)) (node (lf 3020234789) (lf 1035913683047874588) (lf 3020234789) (lf 3020234789)) (node (lf 15235375299) (lf 1035933474257289280) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 7231844334202947633172) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 1035927978913873974) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 92365419773992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104460) (lf 1035940071327170636) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3326223) (lf 8191120065332397817882) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 112159246417996) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8855355984270085161004) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 936856482887630916) (lf 5839151171) (lf 5839151171)) (node (lf 3211583) (lf 7453277332776530870314) (lf 3211583) (lf 3211583))) (node (node (lf 121506840682651) (lf 128649974775819) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276699) (lf 1053942375477182518) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683)) (lf 3424615))) (node (node (node (lf 10000343173) (lf 819749693805658123) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1035913683048071196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13222035588) (lf 8855491103254022799424) (lf 13222035588) (lf 13222035588)) (node (lf 811091) (lf 5903651740395191353366) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 1035930175722176523) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 981877083784003624) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 126450683117652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3326235) (lf 7305676353091263610912) (lf 3326235) (lf 3326235))) (node (node (lf 10256632915856606773254) (lf 9060401236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 1080958476085919788) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 5903633718300100444168) (lf 65427317907527) (lf 65427317907527)) (node (lf 3342663) (lf 7453367415764194721854) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 1080992560946429963) (lf 4228128799) (lf 4228128799)) (node (lf 499741) (lf 1035930175722291258) (lf 499741) (lf 499741)) (node (lf 1612353544697692198) (lf 6051225687487578062860) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3473779))) (node (node (node (lf 1630343) (lf 94564442800139) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 6863008542915004121128) (lf 3288670245) (lf 3288670245)) (node (lf 113263053914246) (lf 119852807929928) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941725) (lf 7674611229068567592982) (lf 1941725) (lf 1941725))) (node (node (lf 1695919) (lf 105562176782400) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1080956277062664232) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 119853479100506) (lf 1695947) (lf 1695947)) (node (lf 3227943) (lf 7674593222366639472676) (lf 3227943) (lf 3227943))) (node (node (lf 1319049) (lf 128649974677515) (lf 1319049) (lf 1319049)) (node (lf 4228309031) (lf 100061195862070) (lf 4228309031) (lf 4228309031)) (node (lf 122610379350171) (lf 6493992579054663139336) (lf 122610379350171) (lf 122610379350171)) (lf 3424597)) (node (node (lf 14966841503) (lf 774704904257503260) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 1080966172667199546) (lf 12819325111) (lf 12819325111)) (node (lf 1925227) (lf 7453223273088327909388) (lf 1925227) (lf 1925227)) (lf 756690508633669660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235885084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 864776896133988380) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 918839883811356736) (lf 4765294659) (lf 4765294659)) (node (lf 1080994218401956012) (lf 6124994653782087483412) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 42334217707533) (lf 100061195714571) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831861283) (lf 864783493069537320) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 1080992560946430024) (lf 120410282221763) (lf 120410282221763)) (node (lf 3293449) (lf 7453205266386399789082) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 9328918600) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 8486367059599694495788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178579089) (lf 891794098334777364) (lf 132505178579089) (lf 132505178579089)) (node (lf 3424565) (lf 7674638259462424887334) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 119853479051275) (lf 1286173) (lf 1286173)) (node (lf 171528109342760) (lf 100062001283126) (lf 171528109342760) (lf 171528109342760)) (node (lf 53332690001951) (lf 7674728314962298044424) (lf 53332690001951) (lf 53332690001951)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 92368037117992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 918820091662532636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128323) (lf 8486484164185122619456) (lf 46734412128323) (lf 46734412128323)) (node (lf 202317723467824) (lf 7453223277486374420500) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7527046280383705464964) (lf 102259413696523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350187) (lf 1080956277062434856) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 6711590996) (lf 114912724082829) (lf 114912724082829)) (node (lf 3227925) (lf 7453367395972985421850) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 981896878281670732) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 94564711563308) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569923) (lf 5534653800828964536328) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 126452897726564) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454618) (lf 864793387868880954) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913024067) (lf 7231790286609372577804) (lf 6913024067) (lf 6913024067)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 864785690750451723) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 8855473069064303984668) (lf 127005875314855) (lf 127005875314855)) (node (lf 47833655337027) (lf 112156629106760) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1080966174210916410) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 1053934678895673384) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1080992560946430036) (lf 5436465227) (lf 5436465227)) (node (lf 3473693) (lf 7453340377673756033056) (lf 3473693) (lf 3473693))) (node (node (lf 12282159251) (lf 119852807913483) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 837769591886659638) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 7674521149379438624776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162443) (lf 7674737355146901635140) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 6862945485923151052828) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 8043699252721969889338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007367) (lf 7305604284502109274124) (lf 15504007367) (lf 15504007367)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 1035922479140667403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 819747496795750440) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035941177349128326) (lf 128649974693960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3162371) (lf 7453340372176197894166) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 1035933474257109003) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 819749695013699628) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1053962166686482522) (lf 1712209) (lf 1712209)) (node (lf 3162411) (lf 7453250307880231714852) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 131950724382804) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307680295) (lf 100062269603894) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066907) (lf 7674584199774221926408) (lf 122610245066907) (lf 122610245066907)) (lf 3359063)) (node (node (lf 10625612834976808796176) (lf 7527091322972686172188) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292319) (lf 1080966172667281466) (lf 12819292319) (lf 12819292319)) (node (lf 1630370142498668586) (lf 7674593209172499939340) (lf 1630370142498668586) (lf 1630370142498668586)) (lf 819740897712504843)))) (node (node (node (node (lf 1335429) (lf 1053928084040663068) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8633941003393546321948) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 105559559405632) (lf 13356277955) (lf 13356277955)) (node (lf 1974479) (lf 7453160227091591118868) (lf 1974479) (lf 1974479))) (node (node (lf 81000833945388945089052676) (lf 981884780365135883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532266470469812234) (lf 864783494143279144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478226456714) (lf 112156897607756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3244301) (lf 6272640667264605274138) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 126450682888203) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 94563637723180) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360118928) (lf 792721503602212896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227961) (lf 7305793449980110340134) (lf 3227961) (lf 3227961))) (node (node (lf 15944730714125) (lf 1053962168901124186) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115755) (lf 981884781036519478) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070927) (lf 8191246156226359771144) (lf 14967070927) (lf 14967070927)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 92368037216296) (lf 2483101701) (lf 2483101701)) (node (lf 92370051022980) (lf 85768618541084) (lf 92370051022980) (lf 92370051022980)) (node (lf 55531042054213) (lf 1035933474257371200) (lf 55531042054213) (lf 55531042054213)) (node (lf 16174948529) (lf 7453340371076686266388) (lf 16174948529) (lf 16174948529))) (node (node (lf 253969) (lf 102260353220619) (lf 253969) (lf 253969)) (node (lf 33538124898317) (lf 8855355982071061905448) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724033677) (lf 119853479051348) (lf 114912724033677) (lf 114912724033677)) (node (lf 3277079) (lf 7674755346455666966554) (lf 3277079) (lf 3277079))) (node (node (lf 5704425491) (lf 112156897542155) (lf 5704425491) (lf 5704425491)) (node (lf 8855301943827497320616) (lf 94564443144236) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 186922681647172) (lf 7231754255613330292744) (lf 186922681647172) (lf 186922681647172)) (node (lf 3457347) (lf 7453340386469849055280) (lf 3457347) (lf 3457347))) (node (node (lf 720662262378037388) (lf 131950455947364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362575931) (lf 8486367067296275890234) (lf 4362575931) (lf 4362575931)) (node (lf 195719848542276) (lf 8191020978444014092300) (lf 195719848542276) (lf 195719848542276)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 94567328710700) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 774711499716657192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 1080976068271767624) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798679) (lf 8191075027137100775446) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 105562176651328) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 8486484150990983086120) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 6711672918) (lf 6375989323) (lf 6375989323)) (node (lf 3211553) (lf 7674737335355692335136) (lf 3211553) (lf 3211553))) (node (node (lf 10134659209) (lf 6443139083) (lf 10134659209) (lf 10134659209)) (node (lf 417813) (lf 864791189785149494) (lf 417813) (lf 417813)) (node (lf 52232909840411) (lf 7453178234893030866952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457357) (lf 7674755370644922777670) (lf 3457357) (lf 3457357))) (node (node (lf 10805829783) (lf 756690504942682140) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 981886979388637242) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15503777959) (lf 6125039685380314759180) (lf 15503777959) (lf 15503777959)) (lf 3391869))) (node (node (node (lf 11342585993) (lf 1080958476085461003) (lf 11342585993) (lf 11342585993)) (node (lf 11879653543) (lf 8486322021404397453352) (lf 11879653543) (lf 11879653543)) (node (lf 44535120437257) (lf 1035947767908483144) (lf 44535120437257) (lf 44535120437257)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 112159514787912) (lf 3288473609) (lf 3288473609)) (node (lf 1433771) (lf 8855256905078282829868) (lf 1433771) (lf 1433771)) (node (lf 53331750412361) (lf 126450683117664) (lf 53331750412361) (lf 53331750412361)) (node (lf 3309867) (lf 7453340379872779288612) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 6443155467) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 918834385179476022) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867162) (lf 7453232278088559411208) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359067)) (node (node (lf 10805829789) (lf 819740900799725596) (lf 10805829789) (lf 10805829789)) (node (lf 4362592289) (lf 8855473085556978401338) (lf 4362592289) (lf 4362592289)) (node (lf 130307900137643) (lf 7453250294686092181516) (lf 130307900137643) (lf 130307900137643)) (lf 864776894657298443))))) (node (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 837755298235498524) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806208975238779502624) (lf 105559559307328) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1062978719843958954) (lf 7453367388276404027404) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 100064618414134) (lf 352267) (lf 352267)) (node (lf 11879653513) (lf 837761895305265192) (lf 11879653513) (lf 11879653513)) (node (lf 1663051) (lf 128649974775880) (lf 1663051) (lf 1663051)) (node (lf 3416479) (lf 8191264178321450680342) (lf 3416479) (lf 3416479))) (node (node (lf 9731940489) (lf 9060401224) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 864785691287486508) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 1080992560946430052) (lf 62128917192781) (lf 62128917192781)) (node (lf 3522861) (lf 7674737337554715590692) (lf 3522861) (lf 3522861))) (node (node (lf 102814874558611) (lf 126453166162006) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617260679318) (lf 981884780365381686) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832853149) (lf 7305703361494888349704) (lf 14832853149) (lf 14832853149)) (lf 3539291))) (node (node (node (lf 1597575) (lf 837761898727817256) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 981870486714122268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 981890277923536960) (lf 14161600707) (lf 14161600707)) (node (lf 1892559) (lf 7453178241490100633620) (lf 1892559) (lf 1892559))) (node (node (lf 112711552868493) (lf 100064618643510) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 92364614467624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1080976068271849548) (lf 42336231399437) (lf 42336231399437)) (node (lf 3244303) (lf 7010528444612839030810) (lf 3244303) (lf 3244303))) (node (node (lf 82814444134824463330082835) (lf 131950455947336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751766697) (lf 1035922479140896812) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107603027) (lf 891809491497566256) (lf 6107603027) (lf 6107603027)) (node (lf 3506491) (lf 7674755353052736733222) (lf 3506491) (lf 3506491))) (node (node (lf 10478020867438799962124) (lf 126452897726560) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550600218) (lf 1053942375477149750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556818464) (lf 5682263784414951669772) (lf 193520556818464) (lf 193520556818464)) (lf 3539301))) (node (node (node (lf 4630683653) (lf 1053934681110429736) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1080949679992782876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13691822274) (lf 1080969471202197568) (lf 13691822274) (lf 13691822274)) (node (lf 1007715) (lf 7674737328758622568468) (lf 1007715) (lf 1007715))) (node (node (lf 647179) (lf 102263910301754) (lf 647179) (lf 647179)) (node (lf 11068316684945203691532) (lf 1035920280117739560) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132676) (lf 126450683084884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3244315) (lf 7305658338692754096160) (lf 3244315) (lf 3244315))) (node (node (lf 85771907383428) (lf 1053954472319729740) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466419) (lf 94564711661612) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7305577260705321746440) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 1080990363466727526) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 981886979388538938) (lf 4362575917) (lf 4362575917)) (node (lf 56631493189671) (lf 7453160222693544607756) (lf 56631493189671) (lf 56631493189671)) (lf 3506545))) (node (node (node (lf 1122439) (lf 94567328809004) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 8486276985408123666472) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 126450682986568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007675) (lf 7453232285785140805654) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 981890277923356683) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1080956277062631464) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 131948912345174) (lf 1712335) (lf 1712335)) (node (lf 3309861) (lf 6494001601647080685604) (lf 3309861) (lf 3309861))) (node (node (lf 10805747849) (lf 126452897726548) (lf 10805747849) (lf 10805747849)) (node (lf 1387141673934684180) (lf 8633941017687197483062) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 12765696388194831515674) (lf 7453205256490795139080) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342673)) (node (node (lf 14966579355) (lf 8855193845887406506012) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 1080966172667183162) (lf 12953575607) (lf 12953575607)) (node (lf 1892521) (lf 6125057699778824273932) (lf 1892521) (lf 1892521)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 85771235803164) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 864776895194464284) (lf 2617548835) (lf 2617548835)) (node (lf 12953567392) (lf 1080969471201968192) (lf 12953567392) (lf 12953567392)) (node (lf 16175177933) (lf 7674755338759085572108) (lf 16175177933) (lf 16175177933))) (node (node (lf 1400971) (lf 918834384642424843) (lf 1400971) (lf 1400971)) (node (lf 58827026571307) (lf 8855274917277769089064) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 131948912345160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529))) (node (node (lf 10805715081) (lf 119856096297032) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 8043645201829859950636) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 666609718919331852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260721) (lf 7674611237864660615206) (lf 3260721) (lf 3260721))) (node (node (lf 8043492070650799079562) (lf 119853210615819) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 450601) (lf 1053942375477051446) (lf 450601) (lf 450601)) (node (lf 53332690034775) (lf 7674701293364533772296) (lf 53332690034775) (lf 53332690034775)) (lf 3342687))) (node (node (node (lf 1335443) (lf 92368037019688) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1053928081825792028) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1053947873035206720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 24696987728) (lf 7305631310497920057364) (lf 24696987728) (lf 24696987728))) (node (node (lf 112711552966797) (lf 1080963975187660854) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 92365688209448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495237412451287052) (lf 1053954470105088076) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3522835) (lf 7453277323980437848090) (lf 3522835) (lf 3522835))) (node (node (lf 14161191059) (lf 112159514853452) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 94563772039212) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 936857582399258694) (lf 5839151123) (lf 5839151123)) (node (lf 3244351) (lf 7453340383171314171946) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 128652189450336) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1080963973644058678) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (lf 3457383))) (node (node (node (lf 11074084997) (lf 819749699509993516) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1035913683048103964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 112155823800392) (lf 112163408068740) (lf 112163408068740)) (node (lf 811059) (lf 6272586621870053474326) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 1035930178205564986) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 92365419888680) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 128649974808660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3375389) (lf 7453250305681208459296) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044682629126) (lf 5772050443) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 8855473077860397006892) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 7231799291609604079624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408201) (lf 7674728344649111994430) (lf 3408201) (lf 3408201))) (node (node (lf 6375612447) (lf 1080992562758418538) (lf 6375612447) (lf 6375612447)) (node (lf 4094009373) (lf 1053944574500208698) (lf 4094009373) (lf 4094009373)) (node (lf 13208400238163494748198) (lf 6125012663782550487052) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506547))) (node (node (node (lf 1122313) (lf 94567328907308) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 7084369471799921393704) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 6443155528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1933532) (lf 8191120063133374562326) (lf 1933532) (lf 1933532))) (node (node (lf 7600842271574581133446) (lf 105559827677195) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8634112146776456478760) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1035947767908532314) (lf 14966972615) (lf 14966972615)) (node (lf 3260711) (lf 8191102056431446442020) (lf 3260711) (lf 3260711))) (node (node (lf 87970997764232) (lf 128652189450324) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228309015) (lf 100061330079798) (lf 4228309015) (lf 4228309015)) (node (lf 121510733439179) (lf 7231862342004387381256) (lf 121510733439179) (lf 121510733439179)) (lf 3473749)) (node (node (lf 1318945) (lf 774704904525938716) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 58830516477995) (lf 7231871351402665394188) (lf 58830516477995) (lf 58830516477995)) (lf 774704900767711243)))) (node (node (node (node (lf 1106053) (lf 85768618082315) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 864776896805077020) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8633995066380284166208) (lf 5033730115) (lf 5033730115)) (node (lf 1974507) (lf 6272568606372032331796) (lf 1974507) (lf 1974507))) (node (node (lf 42334217674757) (lf 100064886947894) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 864783493203755048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 112155958083660) (lf 129207314784459) (lf 129207314784459)) (node (lf 3326217) (lf 7674566195271317061658) (lf 3326217) (lf 3326217))) (node (node (lf 14027071633) (lf 9060515912) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 8633941012189639344172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131955422773452) (lf 765696607303057434) (lf 131955422773452) (lf 131955422773452)) (node (lf 3473717) (lf 8191147093527231856678) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 119856096378970) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 100062269718582) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 8191237149027105013768) (lf 52232909938767) (lf 52232909938767)) (lf 3473761))) (node (node (node (lf 1089541) (lf 92368305553448) (lf 1089541) (lf 1089541)) (node (lf 774711505958748292) (lf 918820092602056732) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042021443) (lf 8634058116775067467840) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974509) (lf 7453232284685629177876) (lf 1974509) (lf 1974509))) (node (node (lf 7527046286980976582794) (lf 102263910105146) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 918826688598081576) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 126450683002964) (lf 121509793849485) (lf 121509793849485)) (node (lf 3162391) (lf 7674728324857902694426) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 112156629106699) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 1035922479140995116) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 5903588682303826657288) (lf 14698569875) (lf 14698569875)) (node (lf 3408193) (lf 7674737340853250474026) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682645) (lf 126450683117579) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466155389082) (lf 864793388674187322) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 94562832187399) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 6715389554328785485864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56629748359235) (lf 112156897542216) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 6272613643467817746454) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 1080966174479351866) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1080956277062549544) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 119853210615894) (lf 5436465223) (lf 5436465223)) (node (lf 3490077) (lf 7305793446681575456800) (lf 3490077) (lf 3490077))) (node (node (lf 12282224791) (lf 119856096297044) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 837769592960401462) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 8191029983444245594120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195211) (lf 8191246189211708604484) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 7084306414808068325404) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935570990) (lf 918836585276473402) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007335) (lf 7453178237092054122508) (lf 15504007335) (lf 15504007335)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 1035922481624170540) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92919941079177) (lf 819747496929968168) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 131948912230472) (lf 44535120453701) (lf 44535120453701)) (node (lf 3187075) (lf 7674701301061115166742) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 1053947873035026443) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 819749696624312364) (lf 1450159) (lf 1450159)) (node (lf 44535523156041) (lf 1080983764853358682) (lf 44535523156041) (lf 44535523156041)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 119852807929867) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 1035927976699035702) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 6494001586253917896712) (lf 122610245001371) (lf 122610245001371)) (lf 3408215)) (node (node (lf 10625756950164884652048) (lf 819740899725983772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7084410014100092207262) (lf 1035930175722520634) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13355992207350703931434) (lf 8191102043237306908684) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 819740903416971292)))) (node (node (node (node (lf 1597573) (lf 1080949681804935196) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 8855301932278463594524) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 105559827841088) (lf 13624713411) (lf 13624713411)) (node (lf 1974447) (lf 6051225691885624573972) (lf 1974447) (lf 1974447))) (node (node (lf 81000834017446539126980612) (lf 981884783653765174) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 8486367057400671240232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 1035940071327039564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3260685) (lf 7453232287984164061210) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 128651921014856) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 94563771940908) (lf 106114751783085) (lf 106114751783085)) (node (lf 131955422773392) (lf 909815093914058784) (lf 131955422773392) (lf 131955422773392)) (node (lf 3277113) (lf 7453367402570055188518) (lf 3277113) (lf 3277113))) (node (node (lf 33537051025429) (lf 1080983766665396314) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576050203) (lf 8634058111277509328950) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 7674755336560062316552) (lf 14967070879) (lf 14967070879)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 92368037249064) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 1035913683047972892) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530236715013) (lf 1053947873035288640) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175177937) (lf 7305793440084505690132) (lf 16175177937) (lf 16175177937))) (node (node (lf 385041) (lf 102263910219834) (lf 385041) (lf 385041)) (node (lf 33538393350181) (lf 92364748783656) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1035947767908483156) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293463) (lf 8191264180520473935898) (lf 3293463) (lf 3293463))) (node (node (lf 5704491029) (lf 112159514984524) (lf 5704491029) (lf 5704491029)) (node (lf 8855234388183685070992) (lf 94564711579692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 186922681647124) (lf 7453115184498247565320) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821))) (node (node (lf 990879889489084564) (lf 131948912345099) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 499771) (lf 8855301948771138011194) (lf 499771) (lf 499771)) (node (lf 195719848542244) (lf 5682272791614206427148) (lf 195719848542244) (lf 195719848542244)) (lf 3408241))) (node (node (node (lf 73735) (lf 918828887084204043) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 774711500521963560) (lf 1384489) (lf 1384489)) (node (lf 47834057990211) (lf 5772050504) (lf 47834057990211) (lf 47834057990211)) (node (lf 7986798647) (lf 7231862349700968775702) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 105558753935371) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 8855419032465845207080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 126450683084886) (lf 6375989319) (lf 6375989319)) (node (lf 3244321) (lf 7674755349754201849888) (lf 3244321) (lf 3244321))) (node (node (lf 1237141) (lf 9328918612) (lf 1237141) (lf 1237141)) (node (lf 3422855189) (lf 8043645207327418089526) (lf 3422855189) (lf 3422855189)) (node (lf 50033349713947) (lf 7674539163777948139528) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490125) (lf 8191264204709729747014) (lf 3490125) (lf 3490125))) (node (node (lf 12819112095) (lf 756690505747988508) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 102261024522298) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007335) (lf 7231844329804901122060) (lf 15504007335) (lf 15504007335)) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 1080958477897957420) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766217) (lf 8633895973994342301736) (lf 11342766217) (lf 11342766217)) (node (lf 1477224663142154308) (lf 1053962166686400584) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3252619) (lf 8191237156723686408214) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 5637734407) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 7084387488397454164012) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434569) (lf 128649974808672) (lf 62127843434569) (lf 62127843434569)) (node (lf 3375405) (lf 7305793448880598712356) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897477251082) (lf 9328918614) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 100617327796375) (lf 918834386253217846) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253801626) (lf 7674593206973476683784) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391835)) (node (node (lf 106113677910173) (lf 8486322014807327686684) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 918839882200711232) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442827) (lf 7674611223571009454092) (lf 15772442827) (lf 15772442827)) (lf 85770967253020))))))
set_option maxRecDepth 524288 in
private def p31966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aec80c8070a1e71d0c3464745a0221d127d6c05f1f5943c684081fa80f3017c03c50ef80be09ac0388005048d40be81780d0a1db0bac7f750eb8b4607ea874c11921c9439e2e38f7a8eaf1f643ab50e5811e0bc4077449d81221272871c26b00be034435187d70d1a01d40028240a1c30cc407750df80be437a818c0d12062053a3a3c0d10d461a9c3eb87d30d1a1d1c86fc073000e119224fc091093d437603582f301dd43560e9808521a9436e1b68feea1b3001403850d786ee3ffa86ac12306ee4162869c29f001e05ea868c039013d3eb6134831b1f5a3fba866c4d500be106486650cf80be433623d8466a193432406850cb8ec6143a864c6a720b601d2356c6ad01a1431e2d18598a18b017c0a750c3a0b61d92860c3fd07b542fe1598314a17b1a8c06850bb8a9a42e62a38f7a8483090412450b781fa3ffa85ac641068542ce02f8265007a01c2858c39f07a942be82d870c9fd33fa403c50ad81f609a41738ffea1570ffc18d50a98b46144a7ffc05f207e1e343788247001e00147ff503f80be1a5435f903ea05740ac7f7502fa05e0932398c7bb0e61429e1688641067d42961fc82b10675428e09181d1010e0e7c1bb817b2112428681986c6a01b0054068900d0cf1427e3c686fca13b03b428f509583a6021484a47418fa61d0284dc23d2133085c16e474d8e6a1d3284bc63b068542561ea817b0e661e343655093842e08da352c6a501a1403e1cf80d1201e05ea848d05d03e9423602f80f32119423e06b833aa11b026c039908ba0b61a72844c12302990a5e1cf8296a10f14ac2c785629fcb01ac7f25085810e0a5a841c05f01f6072c0fa814d210340cc36f507f8f761bea83ec29920f7026c83cc6fd0f1a1a8283bc10b05a20cea83ac08b02160b44827507385e6095a838c3d1081d3f961798fe48eff1f7c3bf506fa0661be2836c6ab01a11dae3ef876a9f571bd47d58314a0d704248134721874a1a2e3458720a0d3139c0775067820e1a127f3c0d701ba3f9a832c29920c7034480686f6a0c31f5c37a505f8fa61bb282ec6df20b71f4c348501580c609a480a505980c203448188152a0af1fa439050558fb21a6a7f5cfeb062d3dee329866b1ef61f22829c5bf1fef194c7fb879c9f3f3e7c2df47e18fc219aa828c10d209f0154058504d810e018c109904305321bac825c7d90ded40be81786eca093018c821502983920664068809d0d461f5c34c46858116012c05846778dd21bc433b86850d1a1d2c81450478d4e0342814d02900e941163e98746a087084c124502ba0561bba820c4190a9e11aa816c061205919fe03080fd04e6034435186a70cee19fc34686bb207f01c4001814ca07b013c7c6503b81360c5434d90398fb21c2a81bc09109c203ba81ad03101a140b681680d0a0671f4c35d50318d7640be3e986a6a05b1aa4815cfa502991c463428710a053001c2335027811606d47f350258fae1ada33dc0610cf5408e030803d01f640860388fe981a23fa4346501f8f761b2280ec2050821406e1fc81f4a033097c12b836902993fee7fd86e8a02f07440a65015807601c2809c7d70dd140463ec86c48e871f5c3a1500f8d8a40363ec86a4a0171b6c0fb5009810e0b9420281012005401e0318267080a091c0fa86e90fae1b6a802c4d3200707d40688fe90db5064604681908cf7048c06886a30d4a1a9c33b867b0cfe1b6c36286bb03ee05f42c7814ea0031af43dd86ee9fff05340388ffd8d6e3fee3eb868c9ff31f643594ff78fd21f227cbc0911f2d3fd6030814c9fe71a1437847b38fbe1eca7f8c10303e9090637880d10d0a1aaa11cc239003a09020c9c08d03253fbe1098246832704c40c94fed862a3fae06887091fd31f5c3514fe780a602c27f2c21504ad1f0e31886898d121f0a7c3c0511f0d3f8e04681928443087c110865a9f7716247dd4fe182ee0692389c7df0e251dd63ba868b8d161f6e3ed866a9fbf1f742d24fdd8cba11742a94fdb8b4e1f763c986878d0e1f7433547958b4e14943ca8fd98eda14fa7cec76b0fbe1e4a38ac66b1f3a1c527ebc5850cdd1f2e3e586529fab1b4c3b6c7d50ed91df63be87e90d9d3f4e3b48fd18fd21df27e7c11506753f362b186530f021f543e54fcb8aa63f263b48fc78fd21dd27e2c3b5076e0d541544fc39f7e196a7e0c7d50e290c9619c832501dd3efe01780310b753ef611282fd05513eee10380a503813ee617d82a69f6f0be415445338a4e14cc39fc445002a1cfc3eb86748a43182c2c28497098d145e28b80db0a413ed6292853c9f67006c01884489f63086410b83b89f5f0ed41dc808f042e0bec1544fad8dd23eae3eb87089f531f5c3954fa78e923e963dd86bc88df11bc2eac5d50cb53e8e07080e700693e862e18f9f8cd61e847cec7d50fc13e6e10c821b0cb53e6603684e908d93e5e275849e9f2b13cc07747898fae1e227c9c6130cdd3e46272851e9f1f019c088828100fd3e36033828500fd3e2e036841d08dd3e26271851e9f0f019c089807e9f0b138c2364f838c263e062c4866e9eff15847bec66b0efa3dee3f487da9ef317ec7bbc2fd05553dd610e82a68f3f1f7c3cf4f738cca0b0c33587030f8a1f8a7b8c5e11ed53dbe09c818e9edb0c4431a4f6b843a0be412e4f698cca163c29585609ecb140c7b24f6786220b0a7b2c45d08fd) (ReplayFast.packedGroup 6 0x9a401c83ff03321a6e84880708d230214174839f04260a7c348826921b11a461748d67224e34fa27dc08505d23c346be8ec91be60e7c07e819900720adc35540d1a23e3aa46fe815b1c7206747868d8104d203f403181d3010a00ec17490150d1a1a3c34887d70fb21f4c351869b0e1a034404e84fb22320c6a27dc4a109a618b427d91231e71447e0ad82e9010e447c7138e9f1aba375c10982b705321be43e9869120f5447e043815b05d2074c1cf913304260a7c37c87d3223d44d66a4819d1a7d44ce0438df31c6e0adc090819d05361b240bd43db8e160f6c897ceaf1e261bb67968085073e0bbc10986ec94df0214090819702f50f6e385845f07b63aa47868d8103a629bc76783ff215644ae0af8e38a25312f428d50ab81fa065c848901494df3c3407e81d305d2056c88c8e3906da4054395c68d0fae1cac1ee47038c1619ba37bc7c50e050f6e385845f14de0f6c37b8d5d1d2a41440af8e268def084c04382e9073e1bb614f86f90fa61bb21edcd7d1d3e3b2413982e901fa074c1cf83ff00be021c37b829f000a01c434687d70e560f6a37bc3ff05d21bdc3ec9128a0a30ffc0e6826901fa084c031808705d2022c80a868d0d221f5c3e986a30dea1b7c38680d1053207ec0fa90ab05620acc28081951d36414475e51298e5a0f6a858c197207129be04382e90e16117c537821302b6447c3e986f9053e0e7c6ae8e2720f63fec858511f85d21bb637690b180c60db48898feea0f703f480a4a6f8212021c174870b08be35f474f805f01fa074c1cf815b1c6e09cc01d812100e21a343eb86c30dea05ec0ca904e8e17117c3858eaf1e263cb4177808504260e7c14f86f70fb21cb40e9816106da4444858470b88be41ec38581611d9e0ffc0808ea903a60ba4205836d04ce29bc0ae8e39032e401c10790db850a3bd2385c2e9010e084c0b0911f21b6375c74a82b705321bdc3ec870b04ce434a893c0f7056e066437e5121a24206640cb8db8a243378c0ce8e308dfb021c1cf829f0dfa1e34350907f0006026a869c2e921a5447e109806305d2436c74a81cd02020ffc1b6912aa22b1bb43e99026a1b7084c043806305d20e7c14f86f90fa61bb41b69114a1b31be43e986ed00c60ba486d50d382020ffc18a508186da448283fc08703a60e7c83f817aa0f70ba47868e9f010e074c1cf81611d9204043788df3056e066414d86fd0f1a1a8436591328de30ffc080839f03a60ba408386f105621a140ca90398d8a07d2815c5a31e511b1604386e10dba1eec3ec86fb0d8a434a378c2e9073e04041ff81d3010e0a6c37b87d90dba05740fa81971c6d1af681c86f68d5741ec14d445fa1b2117c78c8f3d1e5e39d4758812303a20b9c031837104ce40aa22fc45f1d5e3c4c7968e71010a0e7c1778213053e1be43e986bb2219117e893912f223e3aa47358dfd01ee117c76783ff0332074c886908103e9117e08783770d79027e07b806300ce083c13082c10086091c37886e90f1a1f5c35586830d421afc38480d1002a027c0a983170826117c27d8f351f0a3ce288fc2e9010e084c894911f1ca144ce04d800302f544a6109808700c60ba41bb913306ee084c043806305d20e7c894829ea267375c15b8299225344a437c512f85d23c3474f8e671be6021c0e9839f02460adc14d86fd0f1a1b2c0bd8199033a3b240b38e36a24f43ec8938ea9225e39aa898c613098d44be1bb81070d7b443435e87bb0dde018c1748267048e083c81e8ef4a25b0c541588285046d449e17491271ca2075c1bb814d225a040474a512d86ee075c109806305d2053474a83ff2257409c894c7d30dda4452813c087020e1b7c37c81f5053206541588684829b084c0438063020e099c7f786f10dda1e343e986bf0df2053414c811f0562409c71351278426021c174911f873e0a7c37c87d30dda018c174910f222b099c7f7510d83a6018c1bb9088a1f73a7c733806103a63c341cf810705d244340ca904f21f61be2886ce67024601840e9839f010e05ec36390fb8fa61aec8879088a1b3436488f8eb08ec700cc11f4511a1f613642d186a30fae1b6c3b181fb0622144286cd10d1e263c346be8e9f1cce443c35b504f810e022c14f829b04220ac48278eea8d6f074c07e805f073e021c17490890d6e1af435d87d70f761f4c34690d90df61cbc14d830b2161436602f8087207e1e3437e90d9053d443688782ef222a35747578e5101fa09a4886511585de018c04281d3224e0e7c109829f0df21bdc3e987d90dda1cb47f791152161449e8938f2c88eb01b423a512785de074c7358d81216f09a485b5125a0661cba83fc29f0d9341fc3645123822e146a399c78d0e654486177806303a642c488b8feea227099c889511f9e323cf46c68e7505ce03f4134911d83a2446e1b88ffea2330fec79651178dda1f4c397511587f6444e1358d88a2230fec1fe8ed2a21f0db41b78e66a21b075c7ff475b8e6a1d6a885c7d70d8544261b8826714dd441e08f814ca20b00c400d844c80ff019c03f4f8f809e3e3a881c1dd01dd440627990dca1ff085411d50fd8c82044413d82f3081e0d0a831d063053d3dde0478f768abf157c7bd50fb820a136406846a98d520342851c063214543e608c90f789ca03ba87ac25f00fd4066143807e8d4f017c068805f0d461a9c3eb87d30d1a)) (q (ReplayFast.packedGroup 6 0x1bc635b845f01a20da437890231b1a34a47588ed50f960f6c359c6b31ce9408e10982e706d2408c1348d671aba0ffc1cf9087053e412c396502384260b9c1b490730dd6412c14f839f1aba3a5482887cb1c4e057c72846f184260b9c1b486f11b1a09a483986eb1fe6412c34a8299056241ac83d8e3c8de30da4889821305ce41cc3758ff320961a5414f8299073e0ac46ae906b20f6389a22fc6b701a20da4378845f1e7a3abc79682ed073e074c109829f0df61cc488883d488bf1bc435b80d106d2117c8118ecf1e5e099c0808ea903920ffc173804b02ba38e40cb900703ea083410786e31dea1c44896502385ce084c8118eb11d2a0ffc0e6810104ce4454839502384ce408a817c1210fc5408e10982e720e61bac825829f05320e7c1588ed520ce07240ca90068de303440b083888d6f03441b48e9f1e323c34789839f05da1adc6f982b705361bec39883fb210d1ade74f8f1903a63c34176839f1e2603441b4808b0de235f407e86b71cce01a48178ec907fe0f54811872d1c6e412c0298129053e0a6c1068211056200d43b18eeaa05f3a7c35b8e6701fa074c176839f02b638dc1fd827300760f54038905b0e5d40a637d873107a91bc674f8f191e1a3c4c87d86f102c23b22353c06b0d4d14460828510a047072485850078202401a33dc1d50cf51aae17286aa8dfb0bb437e4763803e1d8a80cc0832075090603182409f5b018c8174f6781ea40a2299c5310a6511be036846e8fd303ec87747e785ce3eb233bc0650ced1f960e590228fc70bb483f4297810e0a5a3efc4d921511f6617790d48faf137482047d5810642323e9c1cb220d1f4603690188f9f072c86247cb839642b23e2c4d7219d1eee04190d08f6f0bac826407580be01d2038c05f00e101de02f807680e7017c03945f58cc617d22fbc6630bed17ce33185f28be3198c2f845658cca15922b0c6650ac105ee042817a848f018c12340a18106028214ec08705390a66043829882fb02140be4183810a060a233c06508cd026e041809a891b0224246446580ca1192235c06508d511a6032846882ff02140bf424b80c6092a127c063049d09260318248849b018c126415380c2054a0a7c061029d0546030815089170224245409d8106027214fc087053d123e044848e8747199c1d145678cca159a2b1c6650ac50ea633383a8874f199c1d343a58cce0e9214dc0870535060604281808f630f1c7b347ad8faa1f2a3d0c7d50f591de63ea87788f371f543d046d18fbe1b4233ec7d30cf91c763e9871c8d6b1f4c35a47558fae42f233ac7d70ce91cee3eb8754824f1cec09347398e761ce2394c73b0e511c6e39d871a8e0f1cec38346d98e761b623ccc79b0f311e163cd87848ef71e6c3bd47718f361dc23afc79b0ebd1d4e3cd87528daf1e6c36b441b8f8a106a3d7c7c50f6d1ea63e287ae8ebb1f143ae47518f8a1d423d1c7c50f451a0e3f486828f1f1fa43d8478d8fd21ea239ac7350f1d1d9e39a87668dcf1e34373478b8f761e2a38fc7bb0e3d1b863dd86e08cf31f6433c466b8fce19aa3e6c7e50cd51f263f1866a8ca71f44329473d8f9e194a357c7cd0ca51a0e3e4865288371cf420d41278d5e049a00ac68300291a0634080148cfb19f400a46798cf2005233ac67500291a6e07d805f0d35421e1cf81d305da0f5283ec05f039203f4134803b032e1a6a839c06321d9405e0918061202d29be0e48a6ea08701ac83950158cca421a7dec08f1f793ede0478fb69f73023c7dc4f8d80ba3e327c2c06d1f093e260898f889fdf045c7c844998122126205cc08b017102d604580b49ee301ac7b8425780d6095a24dc09109350976035825c84b301ac12c425b80d6096a157c08f055d0a9e04782a68553023c15442ab811e0aaa7bac08f1ee90ab604782ac9ef3023c7bc415980d20562059c08b016502c604580b0816f022c05b4f6f811a3dba0c7c08d031d0636046818c88e301b4238447380da11ca236c06d08d93e662128f989f57044c81e4f6b80d63daa35dc04b020e019c87a80d11d3e012c0838f131e1a1aec15986e88d7b130433746bb83be3c4c17280870d7a0fe435d829b0e170e5c37ac30307ed1aee37c87d30d751ba67c68eea8d7b041c033808b1e260b9404386bc8d870c0c83446bb83a2018435d838d21111af60ef81d100c23fb4348c4d30d0b0c0c07740d188be034478c8f3d1d623cbc173808504261a4476a81010d0a381415b8267080a1aaa342cf3d0d223b547588f2f1a521a146c683db0d67057c71e46ab9f560a621edc26902020724109808505ce018c0908197215600ec80a84030d1a1f5c33a86c30dd20054537817d20863fbc2da853107420f6a342c08b1e7a1a4476a81011d6207247978213010a0b9c083804b02ba38f4202819703ea1b843dd86fb05320ac434280b50d4716240df46919e5e084c75880851e7a0b9c0ad8e3d0d22381407b82b70082067483e46919d62056c71e81211e5e084c0428f3d05ce018c694808b021205846c680fd04d200ec80a868d0d1e1f5c3ec86750dd21bd4359801520863fbc14c85b50cbe0dac15882b3056a3bf402a80b1032a13ee0a085291ef50f6e32f8f7a81a3117c38583db225e0ba406884fb1d3e35746eb8ea91d2a09a404182b704260a6435e90d289f7074c27d80630d2236046fe8ecf01fa) (ReplayFast.packedGroup 6 0x44448a382b5056e344c6dc8121007641ec346868f20b6404c83086751ff2091c824829f0b6a0dcc1b58d1f208e05cc27d4d1f8b8a104c26984611a3d451e10982e505321be482d9146a297171468fc4751c151c2e385845f1a3e44440af8e5a8d9305ec364829e9a3f1c2c00a872b1d86015468f80fd08be084c03182e5010e0344718812120f600ec346868f2026418433a8ff9048e412414c829f0b6a197c15882b50742452c27d46a38d4602c28a5c19502e602c43aa810d22933b7c26c91458ce23b82385c01508be1c2c0685143a0b601d2844c4f11f151c2e0b4870b1fe61a5483d911122891c2e8a1805503be03f410982e5048e0da488891470d1a1a548308711053e42243855147a0f645160b18e1ca2871cac88881631cc1450607e907b00e200fc72042d78de21be200ac45f002a03dc16b8de31a7e44fe0b0912ea15b056c6dc42d7802a041422f82d71ace3b7c856913d9f563b0a856d11106ca396c0ae8e3085af0414078845f215a367c89e805505ae0ac405880b503721af216bc0d108be42b489e821305ca0a6437c86fb20be407c12383692222354c0ad8d49024204146cf81df017a03c416b8195040a1c2c0bd42d780aa02c405982d704c144f689d90b11a9144ee1b28d72a26f03b41fb50ad82ce012c08280f108be42b40b0912d226e06e433782d72273130405a513782c244b402580b3223f12fc888911ea25b444474250ad82c244443dbce6106ca387200ac45f04260b9485680151bc6359c15b8299213e1a848948de32242448c71840158426018c1728087225a34fc15b87b70532171437c909f20661a84899815b1aa60744091814f20da118c2698d9908ea104c20e8015008a364a899cd3f226a448c6a447398e7219aa896c16702c244bc15b912ca25f44446e3512d84260b9414c909f0d42444470e8dc7225701040ce809aa247010404d50ad88be42b48918d6722530574893512382ce42c60ad91111aa542b622f91231ace012c08390b104260b9404382b12159449e8888e5aa247117c0b6911102c6354a88fc6bd1d09446670e911186e240068399001202d42b614c86ab0df2417c1c682468d77058470e445f88be3b2435d9111215944563bd873ca223097c1368eeb009e101408081c905ca43446f9819903ea1b7482a904b056e43be04d800505314346083807ea033048c0e4869d0d321a7c819910b0dc23fd40bd81f506d20e5c1fc83f68dd33f442c885608d77117c76481010dd235f480c805f020207241728087080a41fc77580550d760ac4877803f1e3e43440ca80b1021a3c9c86c8079220f1a3434986950eaa1b8438890fb83f6140418d50d1880a017c08082e5201207d426986df0dc61c4418d862d21a243d682d8078a1a3015486c90d0a1df017c08082e5010e01c434d868d0d261a540ca87550dc21c4405881fb063604342808f268d770b9404383150d561c3400286baa1db07240cb803b0d35436623d8f2321ab107422650d19e4e043489450cfa13e0a62862c211007a1bb2374c45f1d92040437490199be6066420282b705ca021c80c80050d5542f630682dca0f3010c108809b20f20a62374cec90202041c025840520fe1ba2858d0670d471a8c05a507f810e0acc10886aa88bf117c6f982b701ee41fc85681671c6e0674020809b0d3a40cc0b08e67071e405a83fcdf301ee0adc17281691c6e0674020901901361a7482d907f00e235f283fcdf31c6e010407b819d01361a74819816120a3399c1c690168b2f13643388f2888bf03441728087011604242cb905104da3bac1398d7d08be41fa856c2731af941462cb836901a2414471b83651dd642b408280fd1e4e3eac6be50ad86d2042404582e5010e41fc6be803b00e21a34812904da02e4132855d0910cdd42a621184210cb5424602a82d7098a02d2846c2d70cdd422608483f9040a0c5415880b0a0ff0da40ef806702c2399c03081d1202e3e9435484d307e603ba828c2e520d6059c1588d7d02b603f473381d1207e405c84f8fa505321a4c00280708d6f01c47fe90168b2f1adc6be82730d6e35f4068872b0b2e3cf60b48e368b2f3bac07e803b00e23cf40ca8597209b058c7334f3d8d2a1c4402a810903be0b9405882b1062a0fe41054597807603f4038868f1ff204841b181410d1a442c812805f1a4a0b9404381d1029e1d540be85250b2e3dfa395c0fd05ca00f415982110ddb0a6437c86bba0b601c235bc1671c6e0d9477581611cce1aec22fc1051f563c9a130c4bf0cdd034606883690d6e098479e8eaf1e5a0bb41cf81d304260a7c37d873107bd0b060ce902e84c3117c35b80d10e561bb47548f2f1bfa3b3c0e983ff03320e24205826704c2360401c869a84c3099c6fe8ecf07fe3aa40cc82611dea05740de828513ad0986173826101ee010c16090188e571adc13380d10d6e1bb4754845f0712058439550419fe61a54038472b9e5e37f46c0911906d21caa811c75f0f991cae01c80f705ce074c39580708ddb1adc173845f01a20da410986ed1bae0adc81182988ddb084c17386ed20471be482f8267048d1bc682f90728ddb0a7c14c839f056e381222fc6b708be1bc479e86ed1d5d1bc622f86b701a20da43788ea91e5e36048118ecf07fe1f2c81dd07d225639aa811cf2f03a60b9c1b4838902b6446471c872b20f5))) (q (q (ReplayFast.packedGroup 6 0x38ee0f4808b1e8a04347a4915102be38ea7a2c08b1e8a1b0c7a44f4581f607240f4808505d6018c8a88f451c7641b40948ff320e63d061b481589df304a40ac46919e5a4444738869101e203fc0798f491c02022c36146918426021417580630d22380401c80710d1a1a3c83090551ff20a6415d815b1df238ec090819d0cea050404e8413094210d47a08f4b80ba1122348c1e900d2084c17580630116042434886ab1e951a46084808b010a075434886a50eaa412c346829900e20ac401d906b1c751b0e0f480690d8503de00a8f131e5a0bac75780d101ee3b4c80382631df23eac7a49009020607240428063208e40cc8af8f94a01313643388f4aa00f00547968f131d5e44447cac1651ce1392e0fb809d08bf415436e40f7802a3c4c08780f704be098c77c804f00fd03de00a8f2d1e263abc88881611ce1027e854844c802b117c00a8ea9013e3b3c07b8e4b1b013cd601c81990d35392e17382670202101488e903a81ef3aa476782e704ce101407b915f02ca39aa0a6c68b074503de0e481010d7e409438886db062a07d415881950332419c6fe409f88be00541338ea905ce027c08280fd1e7236040a680f7202e1afc7f98247041e3eac77a409f88be0054754809f04ce3604173911d02c639aa722c37d0cb51bb620d86ae8d570c0c7ca44ff80a601542dc409f802a3aa435584ff013d1aae026804f0b7338e41edc3651de9027e00a83db1bfa117c1338ea9010a0b9c0b081671cd638e40918371202e067402085b9013e1ae435f8ef520aa3fcc04d82470d0b0ac410682368b73048404282e706e2027c86d43db81a2117c00a82671d520b9c0a683db09ff074407b43db82ce38e4090808b021e021403184ff048e083c77a85b9208e40cc1ed45b99e6a3eac79c44ff8dde3e941edcff501ed05361b880f782c239aa00ac45f04260b9c0a682b705321be482f905b01ee024c043801504ce1aac839840506e23a54728815b0dda05846ae401588be084c173814d056e0a6437d86e101ee00540e48199080a07d20a6c45f07b6375c06884ff02991446861850c89ff13fc0e7851089ff0404133840520fe3a6c02a8213010e1aac15886851aba391471384ff01b2035c0868ebd0b7201c403c803f08f63ad486a8eb89c8b04041738063007641ec34d868d0d261a540ca87550dc21c4405881fb063604342808ebc8d0b099c1098101010e101435582b101160b9c0318067020e419c0ca9009200e134c1b88e5103d21a120a6c45f07b6099c6eb821305ce3a540a6906b0562056c14c8e511a271be41b886f0829b0f6c6eb8e9508be099c068814d1aba389c83d868d202641cc1b881631ca105360a684bd0e570764288c6711d7d053613382e7029a059c6ae815b01fa446c728414d8a2203f40a68d5c8a23389c08481df04ce022c04382e700c605346ae907b0d1a404c3aa907309a60dc472880690d0905360a684bd82c239420a6c2e706e205321edc45f01a2005425e82671a2644bc2888d3f07b61af60af8db88a23099c89781e9039207bc28886a382ba4482288c267020210140f782e703ea1b6c1818411229912f600a845f01a21a8c2888269039204041098087097a014c39584050d560ac427f80d901ae043435e85b900e201e401f847b02be390673d90d51d011af60af8e8489ff1014029826902020b9c03180b1016a06540dd900903ea1a6c26986df0dc600fc82d905f0e2201e4824831b08b6171427f86bd1eb23e2c7ae472b84d244422dcc101010e0b9c03190fa897b09a439581c90202084c04382e700c61014888907d0d56387471a82b100d2015425e810d1c92441c72244bd880a022c05880b5032a402434d8e4b007e12f472045118202099c202907f1ae6015410980870d560ac40e482e700c644446a9806903d2409c0ca80b1017204342508d9f0a2216e2813c08b00c64024269830301de19c40868da109b2367a351c01508be03448b186a322ca099c02581070392040410982e700c6453c0ae82b10566398405a84052012409c0fa84d320be1b8c82487110b8a0c6c316830322ae18aa8b2c45f04ce444422f5163802a117c0ca90670562099c8a75161a066457e1b890168d47041c22f82670d4541e615d9078a2970d2c1d144638426018c038868d204a404c3aa86750f9e4124269841308c6452a8aec4a90139117e74f845f1e19454601d80fb0392021417590ed00e20fe4346915101b245328aac63f0cdd3d168aa84d700da3d128a8c0ff05d6018c038868d229a1d5407291549e6b454426b806d1e69456e08681bb097e02ca867c2b1219d43ee34686930d2a1d548a686e10e220fe487d514187f245343464e4581e2036c03c914108f639148acc41d08d9455e30584faa2ab136434881ed1e95454e2a78152a2a3136434881ed1e75432e3aa90ca8d47005422f821303de012c8a882b10d45453e0808213229d4546080914f810e101435550a18b2616440a790a102f9392e2698e4909b2392c0f686848e1713642dcc6711b4113ee30385b9047d005622f826700290dce7d58dec802b117c10982e5002a03f4385837309f6378a8a6c213202641848a3c247053e0da41cb83f68ddb03f483d8071007236e21b9c70b002a03f422f821305ca0dcc0ad912f09f70adc01c86ec86e71c2c00a80fd08be084c03182e5010e) (ReplayFast.packedGroup 6 0x22c14f86f9209640cc352910d09a6354c03491028e5b08dc1758213002a1cb4702839f053e1be4819910d0fab05846e3472d85d6084c83a906705620a6437c903320be0584358910d221e398413190728d63457c73a46859c0a44841cf829f0df240cc886815d1b8d165e0e981c91da913de0ca90670162359c02981971a910a7617b801485370e7c0e9836d20520a7a11bc0151d3e34947868d891afa0a746f9803901e608dc17a868505363b240e484f70b2e1ac406d81191e4e1cb403987d50d1a1a4c15e828d22161b840bd817f03ee04942d18f7e8e5b11f423d8f1f22b23c8a358c1c901e600e46928f290d1a1a3c349910b20aa1b8404d81f705620af4146834102f605fc3ed863d024a3f4479385a30ac1165e00a8e9f1e1a36246be829d1be608dc14d8ec903921a14079803900be021483c8eeb0d620464793859700e61a3434786930eaa4154370809d09f207da2cbc0f30072017c23e847b1e3e3c8c02e841d0b2e112c34c84a101391ac678680151d3e36246be829d1be608dc34280f305363b240e4803900be0214358868d0d1e1a4c3aa90550dc2134c04e81f7094213e439646b189ee0bd407980391e5113de0e4868505ea03cc01c805f010a0fe434d81f504be1b7c36e86e104e2416c82a90111dd601cc04d809d056213dc354828d14de18ec71b833f0d62046479344f78942134c27b8f270232399e320851a8537005474f8f0d1b1235f414e8df3046e1a1417a80f3007204542048f190536032c794868d0d1e442c82a809b051a05ec0918e66853700547868d89053a37cc14d82369ccf056c7334f3d85a619ba78cc409022a3a7c6be868505ea03cc01c8e3702420a6c0658f191e5301c471dc25f212d0a6e74f8d7d0812045434282f501e600e483c8eeb1c760a6a2cbc0850b2e1d5214dc68501e6077c204811505ea00e4038825f06760ac404d869d0d3240cc830829b072e0fdc1b4904c9e331a34347910b20aa05ec146809a9c771a3c82a809b05623d12342c199033a3cf476442379b1235f414e8df301e600e47868e9f002a3c64176839f0d0a41e425f87891dd61a64346825f0136027403982b1094208dc71b86b11e4e3ca408c8ec91c760fe419d80ed0a313ca66c48d7d1e1a3c64176829d1be603cc34290791dd600e474f84bf0d1a01cc3c4825f0d32027404d82b1046e38dc3588f270942074c02f8085002a045481380ed09a60cec35487311e51409e08a85188d63016423e90d91e3d08de25f86b102420b040a0820d087208dc02e8f1e8d0b3a7c78c81d31e1a0e7c1768d891afa0a746f980f30072017c042801503323b2408a902700e201cc12f82711dd60bdc342833b05620a6c825909f0d4a1a8426987bb094213dc396c5191e4d1a1674f8df3033a38dc02c825f03323b247868f19073e0bb4794872d20960a7c342829aa04f06647648115033a38dc78c839f05da1a348308fa9053e0a6c10882b11dd60bdc7948f4585060cea794c3f9210e056c887429d9b1235f400a810b053a097c79482f504e23bac83a80551e893ca674f8f0d204e3b2478c8f291b1235f407d8f12a04f3ca414e825f002a042c7868e9f207206d40dc8e3720763c6417a8409204e0cea81dc1210fc60834108907d1dd53ca614e80151b1235f40ca8f28a07336246be829d002a3ca683a82711dd50a7600a810b011636246be8e9f1e1a40e476480fb053a1e2478c82f51e5200f401f803b1dd63c7c71b9075205742440dd866e9e5303ec0e4869b00e20fe43468693204a442c37081f72056399c09187cf202e05ec0be858f06d20e5c79481ed07ed40ae03481e90d861aac8158f268f1312fc3468071000600143f144bf873e0bb4885906120f6003c14f429d81f607240858195032e41d471b8eeb00a6084401e80b1016601c415882d50d1a43148308789019e0bb414e8f1902ee19bc33884bf1e52431c7935039802a36247868e9f20a240e478c869120763baa348c40905ea042c83a805505a21a4284ac0f7068140e681c81b51c6e04843f1820d04223bac02a82d1050608da83ec05501a141ee1cf81d302f5414600a810b1b123c3474f819520723c64827c40903be082a81dc3651e7940e66be90751dd600f408582ed073e413c37c905b00e203fc79383651c6e41ac029915b204f0b5433750098d3e1b841c981f49e270bb41cf83fd1c7539c630882de9c030444025807e84370b4c303821b0479362674f8f0d1c023b247388df3002a3c4c6c45007805608f2789c0f50332072402182bb01360d9434e869f1c6e40cc370815d20a207d2738c0151d3e3c347008ec91ce23c4c78c4f9585ea07b487c4f139e923bac1b28f129e93012c17a8111050241d47a2c2d1067e02d4796c60f1f013c4e0b58e369da707b43554e7185da0e7c1fe8e711be6066407a8e3a9ce30ff41cf82ed022239c47698e3702ba399c887812321293b4e025812106ca1f8c775820d05020342738c3fd073e0bb40ca8197209e38dc37d815d0e62443c8434e3b839240e2700c01502ce38dc1b28d899f1e3baa348c0b5068206e407bc60f0cdd03461688236802b005475780851e5a3c4c175806301a203dc6c49113222239c40f486911da6072407d8e3b1c0200e40cc80710d361a34347869307f21d5482a86e1229a134c04e81f701b2128427c85191e91)) (q (ReplayFast.packedGroup 6 0x18c04587b701de0af427b469984c2084c17586a31aa607a403482f50812368434c825f06760ac414c909f0d423a0234cc26105d61a8c6a98df300d207a46d08d3f20f235cc20482f5229a1a64141833b05623a060ad91329b43102417a808b0d2203bc6b984d304c61ba40ea86ab1b4137ce0ca815b1a9244d483a913a8d470bd4175821322be444435c825f0d03412c74382988cf71a0419d426185ea0bac13080931d0219ec35190791be6057475c81c91f1e3b0a75cc2eb20f23e3c12f8ec31c6a0104804809b1d0f0ac47944df383d20bd430c8ec3039237ca30cc0670502013c0ae9007037a03bc4f2821b0c320cfa6f9c1e900ce0bd481c8ec28d47024c351467b9d020bac04380630dfa37cc83c8eb903da19ec72d8e611d0e3e347d58e7b1d0a011425484d91ecd19ee7c7812305d6021c7618f0b22be19ec850902520153ae674082eb1be641e4826825f00ce3ae480dc01900fd3ae637e82f505d6084c043806301de134c3aa86a50db6412c14c82b11d720cec80d8e5aa09b3e3c81dd1111cc137ce04981992242396c0268df29d03058420482f505d6084c740825f02ce0cec15882990df2427c81986a1225640a68af8e1c9d03077c20482f505d6453434c86e320f21b14730828102ce0cec70e82b122451b8e0ce816722310986371826120523a0437190291bc607240f4806705ea1a8c81cc7b702ba06f414387eca05307a403382f505d6084c0438063011603bc269903904be40a40e484bf20da1aa40ca909f0dc207d48528298a073019c0f4808b207207240ea86ab1dc140e603381e905ea022c07784d300960bac109808700c612fc8368195213e1edc14c82b1016a162489481be84c309848978e8184c63e3c6f642618dfa098474090391e921f4a81cd0290116019c17a82eb010e3ae40f690390cf6048c85081f722c21b7a81cc2631e923c2a814cf491f13098c7614eb985d6021c03180ef09a645848234e8185d6084c0ca84f720ea0ac414c86f92066457c3e9c2631cc1098604586fd00ce0bd41758213010e018c13091111cb61edc0f68e870fa641b4354909f0dc20a640fa81f705620fe42d183410c7a44b23e9c1ed1d0e137c26c8e81225a18f47c447b785d6021c03180ef09a61ba41fc900284c3012c37e82f505d6084c0438063032a13dc05984bf05620b540f6829920961a948888e8709b2098489646fd8392074472d46e382c21b8a374c2eb0426021c031904720da417c84f91468dc71b8c0ca86c51b8e06d434887b68d8b077c20482f505d6084c0e881230d920e5c1fb836920021b1480b46e383be102417a81670dc6371c70e907506ca3982371c2eb0426018c0e884bf225e457c362c25f0d720cec825868185620a6225fc067010e022c83380ef057b0ac42699064824b08dc1758213010e018c00a81250222042c08a81191aba36346b38d3f0b2e367c1cf81990d8a1b2414f84bf03ee000c82586990d4a13e404e4125846e0bac00a81251d6235743748e95039a1bf46eb82bd1ca21b8c0d0841b82ba389a15ec6fd1bae1ba474a81cd1a320bac109808700c60ddc0b58e27008206843e9811f0d721afc7d2868120aa3fe48258ff30d5243bc04e8141049e0af421a85290b6a118420d87c89d3f0bac10982bb05321be482f8d7d20e51bf63748e95039a0bac0bf81950dc70ff41b681f50dc61ccc1ee46e98dfa1ba4686c4bd00960db40da8e2703720bac10981d7023e3fd435c86bf20963fcc1b2829920e63a6c158825f016a1f561028f8d1f560d1430784c68dfb05fc374cdd7097a0ddc0eb829d853a1a160b38e26853b0bac109808700c6010408f8ff50d721afc7d286791fe61aa4209824f09a611842e284751d7105fe175821320ea419c74d82b104c60a641b682d6824b08dc1758213010e018c00a829d0d0a165c39687d51a1a36346b3839f0fc61bf4362829f024a0af40fb86fb2096407c35287db0dd205fa3eac2eb20f21f547c78efc8fab084c16090a30fa91cb604982eb042606648908d671daa0e7c14f86f9206644340ae8e5a8d0b084c79186851b1a0b04851872c8d0b0bac83c86851dfa013c74f502785ee3ca631d833e8d0b084c16090a30d093c8e04982eb042606747898d8d226a0e7c14f86f9206644340ad8d529e273c4c0b38e3c9e270bac109839f053e1be4819910d0d0b05840b38e1c8b23443c839429d846e0bac109808700c60054342829d0b2e3c4c6c68d3f1ace0e7c851808b0d8a0a7c6a981f70df6412c034901f0d4a05fc26985911b4207ac78fc2f701dd3c4e78f8e051e26378a78fc01500963c66143807e8fab1f540ae8f131c611f567898e5a853b1a1411b8213053a36343f190a302421cb66a9815b1a910a763428237053a381485187d4853b1a1411b82eb0426005414e872d036a1aec53786f905320ac471b808b00ce0bac043806303a24444823825f09a60cec10080ee9d3f37cc71bc1611ce937ce8888d7d84be01fa537d03302c21ac235dc2130fc6428c09086ba8d0b08dc175821314de165c3428d8d1ace0e7c14f86fb0e624302342c2eb04261a140ca82eb0426419c15882990df240cc6be8ed5032e38f46c4c15d0d6135f60ca90670562012c03f821305d60a6437c905f04be34961b6907294df0a740ca823705d6084c04380630e5a363469f839f03a6) (ReplayFast.packedGroup 6 0x71c17a82eb21661a34809914d20e610241b486fd06ca3be4718417584d6098417a8463053a035c08c845b0582084c175836b053e021c03180710d1a1a4c8098755229a1b8482483f922923cd40fa81751a3e19d222dc2eb225e116c01c8f35228201c2160c03900761af214ec2f504260bac1b5829905620a74346901320e60da416081e900c6021c3aa84d307a613e6014815885830bac158912f08b60b0479a903b07f23d1214ec071053a00dc01f80391c0e0a0c11d84c580661132231c26108c30bd4175840903be45343468071007200ec856912e85830bac043803d0576371c6f1812308c50a768598071007237b2130c26104d60bd4045810b05d6018c043829d0d1a1d5426983d30426418414c82b1053e0e5c34986e120264094839836908b60b04262902885830bd40858053016206540fa83f906820b041fb445ba23a396a1e9c06903d203ba160c0531fce06ec07b80b4853b09ac859810b05ea01c401b829d05820b4411c42c181160bac109808700c640ec761806903d203bc3db84d3032a41b486780b0853b0a0c085808b05ea40ec761806903d203bc3db84d3032a1ba419380b084c30bd4175840903be0a74346826122990a760ef84090216022c17a90b304c21ba426980ef00d20a06348903a84c3042c71d4173824a05cc00a823704c23ac41358dd7007201c434690131a490986758826104d6073474a82810d1a42cc0388e9b007641d40da8e2685030bac109901320c241cc1e9829e84c33ac41308e9504d6042c175821307fa0db483986eb0dde3fcc82586e10d2a0a640fa80710562065401b80b084c33ac4175821304d60db483986eb1fe6412c34a829900e20ac401d906b1c4d05ce0928237002a05cc085811504c23b541359111098a1aca130c59705d6084c1cf829f04d60daa0b9c125046e09ac0b941799b8e0b0470e4173824a08dc1758213010e018c00a829d04c2074c2cb82811c0a00e4038868d0d1e418482a8ff9053e0a640b981790576056c04e86751dfa38f42508413028210d47a58f4c8503074c694859705d6084c0438063060a024c140906b1c7a048401d80710d1a1a3c80990610cea3fe48399049053e0a642da865f07420e6c0b981410a521a0c37f83650591106e0dc866e84c3005411b8125053a0bac109808700c609841b5829f0cce0e7c1d08e05007201c4346868f0d26404c3aa90551ff21b84839904909a6197c20d8e3d02b63b540cc809d03ee128427c8e671ea5106e885846086d70bac04380630df2412c82d905f0d4a01c403c904909a600fc01c845b0b8a381c7c58e0a84c3005411b8125053a0984175841b05020dac76a84c51c7a014c05880b503760bdc84a44c5a1da00ec038868d20260e3483944bf8c16181a1b5c08b00d20bac043806303ba41ac71e803b00e21a343aa84d31e3d09861fc836b04c242047028f351da909861fc82eb08363b548768e3d0502098220dc2eb0426021c031839f0f120a7c0ca86f9209641d482d905f0d4a42cc03880792092134c01f845b0b8a3c047c58f0486d70fe41758213010e018c20d90811a52381401c80710d1a1a3c88590130eaa41547fc90732092197c1b5815b1c7a1186090819d0cea05f404e81410b6a118429884350dd9106e1fc82eb097e420420d8efd20d60ac486244bf840a41d220dc3f9210238f415ec3651df90a761758213057a39d41cf8789053e065437c905b216601c4730803905390af6175911c853b41d46e3428185620b448628efc84c3014c05880b5032a06ec34d866f007e13147a64125846e005409282611aba0af414e8e5103d2044403382f505d6084c140841b050e057419d83430562184414c86f920be41cc1b481610c3a19ea20dc1e90222019c2048e95039e3afc143815d0d321aaa140c11103d2019c17a84bf0dd2134c077841b1d360a040b0815d0d3112fe0f4811100ce0bd4175821300c6102474a868102ba389c34c87b7032a068425f8dd68d33389c74a808b1bae06f40d087ec8d030a0474d841b86ca106a14ec2bd053919ee7138e9501de0fdc04583b91bae06f432b81a10c0e207215ec2631f1e3a6a14ec72b0222019c17a82eb0426021c03182bd0cf60a7474a837120e61bac3778ff320963e94370906d053205440fb82b10b260cec75f828103da3a6c3db82bb0116375a14ec67b0222019c17a81df0dd2134c077808b1bae0dc414e467b87f2102474a81f506e21bc436f42bd82220bd41758213032a0af46eb86810d32077c74a81a11c4e013433d46998d02065415e8dd70222019c17a82eb04261ba426980ef003219ee1b890731d3e1bac74d904b050219ea340c195057a375c2048e95034205ac71342bd85d6084c83382b11a260a62130c2f505d6084c043806304c2035c088810b022a046469f8d671b3e06640e4868104be0af438586a520960a64158863b06790af608881191b3e04546b382eb010e018c1fc82bc8d03072434083f90e161ba2340c1c905d6021c03182bd83ea1b6c385875484c30bd41758213010e018c13086a31aa601a40f486991ace072415e825f04c635cc6d08d3f03321a040fa83f9212d1a0634086dc9b43022c83b907501de0fe40ca9004857b098434c8d6703920bac3518d5303d201a417a82bd1a7e066483c87b71ae600641419006857b07241758213010e)))) (q (q (q (ReplayFast.packedGroup 6 0x3af40bf81bb009a0602094d0730dde3e940b08e51023e3fd2092ce271f1e0d9474d40a19a1a05fa020c0d1046e005409282f5008204a40508d3f01f203d46cf8d67081205cc0208129014234fc07a90b11acd02860508167028102860b3815d014104a602082f501e204a414e81f104c6367c6b981030d22359a14ec05301e244446a9815b1ace040c14d8d9e8253014c14e815d02510a760788d7c825303c40948053224e040c896829ba2b60606337817985aa44e2094c1b5209d010617a8213017a02fc09480411a9244d469f812101f203d43648d9f1ace0e5c20481df07ee0da40c0905f20e605ce12f836a80830bd4078804122420f6c0a080a103d218640b980f506ca37b20a0c14102f203d4131837282f3098c89e4141828203d40818e0e8283378c07c8ede814344bc07a91268083058420482f5042602ec05f80f100c605e412f833b05620a6437c909f0d6a40cc350902902420a6c07c819d00821b140a0867d01423a1421a8f871cf50a6e8af8dc682f303c489786e30d8a38741b28f8f1cc104a617a80f1011604a46a481791ace040c6cf81f122221b0c6a941f184be098c8538d72830302fc07886f905320ac431e834082f31a4489d417386ca3b0a094c04b01e23c62092c0d1046e049409481730302116c0bc8d3f01ea359a0c0c1730252049411b821301a202fc0c08d8d1ace0e7c14f84610df5060602980f102f235f4888815d1ce905e610980bf073e428c14f86fb0e62057472d910f07fa421a0b9c125046e034405f816702b605ca094c125027608dc10980d1017e00540bc872d0252378c70281f1053504a600a823701a202fc092819520ea04a46b98263030104a610980bf01e204ec0bc84f705620a6437c90331b12084c14c86f920be04ec0bc872d032a0574094859082f306547918f131a7e05cc14e8180824b08dc10980d1017e0054092839902f2118c71e8f8f0579118e109839f0fc60a7c09086fb1c62118639883fd06da421a22dce0501ea3b521edce3101ea36e20bcc2370426005406880f1017e04941cc83db02c205e216bc21302f505e616b817901f239d47a9911104c63eac77e43db8426012c35d8a6f0df20a641589067016a06e41ed91111c6d0f6e12f82630faa3bf21cccd8d205e35220bcc213214605e216bce052146371a092c195024a0b5c89090750732065c7c4439984c638d216bc125032a3c8c094829d02c234fa14ed07502c2098c6b94129842605cc094821320ea419c15882990df240cc358910d0fa504a670281291b8d05ce1098d8d1aa604a61cf910d20de0a7a092c195030204a4791812520ea44fa094c21302f604a2092c181024a05840b94181842636340bdc39f06da0b5c14f417386ca40ea094ce3d032e3b52092cf131a9103460928015046e05cc068817b1c723aa413581291bfa00e4038868d204a457c0af8e6a82fb18ec1a0412982fa05ec71c826b1d52022c0858129036a06ec7678181216601c477a803f21563cc20c0c1c90d1a1a4c81286e122be07dc735806903d21b0c3558f390b463cea0bec17b1c7209ac7548195025237f401c819900e23b3c346902502b614a2094c17b1c723aa427f90751dea42cc346902522be39ac094814682f709ac1e88ea9060a048401d80710d1a1a3c88590551ff205f41b2814106c60d7414e8dfd01360b0c37f90571fa20e8c0bd818103aa149c2b0429d9d5209ac01d807106ca3bd4346902522be39ac17a808b02160b4434883d31d9e43b41fc861d068105f60ca819d1bfa41d41ed40d182e604947548237002a0c1479782ef03a609ac1b6911d043639ac77a8283053a0bbc135836d04363bd40e98305024200ec038868d0d1e442c8099055048e08340688dfd033a05f2068c4ff01a10a7671c829d1bfa00e4038868d0d1e442c8099055048e003c22d817d813605ec0be83991ee5116e0cc815b1d9d0a76177826b06da086c77a82d120ea41ac0ca8ecf07fa1a6c0fa80050dbe417c123421b841e42cc7fd824682e7049411b80151b0205cc14e82f51b02044422d828708c20cec1a1861105be05ac0278ea91bfa118c1588e39043601044f2809b037a1a740b090330a53457c7354463833a066471c81671d9d11867548dfd05ea04441fc84091d9e07240cc81f50dbe40cc8af8e6b03d2057430c85b888b7116c7008d8088b70a1c6c04173802a04946c0823702e60a76131826082e7049400a82371e5e3aa46c0817304c33e3c77a417382e636020bac3651c7105ce1b682ef041e091c3778fa5221a39ac1b2815d1c71049611b8015024a05cc0ba82611bae09ac14e436b823242d214ec0391a320f44175821300e21a34809906120e60a7c14c83c1069a1c82130c26b021605d4130829d0d1a42cc0388e9b007e00ec83a8eb52056389a14ec1c70216022c17a82eb20264534839840906e23a5472881cf07a613cc75f42618216022c17a82610d1a1b6c8598e9b0d2241d474a819503ea0fe4141907684c30bac043806320261d5483984d306e20f4c728417584d605d40ea81c9228a11840ba81d103aa071c17a82eb0116098414e8409229a1a340388079006e00fc140806908b63e541b582c088b71a44785436b8216022c17a847b1c820f4c3488f0b09de3c12160c6911e110a76085808b03aa07240e386fd1dc201a435542618392) (ReplayFast.packedGroup 6 0x14fa709ce111b4a06647094e358e361dca718c03900e1389e2e9865a9c43022c0468e8d1c4206846e74e1d8f921a243174e0b8cce1a2c1d44e078c220b72702c7af0e49380e3e48e018f4616f23e1c7c30f9137ce11786f09bdb1ebc2f94de38b6216fa0a6c667078205326d0c1771339363639483a48e4305dc3904d89840a103a6c0c1a1032e3762319c3050c6535f67ec87e09ae71a8429e4d678f3e1a1c32385be89f3037427c4d5d85f2087412c4d539ffa3fd2321c2f3042a09d412c4553958a2adc21d8aa6844b190c3268552829b0a4c0a642238446089432d4d49810e0b948364d29842a09e412c467580c6083c33a4d1f824621d2689c08909ba1d52686c1e5075e0632537c1151393077c07749c5822a078407749b789e211ca4d4c1df05ea10241fb493b8b62170247dc9a911f610f449d49a9888210e448b4999894a128c6da417b82f61192234c117021236ea0dcc4d708f606e423449698bc2097204dd08b0135250e04782fb01dd24762c381c291eb047c0918da68983130405a86110a39233609b8fe290eb0184818481980ba00d23f6c5b70cb51f8e176821306ee093c3ead11707b91f4e05382dc85330b9410882b305311ede12c801d00fd1e260f1813102b11cb627784728d6b13a435a472b839640d40a8470b83ca0ebc17d83f68dff0ebc7dc4345821602d219ec34501b20cf237ec3e1069e0eca37dc589015e071237cc7a30de316bc2df46ed8a4a14fa371c78d0f391b763cf85be8d9319a4362c5af20a504ae095818c8d7b1b443c946bb821a147235ac42508e911462de879b0f69111e223801f08a11ace25a85168d630c4428486ab8f921a2431a46a3821a02d2350c7710f991a663b5879f0b7a193429e46918eda14f2342c7c90f5e17da340c2a5077119ee2c6857c8c33161424b857a8b73161c2cb45b58f2616922cbc1890af9164619a84108a631b6433545298f1e1f6a28dc089010e17d2190c32121c113fe30f80ee897b0c4416243df87be26a2256c13f0351118e197841088b70ea482b86ce87bf0f7c33780850112116c3dc875f0f0a12b425e899888b7116c23144f78fb60d2c82b83a888b7116c1ef866e897b0dcc4b4445f854a0eca22dc0850112020c22d88190b0e16244b4899912860dcc3c1875d08bd116e22d88f50792104c36a86d90eba12b44cc86650cd512b604480830b0a250c22fc4ad0a06247222dc0850112116c46683e30ce6163430b89c908be20641e684bd133216142b6856b128634648118428897b021404486651efa159222fc0850112161c2c489691332250c1b984290eba1e0a22dc0850112116c1e188190b0e16244b4899912860dcc3c1875d0852185c4e4445b8cce021404480870d160e9c1e886730f921f6c2c686170eba3f442b289c9133210a42c28942886b0d2c1d443df886a27241ef86090c221e3c4e2866308b61f6a21ac43508be10a44a1860b08c727141ed89b688530224041842888bf26dc3b087070106021c1ed89c50c1a21d422f846184660b1a22fc60d08b70f2c43a43db8112021c1ed44358112020c3dc87af0ebe10d4309860b10ea271433183cb0f91115e193840c886b250c214c5070959104e04280830792069e0f981a687bf02240438609136e27141edc5b10bed0e66306866e86e7149c2b342d78eba1b52160c08b021203ba15ec5891f7603bc04581c0853b16142c0429b8b9a1ea4357428183ea117c04d4261873e0f7a11bc0ff01e603f470141f188ce06e68798074836b078408b90f682a701842a787d71f4e054a0c8c2e907fe0f520c0c2e907fe41b439983d482ff00fc23c846702f743cc0394179809602ca0bac5751edd05ce1b78ff482cf04440288f1882bb075c1bb8ff482b70dc47424141831a064409c857a82530cfc076851a824b1a3403a41218242136426f8f5c82433d8c26b8f5e81a316ec32d40a18852109c32d4077810e0bb48074041810e0bb41cf9062802b005406880f1008201dc6c080fb01fe03cc7678f391bfa04940ba80a11de901de02080d1002a0484767807702063ce407a8dfd01e2012c14d412182ce010400a80779c720d94130404181a203c400a804101f603fc07980771d2a3af46eb81211c4e0496029829a82430d9474d80a1a0ea01540dc818080ef034402080f301fe03ec05f8237002a01dc6f180a11c1d02f613590728143028470282f5081205cc0b1912e814309ac16b407781a2010407f80fb01e208dc00a807700a609ac050829b1dbd028602981b502b602cc88f912c80ef03440208237002a01dc135808b01fe03ec07880a11dbe1b0c89340a1811603fc07880a1017a0d943618280817b0d9416040a18116392488886c31c3901de068804101fe03ec11b8213017602f405f8063002a028476a8e311dbe0e7c090803b053e1b2437c819520b6417c33e907508263b0c13280772092115c2e281251db50286020823704d6034402080ff017e08dc00a80a102520b5c0a080f102f2106c83a82bc8283015415e4129842605ec71e412589c611d2050c21302f63d4a020c0d1017a08dc00a80411aba028475882f5024a375c07c80f51d7a3a5420481730d0a04a41b884bc824b03c4025812502ce3a54081829b1d7904960508eb11e923a6c1b28e26814304940508dd701ea059c74a40a1824a03c40508e950206)) (q (ReplayFast.packedGroup 6 0x34c00c802b0bce178c41488b711ae0cfc28f88cb04760c3411785091df50af600a88bf002a231c4418661057a0814045808d037a070409d85871176230c29286ed0b1e1da47e38554857b00543fd88830cc2116442984f901a622ec29288b7057a04ec0b486ed0ed210447e3855708ba233c2f39026857b022c04782bd027e38546d28e1706da0adc70d84091c310af6045808d1b820af2227c62104b9070e32f85b31ef5025e79083711cf9008611785c2802b008400a80970cce21a44bf89510782022c04681c31fb6149c0f789790b0e07020e1c08b011a3f6c3e681ef0ee206f409d853e812f00844078015004211640e184f9012e038406e808d12f21684227409788b213e4045802d003221a44a8890902b624c404c84390892025a0adc58508a9025e6e283711bdd005601080e101a60244045802d003202342c680150afe052c434897f101e25442c284490a3224c448480990872140c70440158042070c27c809702b600544bc42bd811a022c6df8e2106e238e4708401588b20244046808f002a15740458dbf005a0064434880f13120264498844d0c162074265415b92f221a422c808f011a0a4c40781771d3a0dc4727409788b2070c27c80e101a6023c15e8589012e156c28e85d302b621ac4c8899f126a0a4c2838e6d06e23c3a0adc0e101a61474048868b10de21fc43085070912056c793468b869a024404782930d1639ac1b88f0c8d170a4c1e0855d1c15174e07080d30a3a0244047808d135e267400a89cf128e15742838e5306e23a822adc63b2039025e15e866d004211640e18091011e02342f68607002a174c04b42bd811602347264097869a199c4348979130e260c1e0855b0cbe02562d78f7a8043070c04a8021012d052e048808d0b0e15fa010c19508b20fe427c80e101be037401080d30122022c01680290032023c015808d040a06f40e082bd0822161c1ac85390cb618ec81385d302d6147412f84750c5611242f6801509ba1a2c148854f029637ec6f891111b7d0a461488dc909463712345c9390b1e24d2148c4a5094e39f20a5c081011e01840a5854f052203cc01c80710d361a347668ec705d61d52148c3711af5025e04a819508b2070c1fc84f901c2037c06e802101a6022c0168019011e02346c480970b421a2c1488205037a0af4208881d02d61124813825f0d22052c3f880f520323cd46cb8da3008a45723f8ced122223b2a348ce5d1aae072479a4097811602342c38e4c812b116407080dd012e16840e184f9011a0254405895f12ae163c227c177052339541b88ea2812b13e40e18097089e0f0422c80e101ba16841a68091011614943f88095102a26440bb82910ce611541e8881d0cda0e94265872308621a4204ac3c10cce163c4878095133e20ce2848e1c812b2074048808b005a00643168637089a132c04a481d81c2034c403c6390a3d1fc627c80df01a6022c047808d0d161fc41b88ea31e220a4c15b82bb103a3c5c777861705060cfa3f8c0d3011e39bc15b82bb1ce6399414190268d17372c1b88df688b3037c01582570bce0972227c0e101ba16841a6808d10de1fc4433886b078605dc293858f0ac639541b78d8d0f0d025e0e186670122023404b857f0b1a115422c886f0fe2218422783c30a0e3f7a22cc45501c2034c045802d0032146422484591016257c49789050132140c704843b12c9116622a83c10cce213a22ac0e101a60244045802d0032113426484cf0c7e147a148c9150782199c49c828d887235ca04bc1c30cc20d34333808b005a0064047866d0b0a1124345891510de20544af8939087202642928e571bf20a4c4d74095805a0064224808f005602544a588fd0bd2396c49f823b10660a4c445409581c2034c0458081005a0064047802b011a11b428c8449012a200c49580990bd2246411d8831088208bc6f440958872140c75b8e7d1e663d5470481d102460184146829108aa116404b80952019113e07080df005a0064015886710c221fc2f485e310e6113c12b882110ee11d442e8441048a117478e468b8b0a070c333868b0fe2219c43083c30a4a1f343b88e130a791a2e2c2866d0cc20d3433384f90122022c04783c1100e226c32a8607109e202c345896e909f1a8442748078b0a0f04333892f0f9a1dc440386ec9137023404885830b1a0f04333889b0f9a1e642d285031209226e014802b0a4a3dec2d683590cb5201e2c2813f100d213e29286ed0a7a04fc40384391005070e3338091011a213c1e088a50386227c44b87cd0ee2226c73386ed0b1a15fc2c38e609ccf199c1e087cd0ee2022c04685251fb607bc29f813b037a398609f87f6911710f41178ef0838739843fb884f0782199c045808d112e226c44581c30276224635086ec9117229444d858f0ab2038406e85a1112e034c01680190b12224444585190892140c21c8f5a9cc305dc452884f0782199c44d8f7d2029396e30b89469b9f11042de4dbf9b7e0dc46e74e578122023c30389a50b5a110439ec73d1ca31dc429e4e4d840a07026e1c5af0b951a2e1e086670d160d341e08293029a0ea41b78dc30332067472b81691c2d384e22088728e2f1e8c38b4dc19c26065c0ce8dc09c83022c047832f1c0d38f671581991b5538ee33586d9035138e60d08e4c9b4308b41198840903b368440e4e378a4e) (ReplayFast.packedGroup 6 0x86a457c6110cdd22366cf84a71a8121ee47d892d08762582112c2250b95218e76b847b1db121663a490451f4a411c004814e8fe70bbc86b454b8a963a4c0ce8de08a9706840cb8dd48a8340947fa439183a2347a11dc2330b8500ee1c8854b0076179c2f4823b0aa21f8c284895b12f626842a089a68fc7009c00b844d00da01ac0348971137a271c4c5843d08ba39e41b88f1c8aa32544450423b8076179c1c8806b00d20e1c1a3834f0476256c4bd89a1134e231429285af0cce242211dc54b072200ec2f485e70a1225c44de89c7131608ec457843d0b5e1e941b285c080770e4401d854b00da009c00b80250aa20e4c47488dd11c6142447c85e3089a23b411e88cf11e610f422e8efe8df322346c845518722152c41e8835109220fc41c88430a8310f429287e31fb90e4601d8541110e23644888901120e08ec3d287c70aa20e4441745518bce17a42a889268a8301a40358387069e00ec46c891111660f143338901120e08ec3e641f19f3a1512009c013000a07c211dc06900ce1dc43cc86ed0b4e04ec0f7816e807700ec09d854b123e15040138017089a039c071806d00ce08ec2f18849124e25c44de898b0a0610f429289490a7e1dbc3d1802110f6184c33785850b42365c23d8f56847700ec09d823b122e26d44c087f312c108ee01d81690276247c11d8901124e241c48d85e908c6149429f882f10b21dbc11786f8847700ec0b4813b0a96247c2a08027002e11340368067004a25044b3894d12e211742f48463106a08ec431822f1dfe11f46b849418a96140c21e85450ede1da43d18fc7128226162d785bc92cb14947ee4941930a25042928fdd087a152c27a80e701c6019c2de880b044a270c23d85210b42365a2a0c91112b626844d8843d0bc625ec4d385251fba3f242a0491f8a9600ec09d891f1222256c4d0843d12f614942a0876f0ed21e8c7e3880b1fba26ac31089a6923f04ec2848901122e241c376876f0f461a242a88849046216fc2d88621123d154648b862d00d6019c48d85eb0de208a422c8288807700ec2a58027002e15442268964915f271c4c587f38a4a3f747e486ec8aa300ec0348067122224040b7890703de1e5201dc3f90a9601a4033855102de081401d87f30a9601b4035847b08fa251c78e403b807603fc0368069004e005c13580710d261c7c1ca8371089a1fcc23d847d1cf11fce3f98900911b09ac78e47ff88fa113478e455180d2019c2a8890102de08143f9c13f0ffd1546034806702de08142a8806900ce009c00b87f3089a353a3f9c551111a039c0718067004e005c46187f30b4211346cb47f380d6019c01380170fe60dc46bc8fd708911fce3f9813f112522362a5806b00d2019c4a385511a9e35e41b888c31142140c284888d0c1e22ba2a8c54b00da01ac034806708ee35446bd8371118615424b2c06d12ca25e623d847d1c7d2596036806712af351c23b8d44915f01a40338971115e26f421e83711a9d21262f385e31091254628488ae928f009c00b844c909320bc284884882ff10540bf48cf846223b2456c5870cdd0e2e035806907da0d3c1c547e39f9214f22a8c893087a229a2a5c06d00d601a40338027002e1f8c33988cf118e3a246d18f611e5634c445683e7070e0d1c4a385e7089a3d6c23c890711b2246c2a58551078a439a4a3c06b1e56019c6d1826b00da3d840138017105e11e42268f5a8fc7039c07185a101aa1f8c28f85190c7e3f5a49cc43d1e3924c632e8094925f1a2c2da49098cba44547ee48d38a4a3f742d28fc70f2122b60338027002e221c44c88931212234c22e88ad0bce208c453844d04d610f46ca48d39126221c0368027002e229c226892e8fc701b40358069004e005c338838911a6221c44c889312121f8c2f388ad114e113422e892f887a3d523f1c8d301ca0354036806900ce208c133826304d6366c6aa8d8f1b1635d422e81d7204e18ec16583431b060fe43f14909910e01b40358067004e005c7928d7f08f2113479048d380d6234c1b783711e35234e03580691cd20db473b48cf80d601a44638f2b06e23a22463c0e701aa201a461c06b00d20f9c1c448bf8d261d2423d90de832307340c848a585ce090233bc6770491089e32a8659044d227e157834f0769226e2c381c49117450c3b248839f4611d243fc1cd07fa400a43bc5751fc521ce110825690df15740c1486b885a196a434c2eb049d219e32d886189da17fc216849a90bb1f243d785f0909f1c9c3c2856290531ebc3c1481d80d6096401580ee901f19941a681771f99202e21e87fb8b6216f23f8c3e70ce51f0621d85bc8d23077c4a1468b887a1a6229dc64d0a7617022e9c66d038206fc02980b48ab7125c267451d8ebe1e9227cc7c90eba12c2228c5b108a217c2164c3c7045e0c2c1644459860a18c222ac0151c8217aa15ec79b0f810a3e3cd85be82471a1c324853e802b0054429888301c2034c048808b010200b400c808f0056023422c82bd08aa233c27c85e90c2e232c11d8829116e11d403f88d3045e09147758ee91bce3b9474c8d6b09b6117414781d1024603cc43a44f988aa233c42984f911ae231c07080d30116023c45b851f0a120dc47878df5056e0aec78a82831dd913e646588d710a6037c0698019005620a419f823b061a08bc1228ee688ab231c42980e101be))) (q (q (ReplayFast.packedGroup 6 0x3ae633185b11f3d1f4e18187d29d6b198c2d8885c8fa70c843e980ee9d630f341df87f89d4700c424f4ea18f361fea74fc3c5077e2ed274ec13f1d012efe1df8bbe92630d2c49845b58efe16d274dc01f04793a360138e8c9d330c9c17041fd83fa03ba749c20303813a36073849e9ca73f5c729881a9d0f1dc43d2481b89da0bf474346858fb61a147e8881a9d0f0abc019849e9d033da47e986ec9cef045c28f4e758a6206aa739c5af1c0539be3d98e6d8f7e18ba735c5090c5d394e7eb8e529cd30f341e28a1e9ccf399c1c9838d1501399e551838f16d13996100840e9cc30bbc4904e5389da394a72ec52706e63f4c29e4e5b870205ba72bc05d0899394e24f842d0856394a5c5c38d171539561c68b9c9ca7196c1d586729c9f0e345c74e4d9fa21e4271fcc4707262bb271cc39315d510d61df84348e731ce42034e2188ba172a70dc13f0dd9386621e8fb4933b04fc0f9899d0dd9385e0a485549c2b0e345d34e0b827e35f26a4c38d175d28261df83cd14111cae030872a8d0b198c3424d4583e61f7268dc28f0f69345e1e683c5143934461e683c5142529be0f981a4939b0bf415749c7865e10324dfc21d05f20aba4d6c3bf079a281a27bc3bf09ed261e33185b10d0913de33384f688b70d2c22d81a892d307ac0ac407783a601da020c1d3008122fe07f88be924309ac88d41b981fe06e20a9c1d902a50986176826091a30b9c85b47e781fa1f9a43ec3c31fc121be0ea886e8ab716142ad40f981f2457243cc2f514dd05ce0eb8172852f0bb414b47df82061f7a3ebc0650fad1ee62c387b890ef01746a4487189aa3512432c1e7130d217e18089688fa304443e847bb81e61eea2b2c3bf0ac921460f388768a37175c4e3404b809643420bac1e702e913063008fbc88530be47ba43db8852214405a42d787b6182416b89bf0a36020c04480870c1a21f41e58233058e1304382459789da0ab624e849b006610ac2cb82ac90a3007400f82a901da126a40dc64d0acd1ee60c4857e8f0719b43b0c1890d7715f432c83b88acb021404384348853036406d82a90066126a1edc2d70a36022404180870aca0f6c21489bb04660b1c382875f095e10ec49043db85ae18dc1ed45f589e6174e17e80ee8b530bf415443db8a3615941ed84a10c2914a6277915887b7198c30889bf0a520f6a2b2c3cb0852146c04480830aca21c41ed87b90ebe21922b2c51b0112020c30889bf07b61ee4260c75f095e10ec4944429939a184443c42d78a3619b40428089010e17d416b858d0d761e0c2b2899b08521d743cb85d3079626b442888790312217c28385a903de070416780a301523aa475584eb0981174e214875d0ec21b642fa8085011216343c185651336382c40d885f0f2e16342fa851b0942021404185070b521f240f788d11a2e34442e9810d1a35382e2fa8085010606a409f896c9c13141c2d247838bea146c70487829a2f17d428d81891c292196257844110c910a628d85f50851234630680850106021c3328667133623440c48d17059e3442704c75d08510b5e70482d71c1617d428d8e1590a210a6214885e90a31d843ae870710a10b5e16b86bb8bea18b428d84a110be141c35d42d78bea146c40d88f710be10a416b84129c17146c250866d1c1606242be857f0cb214d41dc85fd1c2713b424d4e0b8bea382c42f4e11878a0f2c42a4e0b8bea18b428d84a10a0e10a43ae8e0b0d7717ec35d4e0b933623dc33283c50f911aee0448083010e17e43118f390d7637f2704c5f50a36217c21487610eba1c1c49e88519bf2214430688d09bf3199c1df87c890a337e41df83cb10a137e63e486670106021c464846110a126b61e683cb103618343f749a38796118242fc51b0112020c04389ad0c1a21b44d183cb04660b1c382875f10be12ba2fac51b0112020c04385f50bee1ee43af8429095e217c4d1493d87c619ca42fc44112b917d604480870b6217d43dc875f0852268a28dc85f127a184c305887113760f2c33185290a3537de1a78382928b08c42df485f9bee2514306860b10bd25166fb89450c2637e443c4dfb8c6a07bc1828410928b25146fcc66307b616c43da87af0f361f241b085be9bef020c043823307960b1c38087070f3616fc323866a9be30bcc12d4def805e006c11e47478e8e0004006817a9bcf41041264de19ffa01ca6eac659070d09d613a8fe49b970acc869467789da0bf4301862a8027004c33b4dc5841e098c1234869842621a26e0c059028d36fe220893a9b3f0ee41658fae9b37319409f8a2a9b1f110421e8aa4813700e404d4d8d8b860af43184877827221da6b2c20f05de091a0bcc10702f1352614182cb2125351620b84a3091534c62ec84709a3f08747db409b81e6026c03849ef827215e47f149d181f601c24e7c9cf045a08c44f749cf93a208cc4f049c78caa09f411089c385e609624dec01f08d926d61e283491ef526c62c481c4923f01a448f847908f639f24d7c4771b4526ae293853c933b1dac3c985aa8fbb1f742d549898ab216824c3c577031d25860e5810110e92546842909f1a9125261b4870a850303d414049419f4e11aa496c54f029d249e6b18d6908ee359248fc06900ce353c47cc4771aa923ce1bb87ca91d303f413482e70eaa21d4346800300e109061098240919f0bac824421b84ca) (ReplayFast.packedGroup 6 0x3234672850308723bf431f8cf487b71d843fd84070cc62c245bf83c50fb63f1c72a858707b619bc28186150b2e32942f1858d0a4a3f746564b7f880e3bd2584cef51f460e345bf47fb9626311480c90290796198c1ed8c328ec3111c2038761186e1fec7858b0919ca2e042818b9f0c7f161c31f4b09880e40d23fdc4070ff6198c1e287e10f36202a3fdc663078a1f843cd8b0908821fea61bc4070ec2111c8118f0b186e303460b8ce50b0e140c31fc66f07b6185431f8d2ca047198c817843d201240e41e59022a0732c342928f18a05f3b945834761a05e1d8281ac38d16f140be817843d20630f1477e502f878a2c24815c4411df92c261c68b6a8ec31d847858ce51df91d863b08bff161210f41e58efca05330546048fa31889408e1198ed59daa1f823b0cfa309121d845835019982a140c604500f871a2e12806c6611ef5402e60f8ee51615402660a8ee51611401e7e8879ca00b028423a5003888226ac7fcce870b853f9e2208f189fcb0e3454d45978b0e06242cb857e9df3198c77c4fe181d614627ecc7c70b493f4e188830d15293f363e385aa9f930c443e14f7d9efa3e525c9cfd10ac52b365c9838f15991f1e3cc87c69f7b141c2818c6a9f7716341e886729e533ca460d4f35862218c2203c3ed080d1ef63c687bc8d770f8c79a43db8d0e1e4c0c485870fba16940f7858d03821aec1ed857e824716943c9876b02453ede275849a9f5f04ec0df4fab88723ed22c8c2050b213e8e2938489095710e4281853d09561d743b74f958a4e158a678c6650cc633c27c6c30d05853e2618886aa9eeb14946b94f73811a00ac3d04f2b927a13cc2d080dd1e5516d680a858f0b693d9e2d985f29ec71e240b74f5f811a023c1db4f5381b616821abc35506ae00d279ac3b7011e3cd27a6c3e3081d3d262848f6c9e8b19943318c369e77133c79cc10d0a3d3cae0f38f2a9e6b0f8c7e282fd076d3cc61d984c10cb52c461e28b109e5f163c2da8f689cc7141c7314f2b81d207b47e24f29871a2e1a57dcafb01dd3c9e1a783ed07693c8e1458f1b869e0fb41d94efd8cca3bf2731c5031929101e1a784069cbf397c731847d08ee35c2731ce630a9e3c1a72fceff0a9e397a789c3e1081d1de63bc87809e23014c0584e9d9eb63d8423c8da299cb0f141e58b16985f0f2c58a4b1187962c42500c2330462298a327c64f06cd101e20383b28fa7014c08580b08f430ee41da82fb0551194632b83b2893b0db43da87a10b990ab6788860f093a280415687d30ca2347c2f48b8f17170e3c5644651984613b424f842b085a19447274a01927a3c443078f81093a0ab468884ed093e10ac2168651090e3ad44fecb8b183d19461a7865a8c970d3c1dd449d93fa24f474682ad090e187424e860f1e263e0468b8ce50c9630fc61b8c2f1d3a2872325cb9f0cca280409f86510c952e7e1c68b9e99cb33d467f8ce51d3a294278cce510ff53c5e21e880b1ca339443d24f158c3a127272ec4391cb927f6746861b055a121c788860f1e2624f47c089fc9d0308cc1188a5a93fb27a475a866313fa04fc1e68e810fb61e3c2f8838d0b662eaa4f4c3c5079a0f2c4f44f138c1e1f4a788c2ad1e1f13b424e4f0d83660b7a740cc3b18563a046194f0b888210f462d4f09888235ca782c43d0a793c061e287cc9dfb149c6b94efb88821a62772c3cb1dc90d761ae8f7a8ec30f2c3b04ef9878e1f3271cc2311b1d194611987e11f821db41b386510a7d1e0e71c8c44855b0ab4307866d1df11d8633187608b2f19b42cb87829df319cc30e849b10c210ac2be8ef1875a196a777c13f0a8624ea766cecd0f49347e1a786fd07c2347c1c14eed803a410a749c3f10ce52eb63d485ca94030e3450049fd93fa0e3450c42ad9fae0ab25bec3490cbe1a0a2bcc5790cb52bee0528e928c970e3457d456f812606aa192c325082112be17e83b2880f347c6fb41a783e6069c15b8406855b15bc156893d095e3444746864b171e0e346114a118bd22a52325c4871d6a192a3afc38d16f9192e331861b090e3bb466644af8ade0ab449e8e8d095e192c500838d1439192e2438e8d127a0ab4325861b078a1d7c770838d13e91d7e3318eed149d192e50c89e914220f2c77042ad8b0e1c6430e82ac895f24f4746856f095e04fc1e684870ebe305c58b864b18891d7e09f83cd090e1d7c5c0838d15f6192e04c864a97030e345c0475f871a2eb2257c56f127a3a342438663079a1f343af8eb51dde3bc404c84af0872302477ac38d16e93bc657c838d16253bbe5bf838d18293bb62d9885c9b7f015405c476188821f343f089870ebe1e6c25782bb1b7d1c662c387608c9708cc2208719095e0d9c3ae864b0f9121ae215886a9dd7178c6454ee584663ae2770c4411c0716c43318e029db70f141e58b0a9dab1e6c6df4ed18e360d9a767c34f07c20ed275fc055016515be04887d3115a15bc337857107720d5475f861d0936009c00f832105b617a411e4ebf81ae03ac24d801f01663afa2a1c7a50f4e1c6c3b883670ca2150a766c7710a893b2e11886f090cf138424d456f8fa615ba38cc7190e361dc433586490a8515be339866f075615bc4334e8d87da19ca350c6a10a89394e2208fb48fa7394c7eb8e8d012219cc1f8861d0fa53b1e21e8c0c9d870ecc0f2818e9d7f0b7416f832b0479)) (q (ReplayFast.packedGroup 6 0x199c4a387ff112610f441f47ff8a4a212441f8843087a16bc2c9c65d0e79142e01d85490b26163c2ca88c707a2039c07280e300da01a40338027002e17a42f3862b089a17b443d8b931f6a224c2a787690a12142c3ff905711aa1ba45a8487b887a21ec2908992912701b403480671726153c7aa483581ce0394036894d1202163c4a989a71126230c46e8393128e20d42f485e712e218ac4d08966934f24044a680e701ca01b40138017071e20d42f385e912ce1f8c226862b13431174284852110f63d523b5c76b0e9d25ee3de85ca92b70dc435b493982ee405248fc8af038524461a583bf0749231607d81f520ba01ca450c13f0a8920f632b83868ceb199c1a58682824b00f433a81248a93247c4bd85490076153c4ad891100da01ac01380171342113449c47ff80da019c0358d7b01ce035401380170bd2147c3ff8f248a9300ec7f0883d00d601a448f900d11420e1c2f38347069e269c4d08911118a16bc4bd86670cba11742a48bad975a1aba806c371123f3f8441e80e701aa01b40348067004e005c2f4891f1222147c7418d5108fa113473c491f9fc220f42f480e701aa147c4888027002e113448f500b8a9e05ea804c63f04520a2c16d4fe184be01b40348067004e005c012803b134208f44bd8231118e24442268e5e9acb0bf4111889e94df178465748d1879229ba130c1d304c121661b888d08243163409047798b0a1de240dc6031035156e305855a8abf19942af4181839a06020bec2f702f9132e03088588993132c33684c8917f0db46b247cf88fa00fc039417b917e11ec7d287cf0022000c0bd4fdd810a0e4218fc32d063e03ba7d7c3030ce53e8e08b90689eeb199c1e1868689ff187427f4f739e8e19cc2078f63881a271617b89c49e8f0fac1f480ee9e8b07cc2d34f43811602442674f2b9ec606f276dd0110d1d3b5610384109d8f01f408d42c385260b0a750c08d011e0ee220fc091083d39b62928c6c9cab07b41da4e3981a6037c19d4d1b81da346a70ac2f1054d37b614983a29b17035c7f04d4f81d2423a68fc2f50675346e06d833a81f3011407c4cfb83ca3f8a20fc41f0069048626e812096a30efc8a542fb85f60aba32cc6590cae2d42678cd8b1e8611e47a34ce586a2196a66dc1350cb50d461a88353006914662728518995f0c0412c48e980c623a2626c5030b5530fe0b581bc986f19641c1474780ca1d1a097c671186d04b6096812f0cb507f610181fc986f07ac1c44bb3842601025d3c0a305b92e7e21e8e02972739f46a7847b1cf12e063c481be96a310bc1ab4b4b8b6217c25a2c5270a4a336a5a1c5270a4a309a59ec5b120192c661c68b908aab08cc2aa4b178cc22512588cb930fb525162d8823306922512587c3f1030a0ed24a8c441087a314a3d9c18907690afe7e88f9485730ae434387db1d721efc3c78631056618fa15cc2bf0f7e1e7c3d98de3057218fa35dc2e512a118560f781710b123eba2aac6631da90b2604982c8880f110421e8c5c86ab14ac1aa43db888218521aac5550ac5070e1ed8355198a101c35d835507b6101c68f8ba319fe2d1c3318ced0a4e0f2c1a481c319fa179c1c78ae095f70e4c570440787b60d5457d840717452bee1aa83db071a30ea1aac3db06aa2d2c1e5823315f6347c5d386bb19e21f243d186f11a060e3c2f38ae48d77062435d4afb87b60d5461f83db06aa101c70a4615887a31521aac3551e5618524a2c6830f3a378a49dc67313fa168230ac3db0cc616c41aa840712763b945a18af7167a2c4429387a10fc102ae05589b086ab062435d83db1622161c203866f06aa18542f4893b1c0638e475c493b97120e3460e480b88823dd23d0c3490cc21eb236ec171037d1ac63a987a4857f16c431882b5057e346c31fc5b10be50f6e31f83db1f02183c20383550d621b746a48c468dbb2e7c36e83c50f4208cc5a88b2b0fc21e6c4058b3a8f432e7c1e287e10f360e345d98b7b127610f45c846dd989a3b9458c46b1880e0f6c1aa86dd0f420f145c086b110662c92358c3c50d623bd23d0cf4518122c4c28483cb1c391b763d086dd162e0f144198b2116522bd433285b106921f843cd8945163a297429381c30bce2c9a36ec31104660f1457d85090c6a1b743554afb9dca40d23d0cb0f04660f2c7a28ee51f423b1c57d43559f0216240c487790f4219641aa829d0b720edc04884b90b1a167c1f781c10076080c07746dd8f7e191c36e4b178cca198c5a24b0f962e2c3c5854c17857a18d25cfc6650cc633ea5c0c6650cc633d2497c509125d2c3e5878b0716fe2c4a2d4c5090d1639b21aac3550b512dfe21e85271e312c263e485b11bd92bee8058c228b9b197c12285cc93fb13cc33947a18b121de47b987a107720ed401282fb07e22bea3bcc59d092215fa2aac7790aa920a6276886b093d1fee41485f08ec300cc29c43db87b618fe35d81891e550f6e31f83db080e27f23afc2330de118fe1ed84070c7e1d7c3b08c2319ca1fec5c0850308762e7c2c3866f0c2a111c8aa8d2c8ff7101c3fd47618cca1d8467287fb8fc21e6c5c0843b04762ce23b0cc17162e339421d82331f411d7e81a8c0c8c7f0f6c20386630c7e1d843af843b078a3a843f047618cc63b6c3f0879b201210ec49d8233161518fe1ed8ee51639165e1c68b7087b7111c3b083db195e) (q (ReplayFast.packedGroup 6 0x1d5436d870920fa1424202831b0632099c13682b11b5a112c6d55065839641da287c10300ca1354044850f1b62422c832904720f307340e78db3138719c46de450f80ce044483c8dbd0a1e07340e48db31b4e02347694765870236b2287d0791b7a059c6da8111050e040c0f7841900ca135404489c308ce41143b290470a1e0b8c31683430ce2103a4e1c4f5090e059c264899902220a1c2e2903d00fe2a946d5801d04c6270c6d6507982ce266408184d50b4614343b2904520f54196822832b20ca41e46de5065a0ca07348475065a116135420c904508ce1714081806501121d5435286db0e121d5c8488dab207a41f406c80d701b6101483285a11b5a1564133848b0a0e0c6a848c30520be07bc848840504da2a44338840aa123097c13f8dad117e423e3388db2a10b022423b8db502ce36c484590511b52040c26b8065039e1d54842508b85c60b941738daf1b5a087413f88c6a10b41446d485a3039e11dc6da81671b62040c83f410585ce135c032810509e613b46de8db9011205b46d481cf0b461d5483fc6db20fb10140fd507b865641e62a7907782ca369283ad0511b620414137803d00ea1a343a184f309da36f46dc832b0a9e41be0b18da4a0d705646d25065842a09dc12c504d89be41346de506381fe01d282ec2e91b65414623d904f82da34ca776c571115e0aa24f7c27b1dda01fa1f2c36907ca10241f08da913de072c47a8ff4a083405c6d34241810e09022bac05d038e073c0e681cb039236f46d98da51b4e1394034808d026216843c4857506fa3e6c8204d91849a3eb480980011b21413626d84d71b7236ec048838aa093435c6d2444b84ee43fa14ec1e908f211ec6da8dbb09ca25a42d0801b006204d422584b3053941068548034a0770f141df8bb6a07303ec0fa4aff878a0f2c1df8afea05f16242634e49a05e39242538dbaa05f12a42518db8911703fc445850e94df13c45375029842a08f2537ca6f0bc200cc23a502384d601e280dc05b028d143e251850ea033014403f50159aba190c16f4d4587923512806c875099600442324af795ee08cc5d15009826e06327fbce8115393f861e483bd14093cc66cd86ec898b007426240279ce2009c703491d8116023448e4e3d811a02442c2857f011600b400c8fef1c79214e1df83cb10a539c6045808f1ce1009e00c802b004e08f239cc3bd0e713a2e2c687f09c7b113426447fb89121fec2b04e078116023c7034e2b9fc23cc270fce3d1c3d376e6ed8e8b033a38aa476c08b0032023c015823d05b1152e2a588ec9fc30f8c19380149f97037c06e801507ed3d8e069901a9d430d3c7504f4d9ebe38ba798cf5f08ae00523ebd05712211d163eb874510dd3a46019803106b117c63da85f087630ec432d4e6f879e1a1a72fc04b02dd39562d181cf03f51eee84587ba9c5f390400a4e2d82c60e12712c20f04ca092a500ca01168e08b45704e239fee16f26e9cc63027e28a26c8c68d00e1029e05382e087530d2c14983a895f30f8c4fe8af90ce5305e1d881751e612be67b18f4c8df30c1437c442b885615cc24f49c587ce115a4d3c3e308190b0e1e082c293430f9c3f88993881e10344c5c4f3138926061388273182e170a4b8c4970f71259e0f38e5483f3168c0fc41c18cda0702461c8b304de230a4a9c7e307ce102c4a6c20909fd251e33682dc90cb3ed42928fca8767183415283b70766195c09b88650c0d24f631d867692370db4177824c922f27f4315490b89c611ca483cf470ce51a163318684920324040ce81971bbd24066e981a11d2123b64768db691f7388c0cc8e2c91db38bc0cc8e2491c708c41168af8916700f445948dd807a01ca46cc223054d23560f283af0281231e2ed8258918742bc18a48b384de01c2453c13502b122661a683a491270e042054887810e02146e8487b9b6236ac83f8dae90b300cc0188359215121260e590f11fe9210e04382e505663fb241fc21d05f2095a41cc11105e60d0a41ac62f10e22d2a417c61105b520ae180825a904f163c2d3450f89aa143a411c05d047d1ffe31782bd0b791f8e10083e508151be62d887a30f5e40242df45959cde17c22a8c05d083d152602f90c88a17023c04582d9104102f61b880bc8717044c03381ed21ed0d1e04782f901dd0cae26d841908c9039e0ec915281cb1174697403b878a3872013c32b047d005e2a4803b0b1a231c41a83470716005c44c838f0df1005e2a4803b0b1a231c41a8347071619cc072838f04be01b40348067004e005c012844d047a229c1188e5e81cb00ec2a4858f118e039c0728027002e113428585950bce17a4315887b112614243f185508b2b208c1c6882a8a17163c07380e5004e005c226850b087a21ec41f85e70bd218aa285c59500da01ac03480671726224c2a785a31e3a364476b885908123cfa1c5c907110e1494330838d071e0d2446c882f127a179c459891b122e199c1df8094868f152401d88c7106a039c072806b00d2230c1c58387068e142c48388d91166163c29283930cce242c41789470bd2179c315891b122e148432e85af11f61cf2285c38b1186152401d858d118e20d4339850b11c60e4c37cc8390bd2262c2d489808a1701ac0348387068e231c01d806d00ce142c1c989470ffe2e4c2a786f88fff10f4476450b80761524463850b104e) (ReplayFast.packedGroup 6 0x3ea43a190250e761b84388836b20ea13cc6d48dbd039e0dee20290ea86d734cc11b8db1060218ac2f682991b5e3dac33b83691b721064195848f0ab20dac6d283811b660fec17483d7062a0e5c158842886d7153c80b8dbd1b4e079c2d0433b807a176c27a84f11f160cec6da85ed08fa418c34690610e760a646d786771b72392426a841709190cee18084f10c5505460b68da90206019c0a885c5063236e419d81111b620b9c2028dc51bce1bba19dc4ed01220c0c76980ef1b7a07942a78da7010a40041c88daf05ce24f46d84151841e05b46d481cb00ce092c3778fa51bce05447fa84050a9e23d46d88dbd011a0444769416782ce0d846d9816d1b52072c19d8dad06d61bbc7d2887102a10dae08980671b8a41cc17182e71b5e139c6d88943050e0fac1b5433b84fe0bfc089816d1b52072c7b18f8700fe0e2c6da801d1b7a105412c854f0b8a0dea0b3c3611b6605b46d481cb04be098c1368f631b5a36c40b382ff022227bc03f8db5209a0da400e841504b2171419d8dbb071636f42a7837b9282054219dc51b06f6196c0b38db5082a0da417f904d022205b46d48f630396019c18c84771b72119c3a48fa502a23fd41f2854f11ea20e419d8dbd03ce13ac19043618faa36ec032816d1b52072c26b81031b2236b41b783fd1bce3bb435f90330e661b7c12681f51b5e0d8410e83d9010a1aa41748db104f6176c65743d983521b3c82b843507b13bb60b68da9039601940a88ff50a9e002447a8dbd0d5202340f382e91b6204448804de782da36a408181cb1a1e3e94370901703ea0f3471d4d9186de083c13182ef048e1bbc82f8fa5208e00247fa47d586de05b46d483fd039636446d6820f04c60bbc3ea824688b70404174836f07fa08a40e582b105b2434c145870d0e121c3c8198fa90dc2405c1ea81f506c2116a6c8c16d1b520ff41e8827f21fa102c6d8826d04523fdc16c85db1ab9336e1b78da491bb0e7c0c148c583960734452cda511270e046d948718a9e270a3f6c38102b204cc66d421184220bac13282488fd33fec03a47c3823236ec3ef80f1022234cc08a8da90f8636b404380db01b21fb46db87e904b2097412f87e505da36cc416c37b20091fb608a8da9022234cc0e5805f023236ec078847b02f6153c46e8dbd20b6093484747e98066036c23a47df89aa135c6dc86b51b6d1f0e0e582eb12411d962a7906a82c307640e78da51b52058483a8d328e8f40943748369070205446d246e98bb63daa2f2c9211b5915e62f682ae8aeb019c08880ee89f30da41c090171b4912ce1b4839707da36cc1fe83d881f703ec6de81631b52073c80980c106d2017c07884b31b660e046d6826b00f21a4c34b86e10ece13e4286c7550016091a27cc1cf01e2036c06b80d51a1e0b9c8498dbb0b461f7c0fd84010f8512ce0e78fa9018205541b4805f01e2035c1fe84b30aea1d546d882ef023236b46dd83dd0b4636e40fd84270dbe13e487a44b3810a03140008da707aa23141efc397053b06540c640fb8a1a058c6d480c100be03c423c847b08ba36d46dd81191b620a7413984051b7203ec2598db30816145c2ba882d0bca0f7a286cdbd0182017c078850d08f636ec23481191b5215e46d881cf1b720224689857505ce1d946d945798a1a11e423d8db51b7612cc2b9c6390a2d143606081631b52073c07880db01ae03543a3850d1b7604648498db11b5a10144498c028a1b168c63744f984be09c46d5805d205100de037811502de030408c8dbb01e2036c21391591b6e433423d874d0d2e01e446e807304be09ac6d58037205236b2213c1191b7604546d480f101b6035c6da89990f9e11f434686970e761d9c438850d0ab2168c2d08dbc853b07bc03780f101b6035c6d8811b053a36dc485846d0062109c0ac87ed01420dfc1738dac853b07bc037811b09ea36c4202805f011203c468784db083205fc6da85730d1a1a4c3a1873b0dc211ac23385751b6603ec3c48da7053a07246de81fb03ea163c0cd84f9091515d60e682e90ea915ce6d8827303de01bc08d80f113a222cc01b80051b5615d44528dad042a09e411e43dd870236cc180837f018205540ab806906d2024427680ef01e2058c6d485731b5e087430183dd1052227c2ef85788ae70ff40e6808705da1aa443f8731032a421c1ea8da7072e06321eec301043a180c33b88291dda227a126c08705da411a060c1651a66030406784d306d20f746dd84d709aa36dc6dc91590d6a36d42e285e10f9e36b4346826b202609321eec1651a66030406784d302ae01a40508db72122137c26d8dbd1b720f7404885a11b5a15cc1bf83010cb603bc43085ff0bbe145448b40a186d24564485846d1b6a1714050803f06fe36b41358de687bb03340678369212236cc0b18da907fa0f74397905b20be1fa207dc3811b5a055c034816302ca19c46d48d331b7a03ec26f84dd20f503ee6de81cf04d603ec273909306d236443748db8a1270b9c1758db121d236ba6c8c089039e03ec0318d1320da1a347f987e88dd3139c1818369012203bc08c8db105ce36442e286390cee18ac6d785ed0fe21ba2848c4df138541ee6db90779f3236e240cc2471ff601e2287d0a91031112e03588b300e236ac01b8215007e00d48548db48633019426a80890206143c23b8db500a2059c6d8908b20ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb41fb83530ce2116c3108dbd026a11c46d2900b1b6d03166d684ed1b7213c46db841909e636f401184fd1b760bac6d782e71b620bbc6d980cf0196032406282e3023a00bc31182a9055e0b2c1cb83af1b56369c107855d10de1b1c366867d0e6a00f42cc8d330b460f5227ec0e309ce424a22dc6010cb510ae17b84ff01de0d0c214c4f30fe110966d480f11b62072c1b4830101c609cc202903f0e6612cc2128ff51f4a1a4c4598dab0bb634a2212c1cb023a000c47a829d0d350bb61768dae86c3075c03083e506c2105c346905b0e8640947fa801114de36dc26b87c5049a17146ae8dae882f0f943e78db5215201cc23d8db707231774238436183ae001c001803d1fea36ac36086430e9a17143e285e11b6d09ee03183e504d60db4839905f049a07340eb824ba0de36a20fdcdaf1b661a34809826b1a4907b627880e305ee15d400c87d083d30bdc834404181c617140208dad05e609f4279881c808307a469985c509ae0f9403280e309e60bdc31586710bda36cc0f590e501de36bc04682130082369a0f5c2ef00d236940eb892083d3038c0b682871b523d8c18c8db909d6077617b8574838f071c31d8db0838f17140e381dd04da36aa0eed03d01b234a41338dac838f422c316816d1b5241942e284d707ca01940e38dab207a03640b28d29080a36946d6831b06e21c34384905f0a19071e84583050c5a05b46d483191b72135c1f2806500ce08a40ee81c71b5e036427586370c0610ac11182e105510776275809109ae0f9403280e301de3b4c17e8db31b5e0ffc42141c7810e0acc7f5415d8bb21cb20a8c5dd1b59038e0e380e31b5a09ec6dd83e502ba0d84699816d1b5205446de81eb03da079c6d28db31b4e23d41778377010a40b427e81dc82a309ec6dd83611a6605b46d485a309b20f940718dad00c6071c0a88da503d2078c6d98da705de021435486e103f5054613d8dbb09b20d8469981511b6e03ac12581e51b66105c212424b81c636b41b08d3307220b9c6d88f8f1b56083c6d381511b6e03ac1b8915f04c61afc7f9824b082f171423943919b4e021447a827b1b7613641f280e31b5a071c1b8902c86c3057413d8dbb02a236dc075847d07b1057613d8dbb02ba13546dc8151072107761fe884882bb09ec6dd83e506c207746d4815d1a66105c6d981e91b4a07b46de85a303ca23d46d380e31b5a0dc48af88490d7e10147f98db11f1e36ac10782630495105e13d8dbb07ca0d840ae8d33082e07746d480e31b5a018c0e382ef0d521b842128da503d636f42d181fb87fa07ea212c0e31b5a09ec6dd83e5082e071c17781511b6e0ddc7d6825f1379105e0a88db701d602246dc842508d9057613d8dbb07ca038c6d68417010a00040048da703c607946d28db31bc2057220bc1dd1b5209ec6dd83e502a236dc0718dad01d617647c58db5082e0bbc17582e71b6636bc6d881ed127a36f43e78e490b46144220bc27b1b760f941b080e31b5a071c87141dd84f636ec1f280e31b5a071c0b681dd03be34cc6d28e611b650f9607f810307c90f560b68da886c317140a88db701d611ca009c26b002505460a88da503b707a40bdc1eb0ce5054613d8dbb09ae038c6d681c703b636a408181510a9e36f40f681e71b66369c47a82ef06ee105a0a8c27b1b76076c6d4810309ae0d846d981e51b4e3f740718dad05ce36c41b08db304f636ec0ed8da909ae040c0bd8d3301c636b47c78dab04c60dc40a8436184f636ec0ed8da909ae040c0bd8d3301ae40f41b08daa83b709ec6dd84d701c636b40b681db03c2077c6998da71b7a36cc07f854f0fb10e467cc8db684f703ac06b8806820318f428f40e381c6116c81281011b6209ec6998391107210a46d98dbd0d261b841ea8da907fa0cec6dd863d086b03ac06b851e87ab077466d83d4820310d407ec10101fa0f968278da88723116c81283e5038e07a40f286771b4a23d46db814f0722217a21ac435080a0fec6d481df1b6510d6374870d20b610d2374c3e501c61edc3748db704f236ac2ee8f6b1b5e0b9485f46e988b6409407187b70cee36cc174831504f20f946d582b30dd236ba33bc1c703d207940f68da511ea24b46de445b8d1a10d62148d3304fe038a214c0e304fa09e46d88dab01fa22ca1f2c0e304f2038c6d583e508690f560ee81db07a90f961f28d33007a0da43db81c701fa01c43468fa9204a10a41dd8db2885307a40f283d5a08236921ddc0fd07f60ba446183d505620acc1dd43e581c609541b4816d04f609dc0ab8da91b5636941f286bf202e369c0f289b71b660d846db43e59b6236ac1b487b70e661c441fa8db308b606446e583bb9b5e0e5c214420188e636da071c6771282035c00e807f01c60f946d240e3928236a40ef8db303b6369c3db80eb01d2038c06e8d0f043e08746d783bb073e07f410089d515060f2473a49bd81d6035c4de807e8f6f27bc2ed825f01ae03a43db49ef81d234cc2ed8d2906d5250607488c6907307ac0f08da50fab0f946d4467781d2055c2ed825a8a371a348128172886b09f46d84417810a40b220ac2cb067d0f960f78149829205ba1ecd1591b690e462ed803308e221c46db438b83d205621b5c2711b550cee07f8e54846f097c27a827f04fa09e42ed8d331b6208dc6d5803d067636dc23d84d720c61a34349869520c2) (ReplayFast.packedGroup 6 0x38c17b8277030615d44908d328307018c6d281d1010a04c46db8061017e134c27684f309ce1ab46dc8dbd1b761d3420c854f06ae119203bc0631b4a0a7c6d683711b6201dc14f8dad026236dc0318da5004600a407181831b660a5c26984d7209a03bc2348d330f9636a214bcdb1030636cc07e80631b4a074404281311b6e02fc08e887120b1060e03b80fd053e36b414b81311b6e018c6d280230052038c26984d701de36ec08984691a6623cc6d4407781fa0a7c6d680631b4a07440988db7017e047401880ed06060bf46d98daf06ee0e7c03b82970306136c2ac8db90c4a127a176d0cd1b71054e0988db700c6369408e80230052038c07883e501de36ec27284e11b7a054c6dc429f805e176c14f80fd1b620bcc19b429f810a018c6d281d1017e01842ed829f0d523e9408e802f060209741b48ff4853f04c46db80631b4a008c014802f01c6134c26f84d71b7a36ec1808fa321f209740778113084a34ca14bc0631b4a02140e88151823a02fc8164131852e05440318da506e204c214bc03108ea04c41b480631b4a00bc076825d03d30dc46d64131826213bc6de80631b4a134c0ec84e31b760f9408e80bf09d236e4044902c826300c423640cf823207a203ac075000a091a062c06319b501de3658733213e1b1c82f821306ee0a5c123830b210d018e0188155076a01dc17b8db1060236b413383031b660bf46d78d2500ee0c046d680630262369c1818db305fa36bc1cf821305ee36c407e80c501da021405f811d00621bac82f904b2022411c14f818309b617b40674155826a04cc71340cf8ab2127c6dc40c580ee03640988da7004600a40ea81d31b7a3b4c6d94077818a04d4099803100ee11bc6db407780ee36bc09981351c4e00c4017845b01a101de0188131026604d406280290046038c07780cf1b5a389c17680f100ee36cc0318da7010a02fc08e865b0ce236f40ea86a90d5a407c3c5875b02aa36e4171c5ff091905560ea8d0f08321574437848f07360e842f790bb0b35031603b8db3019e36b403181311b4e021405f811d0052343c06d84d304ee03146d784f11b6e1b0c27984ed1b7636f46dc81d506ae10643549047203e4114437815506560e6c1d085c70b9242e2130c26b1a65059e2788db6818b04c46d380c503aa13cc6de40c589a6033c6d680630262369c04280bf0d521ab480f875b018905563e281651a650316269811d005e13c427984ed1b6e36f46dc855d10de10640624077819e36b403181311b4e021409980bf023a00bc1e881d304ee0b8c80f807709a613c427984ed0d5a36dc6de8db90eb615744378419073e059c2474077826a04cc71380290046038c07782e3203e09dc0988da703a60f440678dad026a04cc08e8031005e0bb424d80771b72113c0aa8f971b5e156446e4077806209dc0988da7010a02fc0e980cf1b5a018c09981350052008c07180ef05da41b484f82e30e62407c1e8811d005e0f540aa8daf04260e7c03b8261052e196c0c183cf06f20dd42d6855e87ab018c2f6865b0c020f5224dc2770262369c0678dad006204cc09a80290046038c07782ed05c6407c1e8811d005e36f424d8db910de0e7c6d7845b02a9126e6d3844f091b127c24d85850af9113e03185ed0c060f565d98dae85db0bb46de84df076b11c46db42ed88e236dc26b8dbb05da136c6dc42ed876a145430b8fb685c709dc0988da703a6033c6d68063010a04d409980bf0d520b8c26b84d51b6e36e42ea86b485c700c409981350262369c0e98085017e033c6d6806304ee1aa4014802301c6134c07782ed1b7a1c3c37783d1005e36ec23490f9022636a46d88d3307fe09a418d862d05c636dc26d8db9076a17144678daf0c0605521dac62b06a717fc32d42ed89be36dc171c5d508e109de011802901c603c41f280ef09ce36ea0b3c5ed1b5e05561da82ae819f055409a8133005e0326154825c818b123c1cb8578817f0b8c064802f018a113c064862106a60da41768db7019217b406280cf017e0b8c018801b005e096412f827d1b620b941748daf1b66180430183810cb636e46d281390832369c1ea8d3304ee36ac27c86b90eae059c226848d133236ea1eac6b7007a0e466948daa866f09f412c42ed818a00c41c840c9818a0b8c08e802f0192139c27884f309da36ec6db8dbd1b720cdc12e836906ae0bb46d2854f01ce3e9c19542ed805e0314171833704ba04c409a83811b663594176435788f6421469943378c4e032606282e3004600a401780e301de03241578daf05ca36c42ed862b066e0962064c02905c6008c07180ef018a00c400d802f06ae0324154825d0c56096419b83ed20ba36c2154c5df0cb5032601880290046006c1ab8397018a0b8c08e802f026a14dc09c8da5093e369c6dc80c90b8a17846db83b50e8a270a064c25d07da227c32540c5817e0b8c08e80310036008c014802f01c636b417782e705d636cc6d88daf018a15d469980c9072e0d5c1d78da707aa0aa46cf83211b5619c43158dbd1c4e14dc24f8db921663b6c43743d59b5a0bbc6d989c31b5a0bac6d786031b7217b41778db301920ebc6d38397019e0474018855d10de1b343ad848f083234c46db40c99b5a0b9c6d880e300520b8c06285751a660bbc6d9802310f236a407784fd1b760bac6d780cf017e00c401782af1f72)) (q (ReplayFast.packedGroup 6 0x36f4346869320261b8445f833b029e36ca080c66d001a34cc0e382831b5600f412f81731b5a343c08080ed09a604746dd83e50c760d0415882df051613c46db85c90b8e11ec0209063032236f4276868d1b721d0c39d808908320cac09285470a9e0d6c35786530f5e049c0f4c63f0aba123a080c63b020236ec336800d1a66071c1418dab007a097c0b98dad0b8a038c0f48db700da3e2c8728db505be11f41a0906305ea07ea0f4c1011b7619b40068d33038e0a0c6d5803d04be1714071847b0082418c6de817d0d1a0b7c3a190e5127a01a46dc8da50a9e0caa0eec63b05ee0d0a0e3c63b0b8a17aa0c8c265041e00f483182350dce1a520c1c06d01de00b423a41738b8a038c13e82f3103a03846f8806b08550576712803d0fd1053e2048da8820b1fb46d9406185660c5a008c191031900360b68da902ca369403081cb023a36ec1f2800d04be0a1c13f82851b6236b46d5908b080a0dc46e286ef20be3fcc7d286e10e1a3fd40ee831b00121404836400d823a36ec1f2816d1b5205946d281cb00c204146d8908b001a36dc2ec86b502ba36e46de8d130b4641fa006c11d1b7605b46d483191b7213b40b28da501c600342a78dbd002202140c18da6802304146d8908b02ca3694030816d1b52072c08e8dbb07ca135c8239033001a153c6de83191b7213b407185a10aee19c447a81731b6500360b68da902ca369408e8dbb07ca04146d8908b09ae072c265800d201a2584395847700220da46da846b2032171406c825b03d100360828db1211605946d2811d1b76135c0b68da903960f9426583191b7213b40438009001a36bc0a7846b05fa180c81985c50c561b7c0e3837b1b7904167b1811d1b7605b46d480e303da04146db83191b71083608e8dba83bb03f483e410589da077203ac18d1b4d01966db8dad00ca04146d5406585ce01941f284d301b6001c07184ed09e636e46de808908320d5c106906d0eaa411c7f9868d208a11943b2836900ea40f4699420d839e0764125410585ce0c142768db909e636f41ab808907ca134c0828d33007a41d42a481cf1b51058618284ed1b7213cc6de835708320224106806507ca134c00380e31a1e090c10a821d1b5636bc17282b302c241b482386bb213e411414c846508ce17bc3b2854d0a8e153c14d8da5073a224a03bc4f104ee038c03b4191872e0642128cdb1011e09441298255080a09cc07e82971b660ba414f82a70562230c1c8429f86d203f40038397069e0644397905b08950a5e0f7806f1cb509de13b827d1be109de3218dab007a04546d481191b76017c07888c504e201c413e905b1aba1f7c6d7824d0f8622920e8c26901fa43d20dacda503ae41220c5cdaf1a1a369a0a9c3010bb620720a8c11701cd047605f8db10c72139c27a80e701a6035406c8469022636a4699811d1b5a05446d7815320f20b9c139840501fa343c0c58db5007e274434d86950e220c6c1e68e1c83170b9c07e8369043636ac10b827300be1014003805d083e00d46dc841d011236dc26d8fed20da0ac439984b3054d054e6d88da91a6636b40988da5000e038c0ac4151817e36c427a80e708d236a40898d3309ce18e408e8dad0262369400380e31e8202fc6d882e704e6101407e84f51a1e41cc3f3905f0e1a0c5415a8e1c82630dc43e5411d9b6209cc6d4840501b203f42ed8d290c5636ac2f688b310f61a347b58fa906d2231421283bb1149039e31c80c589ce147a05fc4e70232201a03bc27d1039018e17988c68047001c0158019005a02446dc84db1b6e17644414007806204c46db80771b4e04dc09c800709a6137c26d8dbd1b7215dc1a9849e800f03146de800701fa039c17b8db0800f018c6d280c51b7a07440318da5000e36b41b880631b4a02fc08e8023031640b2011c023010e0bf46d7402380c605446d240078602001c69980771b4e04e4018801b004600a4017827f04ae09642eb8ce4800f04c46db80631b4a054c0628dbd01ce02fc08e802f036a001c0e8c1d7211d06d60628dbd00ee369c07180891b7213ac0c1c5770b41001e030902d0d5a1a9c1b4874d000e09742e287c482a703146de80e700ee369c0988db700c6369403080bf023a00c40118029005e038c6dd81b509ca36a407781cb022634cc2d085590aee36e404484190d4a1a9c3ab803f007a122c6da8dab09423d2a073c0230052038c07883e501de13946dd40c580ee369c06280e706d200bc0c18dad05fe097409c81370551039e0c18dad018a0bfc0318da503b204c46db854f00ee369c09c8137017e04740739059010e02246d78db9075e26fc302865a81cf00bc07e815303a236c2062c1831b5a00bc6d980c501ce03f46d882f302a607462e2833681cf36cc0988db7023a018c6d280c501ce1b043a69033030636b40ec854f00ee369c09b8061017e00bc82c824d001a36bc23582f90b8a0e1412e4183830636c40318da503b204c46db854f017e047417b827710ea062e03b8da7006200bc04380891b5e062c6dc418380c636940ec81311b6e153c05f811d01fa060c699816d1b5221d40178087011236bc6dc81d10c0627320e8c0771b4e04c46db80631b4a04741cb83af1b660ddc07391250321060e07e8182831713b430182af0316127a0c1c0631b4a02fc0ec892080ef01dc14f8dad00c636940e880bf0052) (ReplayFast.packedGroup 6 0xda401b867f1b6100de00980f1001a34cc02f800b1b4a075c823903306d2001c071811504ee36a412a901706c2369c1a7829d10fd003e01b8755208e40b4346905f0006003c3e78073049e36d423d85c51f1636da01bc013023236ec0058da501e200346998087001236bc7fa88771f4a36d434987ce804b002c1218388804709e412b400b802603c406c80d501a60034699800701c6056406080231b6e00946d8800b1b5a0e041bf8db305d20fec139844b0d1a1a547d48711062a00dc6d582150a1e36d40bf85c51a5100de15883fb05d20da400980d9056636bc10e82a7072e0f5a005c0251b62008c6db800701c605640608369002603c40068d3300be090c13482e7023a36ec08d847b040601e40e8868d202603ec123800b0ce2411c6d98df703a601d2012c0231b6e001c0718159002603c40068d33023236ec23d80251b660e046d6826b00f21a3433880fa804b004c0118db7000e038c0ac80c106d203c40068d33004a36b4177821b1b5600dc2e2863b050617aa01bc01301e2003469982ef043636ac08a8da9039a017c0bf8db510ee053c6d7402580260034699800701c6056402f82770b8a00dc1ee8db88047001c07181590182004c06d800d1a66058c8ac80230236109c83b4023800e038c0ac801301e2036c06a800d1a6604640508db11f0a242c84982e90b6e04146d64013808236dc27880411b6e003469980251b5a008c0098da503ae36cc071806d128636bc032868d202602f2009c0411b6e01b400980251b5a00346998269000e038c0ac836900ca1a3480990731b5e023c2e94065823a36ec0208db7001a34cc00980251b5a09a403083d88047008c6d7808f008236dc03680e30ba601040b34023823a36ec01180411b6e004c0128dad05ce0034699826901fa017c0438241208e171482d8061211236d2030c03f08fa418a011c0651b7a004c0128dad05ce03f40068d3304d201840da8db3008236dc03680231da5019600980251b5a0b9c07e800d1a6609a403081b51b6601046db806d01c6136426e8dbb1b720c0c81b4061800e038c0608158808308342298013004a36b4173800d1a6609a407e80e300ca11ec26b80411b5e023c17e80ef00d2369403587eb00c101ae0eb80771b6501060128dad001a34cc009826908a601940208db3060601ac03b8da507a602346d381d5138501de0ec89c280d700946d6808709ae0034699847b00260b9c13480fd00c3017c7f44041804a36b4109800d1a6611ec00980251b5a0b9c13480fd103200941b68dac804b0c0410685db004a36dc00980e3008209640b0881c808300946db80131a5236ac0068d3304de00f409286950e2203f411b862d00c236bc0208f6a80c30b94030404180d6004c182800d1a66038c1a3825120ea36a2012c5dd01c607b2009c00d1a6636c400980251b5a0bcc2ee8076804b0034699826b1b62004c03680e302a600946dc80911e3d00960128dab024e36bc6d8804102a6040408e8dbb002601b40068d3301c6135413d8db305ea03bc2ec884482a736c42788012824f040408e8dbb1b62004c036800d1a66038c872812710ee13a43168db51b7200fc23e888a804b04746dd8db1002601b4020800d1a66038c0124101823a36ec6d8801300da01040068d3301c60a0c13e8dab1b5a0096012868d202608446d784f121c900960068d3307ca42ca009c11d020236dc02080e31b76004c6dc80251b5e023c86e8dad001a34cc866874d0d2e11ec1f29022804b004c6dc8db71b76040407180251b5a09f40a940258082003469990cd0e963fcc13588ce802736dc6dd84d7001a34cc23d83e502020104071809121ba36b431d802502ba004c6d7415d8082003469980e305e243941a0834300d20b2c12f8da51b560dc40ae40258202038c04890dd1b5a36dc1f28041001a34cc17b80ef004a060c6d78603055e0f8c0f58db28307135c0068d3308f60f94009c2eb0025053e126905f10d1049e1788414820336dc0208101029e0774020800d1a660fe40c18dad037236a408e8dbb09e606446de81270e9106e60068d33081236cc135891b0de61d340c8c00d1a66047427682ed1b75060e0c1866d008204042ed90148307010408084d301da0034699833f0c5a19046dd83e508f6060c11c8dab007a06e4092868d0d2e1d0c3b390cd0a2636e42758dbd0b46153c1254183801a060c6994173801a09820a7c0411b6e04040068d33029e05cc0c1c271047236aa0b9c00d1a6619bc169836a829f01046db8101001a34cc08e8dbb204e13b46dc90cd0e9a1a5c092803d1e7a36aa093c6e10675040612f828304fa36ac0808dac824b11ec8314101801a34cc01e800701c604742798dbb1b7a0f940dc847b0eca0da40ae4041801a34cc00380e31a1e05cc6d681c704be0a0c6d5803d0202060c6db85c90b8e053c08e863b02fa36ec15883e508f6135c020819120c636f4346874320261cec1ad81fb09da36e40448419065604942a3854f0eca1abc32983690f5e049c83981e883f70bdc2e283990c55060e2e28183121636ea0c1c4f1001a34cc0e382831b5600f40b98dad04be17140718f8b1b6a11f4831868d202622fc6d982f5030504060e385c501c60404191814f1b6e07b62788182829f05cc6d681c7023a36ec19a83f9001a34cc1418dab007a097c23d804120c6))) (q (q (ReplayFast.packedGroup 6 0x16bc3b787a30ea21ea42e0848104ca173a15aca17142a284c507845d0a120944159c43d14310aa65098a0f1c322852153c60d0c223c6c1f682a1122d0a7e276800a853b303c51881f319110a6615290bc852f023c2fa428598b2327c21e8cac84f710342088209000909de2d782310b8109be0a181bc84d3262c3394193832606f2130c1bd038a161c67d41939136064a12ac1190a3d094e29888d084a33ed43b5847e80f301e43c885a4849f16bc3e0424d80fa0a22125c52b0b1e2422124c38f16b5091e21e873c848738d471b42418e461db471b42379f2a39347a242358126133a112c5091a89087e018801f028d08760bb85270437213c44c421593e204fc5aa42139f66406a079c0f31c6108468048fc30319083e5f3813f1419083671a8366840305c433d41fb877e0f3450641ed82660e2a0f5c3bf0d0d07a6358847e83173d7c7e2411d879a0472035c0e30315019e033806a83c70cbc41741dd8106221a0c9c1e30325069e1e781a683af198c15c41d3879a3bba0e8c3cd095907362cf8e92838f08e411e8217128d016602c823e819b033417041b98b4a158427a8487205d06d61848630834b1ac47b241a38b5e394c7438dce8323161c48f418b9f06070a0c1c66108ba16bc12285ce83030ccc76a417f8c76254a0b9c1251f69046e051811a82cf12e47db4161824a38620aec1771621054e2938e370ac604ec36e414f8c6610420a4c34d0e41049e1e487e0824b3a1c2de411d827e069208ac5bf0e2e0d2c1df8366821b0a2417f825c820b21f435e882682031e143bf87cd0f26068c2d340fd932619ca07dc6670e723eec7ed40e38c163e0206ac2330f3e1c4c32785be819b08e411e86112131032e2038c6b08763282060c1cb0d3502f62d7865d0ca502862c78fde813f176c41540798cba3f1c3c6822480ef36542528d9280e70a4473d404580e601d455d40438072010c0228d6e80eb154c0398439155d01ce6c7855280db015c04f406b821e1a42034c6f50ce5019606980dd0415018e1498f6680c317cc70283a280bf3b7c75e81991c1d010602980b2806f183415282de804b141c31740238c260b82009c45d0ba100461a583cd04660ea41498461033a0d9a007c327082100365c0816e8017183415286068013125c25f4007821a02c2002c3031391000e25a86a3003e219a000c00b1b4a00340a480010026003469981151b620b9c6d6800504de000c6d540058002004c08a8db105d236cc1728daf05ce36b4065800b1b4a00146db80070d1a21c43a34007802611a40068d33022a36c40028db708f603c403c400580020ba46d982e51b5e0b9c6d6801301b617844168f708003002c6d2801301e200346998001019a001c0028468800f002c6d2800d0fa900162f280051b6e13646de85e10e5900160058da50026003426b84690fa9000e10a825f001a34cc13980631b6100060068d33000236b4001825f04e609c46d88dab042a018a001c037001200046d680050016369400980f1001a34cc02f9021000600f48168dab06d2008a002c00701c6021c04480851b5e36e46d3821d075e1bfc4df8fe30c1a15c4337400182e600240058da5002603c40068d3300be343c0078db100220fe4000868d0d261a5402086e10e2236a418a81cb20721d541e780851c7500060b9801301e200346998071004a00040024041a02640940058da5002600346998007040e02f48af818a802305cc004800b1b4a004403b8004806f002c6d281d91b7a19c400440258026002c6d281cb1b5211a40ec8dbd01e2003469987cf00f236d482885291b6d00160078db102e6002c6d2801301e2036c0068d3300be1d54823902111d21a3482f800500f2092422e85c5040100460058da5002603c40068d33010e02140618daf1b4e25247ff400f8016369400980f1001a34cc08a8da903962482004c00b1b4a004c07880db001a34cc02f8db303ae00946d881191b7600246d683770436003c6d54009801636940068d33002600946d881151b5200446d980f104ea36ac01e80370fca01c4004851a806f003469982751b5600f4009800b1b4a04646dd81d701e2017c12f9043107e087c6d7824d20b6105a012c011001a34cc012826f04d201046d582151b59009600980f1001a34cc0058da51b66075c01287f31b590096008800d1a66009401e8dab0047085400980d9004500960058da51b66075c0068d3300be004c0789021002236cc0058da5010e00040048daf004a36ac10b80410a3600da020c01301b20034699825f04d2095c6d64037802603c400680711a6500966d9800d1a6600240058da503ae004c078836f00c100466d980251b5a00dc0088db5000e021c6d7821d011236e400980d50aa236ac0048369001636940eb80f1001a34cc0208db100c33fd47fe88b28083002c009800d022a05ba008c037001200041b4800b1b4a075c00980f1001a34cc0088db1023236ec23e8d5300e5004601b80851b4e00241b4800b1b4a075c009800d1a66001c071804108d236a41ff8ff521061afc0ca8733002101061b4800b1b4a15040068d330d1a09cc030403786d2002c6d281d7002603c40068d3300be1d5482386db206600dc0058da503ae004c078800d1a66017c00380e31b7611a408c8da91b62405c1ff81811b4e0f7c81c4037801636940eb800d1a66) (ReplayFast.packedGroup 6 0xf3a082c3bb1f06041429383d902ee149c06a87db02ba415c2c6867307a224421eccf83077603545078393069627642f38a2d012a197451241059812366c5158c8318e207cc08243d5992a188464943cf9f7622621ddc3bd073e0f0c7c18a0e84df03545e58bc7176a149c13787c90f460e4c54283cf027e28147c18b010bce08cc1dd43cf81aa35f2137cfe1078e09ba0a4c14914450eee3788bcc87471a2437c86308633188460542a9802e0c641e786170552316c62988fd1782313c62b83d90a4e0f5420a85b10cbe0f92154c319079e185c1548c611786319463485b107461fc42c687fb0c8a0eea1d1cb6d07be122406a841908390aa600b8319079e185c15483a3084a243c4d083a3084a31fc2d885e9155611045b885e318fa26143ce878d0b99109622085e9076a2acc2128b7907ce271c801822f1651109629380d50752178c64842a998f62f2c6468527091210942c682a91dd5109606a861b0fe2322c5ba84198b6610621e7c319079e2ffc2f4841f87262a921eac61b18b10f3e18c83cf18c2319430b8c6917860f54600441d8c36319a20cc34d0cbe1eb42f843cf8632106430b83a3083a110463f83cf1809107622080d50a4e0ed460683bd1ae50e8e1d18bc68833186c5e58c0918f6322c30b8c8d0b6612241de80d510b9105e1e08dec882b23f41a683d716d50f9606a87ad0d061ed43ce863f1bc60a2c149822903c62c6a1ddcc690b6212245a587b507760f7e2958c5e877703541f287fa875316bc1a683a887470ed45e7431986320eec6298bc118b6313c62b83df0746179c552840784623ae21fdc13b1af90f7e1dd83bf17810f7600b80fd07d63dcc18f8ed487770c641dd83dd07be31844a88c7f077e380a1f2c7ad0b1a0d343f88b6c87bf0f741ef83b50b62122463585951f7a318a1efc3dd06320eec6348f0b0a4e0efc06a8d7287bb0c646468c7b0912323c64185071e5e31c21ddcbcf17960eec5e143d993422daa1ebc01713410f5624483bd1d690f3e1de8e0287772f1c1dac489088211421d1c52707450bbe17783a48737188c1cd43b3805e1d8218cc62106322f046278c530a4e0efc1d1cc5718b216bc06a834b1ef619746284319863231ac5e183bf01aa1f2434483a1804a318a18cc3a308820c6463e89850f4a1dc47da8c6c86330e8c815831907460e842f5866d1d3e0c9c20890030452162c20d8e988753197c71143a397960efc64780d506ff1f24344802519050c66310839906322f0458d8c5907820e8c62b43198c420e6406a837f0c420c641d08bc3163a0f0463383a381aa0dea1d0c44101aa26ac3b7876d0f4626145e68b2707821f821cfc3c1077a2c1a18ccbcb164a323c1e080d50f9a1e64638831919050e6e00b8f7305f217aa1cbc0d51f910e461de8e7286ff2f1c63d8c6118fa2c844a883c11ce50dee3e487a30ebd0bb615286510015068e17b810b0681002630c89710caa002206ac2ed0cc60dec1bf80d5181a31a41c881a30ce616346438191072e28ba1c8c0d50cc63234634837b181a0bb40d186730b1a321c1cb8a2f00d6316c22385171e16398c69641898b0a3e4a06ac617073e16341bd82ed0cd206240d183b301aa30045118c6518c62c741cd8f4481ab068c310839f05da06241d9858d06f603546078c89072e28c206ac58d06f6192433480d507222c1c6048c0b141e08cc09f86f11d0e14fa1c8c669072e28ac1c889ea81ab301c6418dd3164603543df8f34872f192409f839683130dfc1768587031219bc0d185fb076d00262c28497001223542bf439f834619ca1cec7b9115a17f438c41a385da0fb433181a3206a185c0d182ed07da0dfc1c6837516f62dac1ce860d16ea2bd479a8b6d1df61efa1cec8ad13e62dcc283802503e63f320d1c37b06fe198c60686211816300c6048c0103460dd45ff439b8f2608cc6b343978a7e3e747a2437f8cca0dec60282ed06fe0fb42cb437f8ce619943318c7f0c2e32043128c7906f63014176893b01ae07840f38397054a0dfc5908341161e0c4468e81f3144d0e5e33282ed0c96165a1c8cf35070308cc6b387be86ff1994176834f0b2d0c0e00b830286f7005c18182ed8cce2f243338663179e185c3338663179e19945e383750cce0bb45e1437987ce36221bbc5ab0f8e3db2176c66717962f041768517088e110469643758b0a1c0a137cf831601061e0c3826e86db005c38c85b905460a421b5c6651efd04f6222813d0dd90d862f3804480ef01dc69e435788f23c821a9c5b31c410d1e01e80c0866f0f0c0ae433588f23b72195c43d02c316bc0b0431b8cc216bc4da43198b1e382218bc87d02ee1f5c367431584ce35b2184c79d0f4e415c383871b00210c0e1f18f5f15f10bf60bb85b485f30ccc104841085e70f041e189ea85e3181c17e88d885df0f4407e42ed85da2f042838bd085db140c2848bd885d735746fb42e5879a0b920d0c617038506760d08e1e83330bac0ce81991c650bae00081971bc906866ed81a1032e3732174c3bf16050b96450813f04190ae67068f5d094e3d5215ac0830112375a159c52b18350a4629b8535006901ce14880731b8e12a474242a98b661fea05ec65d046202f43648ed084cb28545098525141e099450d82b31432188478c8a1c84cb28545098a0f0cba117415a8a1f0bd2275c50c82a9087a)) (q (ReplayFast.packedGroup 6 0xeec05e80d5027a30243e487a303120c6209ec02502ba0eec06a8fc9017a00940ae83bb008e053c122819701aa27ac0f980fb062629742f38b27072210dc221813d163d091606a8fc91645065e6418a2b164a07cc18880fa829f00940c480bc808f00940ae83bb1f0610640128f8302ba0eec05e80d5029e011c3e487a30631011e0ae80250776011c7c18397163d011e0ae802507763e0c05e814f0a4a03546be8d73008e10dc09ec43101aa1f343b887db0f1e1a1c3df84a10ab238747e484f510b6215c2908b29161220d414a87590e8204f433e414f9f060eec06a8c0919062c941888f890cd61f3427a87070ee231c47c18b251f6a1bb407d8431027607bc29089b1191a024c14982c4822b08cc08a4025804a31ac6318c4f1f7a09140ae4025804a057405e80d504de16342ce814f0516314462a84150a4a0aa451083c31fb61f6c6be81ef032e415c83883a48553005c47e80d50b0e08141ee8f7308222c6c08583c107f60712145c441057a3bec3c984410b1a054c1458c6f0ede14943d18fe7130a0bba0a7cc8f18ae320c28385a50f261e5c7ba8689145608140a7426f84de00943f8815d01aa0aa462e8c51082a2dac2928661066e28841e18f7b012a16c462c862118b50cde1028411060a18c43448df885530aa463b815318dd0aa622085251ca63f9c3b787a3055226140a982ef990a1884643426f82ba323c62b8c830a0e0914647402582ba0354137802518d6317460783bd057f1f843b68e5318ed0af663b85251ca61dbc3d182a99fce26141ea428b9ca63824637402584de057405e80d505161a1c3df80250742313a14dc3db1c06321a012c0bd02ba09bc06a828b0d0e1efc14d8bff004a301a14dc0bd02ba09bc145829b18a203543f0879b088235cc3268dce853703543f0876d1f6a394c29286870f7e18c4189836112623162145c3bd073e0f0c6008bff180e283c22085870cde183460685b10b7a0af4012426f82ba302406a8c57077a0dfc647424581aa09061df8e1c846f0efc0ae421d8d12053a0cfc7dd080a1aaa0aec0bd02ba03dc0ae85e9150a2f0c5e58bc1046211042e187a50ee2394c5e240f78b0a03da0aecbc3179602f406a8bd102ba2f042c28f9316020f2c1198ee51f422f3c21885210ab6188c79c415d9792054e2208699020b1efc01241018a4a1bb4378865d06be025205ec0d5020202f42f4815d0c36067c0828c6118ca2a9c5b68c6707be054a082c19f0552040405e815d020a08720aec3e70c761032082c5e9020a2dc41c78aaa820b3cb4082838f0a4e17a455689d90c362ac42d7865f02ba203a082cf2d0bd227cc538861b020a2dda10ec0170bd22464557838f02fe2dd2082cb73020a2dbc57a8939200e37ca0cfc017020202f42f488b7150a0e3c4d08b52817b040405e819b980205262f48393154d02f60808149033e17a405e8c0507262aaa05ec5e901aa149c0cd8c09141e2a4430d813f0696302c05e8c02833717a410e8393033508762f4839313b1067e5da85e907262a120cdc177155a08dc0aec58f1551054e2d7834d0cbe091414d414985523cb4080412787262aba082c0171c82271c23183eb1299040615481050202049c5e1412f84de2a9a093c017077e241463080d507ae03f45b683d1069a049c58e87db029a415c634889901c605dc5114127802e241407e83d107ae2db41df80d51f060522080c105055203540808c8117a2323c293812716560f040978c7719122dec2c78661128a32540718a3102ee08741b78354824f005c4958f83146232241e18c7701fa163c1e883e7043a2dea080c10505520354080819b077e04bc0938c7b18da2dc41a585250cc2025463e838f0bce2aaa097c3e70fe224ec07480d7025e1f8c13e833e824f0efc0ae8153002a049a0a9c527077e03542c482051b121c0c1f3834b033e090414587db0f9a075c7e8877118ea163c0a9428b81aa31bc58b8c868483035458f8b3d1651067e57a8ee516f1057629380d518e2320c2c7815d1afa3df47ed86151455049e2938127033e06e6310839a833f0bcc0cf4127824e27ca0cfc0d5079e27ac0eb8a2e833703545e58bc71602149c1e58ee5179e182c5e28bc90b1e1f6c3e68d7d1dfa3f443cc813f086206e45024101820a0aa406a8f830202066c1df83d91f060efc06a8527033e05747458126833f005c1df80d5100628a451280fd0b1e0f441f387db0fc20dac4f990570f42121c5a885ad0b620a2c25f8a2e8337005c63d8919077e366c515834b02ee09041774127878603541e7833716e6163c5b7410197922f1c2938f83140a03545e2858f02023df47ed81971af904062c781011c6e1e543b4819b057d04060cf81011f29041615484a1020a31845e18c6518020efc0938a231f062c7411980d507261f2455387a30de209be2f38c66824f0d2c47f890301aa05dc09383930fb61e6c5539057074a0f4433985e70b1a319c19b83910de201241158532820b0aa413783bb020a0f946408c05072e2c821f2c3bb07ca10666478c0f165608cc06a87c90f460e4c3788ab50bce324a1f2c3e5077603543e487a308320c6658382331dca1bc418c8c0c88330e5c29380d506960e4c52e85e7164e025432e8b1e87cb0eec06a8c091f922c92082c3bb01aa3e0c08283d9944e04fc7368d7c879f05dc3ed815d20ae) (q (ReplayFast.packedGroup 6 0x131c03684cc851f006c054826085170ccc205427b8cc62fe2106c525027e083429f421b8a56086a0ebc5a100d106461f187f1182e1bf20a4c333064603ba09ec31d065203ba097c4c909da09ba093c409048901de03b888d094612a469f411d87ce3f2c0fe4101869e0fb458787b31275011e1a182d8804b0094181804681f708240ea4047808e30040a4810080eb042c05b4047808e3024080802501f62ffc0358a0f079a17a454882311d7201d207dc0d5088203ec507813f079a1a8207dc06b03222ffc60283b500eb185c6064047804a040403a806b0c3e17a409380fb0b0a22bc0e6861d0b0a0f1430780d50fc219ac3b68707027a011c2188f4301de145426882c903ad03ee2f4806b078a03543f0879b0eda03ec08e89d90c3608c43788a2c823b04fc08e40fb98f2374c71b4075820203542f480fb078a049c3f0879b0eda01d476585e3025d01d64ec8aa500ea228207dc101004a03ec0c8c8ad0c12064207dc1010bd2049c06a861701f614941e28f09083d075e0eb8aa8802f005c14b426f802e3dca134c0170521094e00b827a848b005c1344237802e2be207ec01701f9033e00b80ce800b005c0024235802e241a117c017063d07f600b8f4683ab005c27f41d3802e07f20d3c0170cb1066e00b8350832f005c1924171802e1a420aec01710f1056e00b83208283005c16040ef802e03ba01ac017006904760f983c501aa351412984f502e20e340cd410181aa04046358c651802318c08e8a23079207cc3e687e10f321e6c70e8fbd189e0e4c55385e718be319c3788827046631840c48b1c823b318c635802501aa01ac0a08c4e82030354080811d141e04fc1e687cd0ee21bb4601411d8202301c6078c09004a01ac0a98bfe8203056c1e28101146204fc06a87cd0ee21bb463b410182b60f1401280d502ba1f343f086d70ee21dec3cd8101032e07cc70e84f50a0e04fc08e838d0dda05c4628819b81aa1f3436b81ab01261dc47ed86a11afa38dc2c684310a463a342648b71092e124424a848c832f0e4c1c68aad16e6179c1a783ed1d1a31bc64283850b1a149432e8e1682030f1406a839313b2179c5128101145905760ad8025190628ac6cd81f302ba1b4c08e81711e4e3bd20aec76d0dda31c20adc02501aa01ac0ad815d18ba0f1415f415d804a01ac0ad80d502ba070c1e287cd0cd61dc43838197163608cc1c687b11e462daa0cbc3c501aa11047398621025d0576012806b02b603540ae819718a2316c29283c5072616c43f087c9154a1e842f38b6b054e0e8a0cbc153078a0a6a0aec02500d6056c30682a5115a3c6c0ae817f8c4217aa0aec0d50bce05746288b6b18b2149418d415d8882054c8188c7882b7009403580d5191e320c62b81418a0e00ea07dcc5118ea0ed463640bd87921a1c0f98793104d00960128141017a18744828017032d02f60d38025028217a40cd815d017a178c07d815b02fe2dbc1c78aa882ff074c558838f16ed056e00b815b02fd074e32e85af0a4a03540e9834b0462414a0e9c52501aa27645388b7d027e1da437640fb804a066c2f180fb034e17a40ea8a2518ea2aa462884410462074a0eac52501f600940a081a702ba035411781d5192231645bb85b108820d34330873c845f005c31d895311fa3f9c49141d5834e14940ae80d50b5e19740ea834b071e1cf42208b6a83ab00942f4815d01aa01141d48a70834f005c48c8141004a18740cbc1a71ee505060a08c01029200920a0c0bd028216140ea4141832e05740cd8141004a02f407d85e903aa178c1178c75080e2aa2117c5250c1e050411b8c0d1522302c2d88f19086206245838293045e37cc3ce87a70f1e1c1c2fb82c7090e08d211bc39303af03542928d7d027e27620eac15d004a066c0a0819701f617a40ea8c511dc231d20eac52503aa2ffc7f38c0c83ab149406a8d73072601120cbcc7102ba066c0a08525033603540cb419b804a02f430e8587115e07540eb819a83ab009405e8587115e18740ea81d79b12075c1f3801483af005c1028d8907d60c920eac025017a161c0ae81d501f63cb42c388af073e075c06a87e10eda08dc628855518e908de7298ee518b5075e06a8b1b10162c7a0eac8af073e03546048b250c2e323433587070bd22abc185822d0585069e19c827a832f366c6be414f8412118a0a0c3bd0786283a097cc591ca631ca07dc6170049011e06a87e11ae61a843cd82330a7500960ae80bd004a16140238c6b18ca0efc7c98b1d025e03ec0eb8c68825f16147c98b1d18d60efc0718c690b620a4c119828f0e021ed47c68f67025d03ee2c280d5092e18846338e73086214840a784350b3a05043bc4047817a009402385851f26057417980d501f61f843ed866b1f821e6c3b690570e0e065c09e81a7144a004463a41a78dda04fc7728a2e832f188c09e814f086208ea0a7c60b092e161479d8520827b27ac70d8b1e81f702f401285851f26011c0ae82f301aa1f843b68f3118e1011e00b80bd004a011c2c28f9301aa038c07d892b191e2cac64a80fd07ce2dec63b8525162d03ee11b804701aa1a1c3df820508b21042023c0250942057405e80d50776011c09e8929124a303c644829d146206245958e6f0fb619ac39b90570db21f7407d8fdb061e0c1c2c684d90ce6432c1e881d5034e0e9a09ec02502ba) (ReplayFast.packedGroup 6 0x16bc1778f9f1d72199c66a845f17cd0bbe2d7861306b6092c7eb8cc28403148c100413180fa109403d807d0bce04c46318cc7166632cc22e838082630e24218813118be30641778b2e82630fcc2d7802508ba14241f280a102622c2c60d8c23046626dc305855b092e3e7c6918055091104c6012850901420f9422e865d0b5e067c4db86491a5e10246b3874f0eee1e4c3d587bf0906155c2d585cf026218d2204c66706ca08cc68a8b3116722c0c2ad810108110fce59b8c6705de30821f2c42f1cd502962ad8487014a14821c4c4251976334c59d844b0703197411983e486bb16bc23342bf8b5e19747cf804904560d6c04a852d057d001e02a8006860314941ae889085df14241c08f6c80fb01f403d82ef0bce0e1c1c4830107e50bbe734806b05dd01f6257807c89673ed41af876f0c8e3802257c12507e912b629285928957321466f8b49095308cc1b0407d80f6179c03e84a90956318c66385af130a1e743c68cb30cba3882255c4ab0a1220cc32387fe895703547398c668953334c2d785bd0f461f247018df90cca33545f38009198501f6254807d183a2ccc11983111b1901f603e87a30f3e1efc3e48e6b01a901f64c2807c8953334c59d823b0f3a1e342258cbb0cba370a1efc3df0c8e192472885c0824b191c32480d5024a3c12249c3f5130a192424987a487eb1a841b283de80f7145c03d80cb0bce12a401283c507e912a601283d50a1210ec21e832f192e26dc22e8d2f106510be3de831e80f701ec13f802487e70f14605427f84fe179c1c38301071326143d2877106c615121c3cd11020240ea180c5a9078a30f213fce6902020bba03dc517088e00942f389b708b20c0413f807a833727a40808afe82af3bfc781847b074501f611d8b3680f7055c03d807d02ca0e246ea883d070e0fcc0cd80ef09da10ba252c3011f411166739835f19a620cc66344419e423adc8008f32863b199c22c831c865f0a14220832e88bf0d3c1f6845e8947038406e849b8b421fc224ac43d130903ce13880f289271dc478241c1847a0d12047c08d011e022c0e082de847b00ac00c823c87eb10f421d8c1082af0fd40ab448f87da37da246c0510899122e07a8e4a891308fc10b84fa890f182c24984e7205d12067518fe288df0c9c80e40ab828a02aa235c0331d3507ae33381ea86470c8c205446788ce0252176c5af16f9002624b800905d90c261848de288d30fac07d429786960a5a200c4010b55119e1ad8f9e863b0c745e0432f8876319a191c333064638ac07741f989da07e2125c6650495078e19781e28323064476740098ce20022232c349069629b214fc00b053e1262230c3cd077e282a22cc43b00490f661ea83d888a73a4443544438886005a228c3ed095e245a175c3ed05d63c6a227c6670cc62f92079c7bb01e5112e6698cbb08ba31aa222cbd917ea2fb45fe8f6517a10ece1d98220808f023c04580d301be011a221c0d71ea510de29284aa81a33e6c068442d8c4a188c07742d180aa0b42111c223139910ae2d885b315d10afe297873e84df03f41f5861d057e09ba213c39b080a0cd21e1c65d08390e6e67883c3073505ee0ac838b02f5109621e8024883f3ebc31542e38a0a0b8a20ec45d07c90c066858d2d08f634aa000c90111f6000212ec30104b910661fb8916882b058c1c4424d849a03ba19ac92710c611f419a440d878e3f22076c0ed04b910260298006880f082c73b43fb82b205ba1f2c5af0b961b8c2df43df8f921a846b987a30a750ea61d48356857b03b415e43dd81d2035c1a043db8cca199c5f742c1858233421ecccc5087232aa1eac43b087a326a18dc08b0122034c070831a879f11e478343c992f2390c23c8e46878711f423d8f3e877b255c6a543bb8776140c2848abc87772b9c2828ab8814b029428f43a986e20e465c9839111f235421d3c0d301be0cfa1cfc39f07450e966cb89af1b390e8602d844c86af0d5c1d0426b84e609c41358ee6874735c46ba84771add0e866bf8d7908ee35ea1cfc26b06af0d5c23e847b1e390d5e1ab8f248737361423b8d86872f0dc46b0439188fa11e47414385821a10321bfc50906d504a608c812886fb1e343b4436f9cee10421b6c45d17590dae7ec863486c310f47fc8e1886bf1f243d1843d0b7a19346b943559d9a2612128c43904a10d4e21c835188ba09421a2c08f01160b7a19cc0a701dd08067a2820111a10ace5a182b2866f198c2d88e22864b2f4c2838bde86433e5c15642e38a1232aa08ec3e30239052e0a5836c83f319541714103820607e215ac085056907b61be81ec8143199405042e3885a0b8a0fcc1cf03f10c7e32e8352863b10f421d8bd28637147c2644319844e00d2189c0a513610ace1598c1885d30f2c174430f878a0efc5de430b878a30ba183c3c518550bce1e28c1e85b300342c482d885df0f145df42dd878a30ea16dc3c5077e2eea006c20500190b661028f2b05f202d2049c09309610b46168834485930f341e28a1a852f0d245ac41e38c220a5c0f142c78cce198c54642c5852e0b6a161c10905b908361e6820c858310e465842bf8412065a15ec0db06810aa61df8a82854f0f1454d429d83e6313214dcfb705590a5e75f82dc8417036c075820a825b3efc0964295879a382a13dc66704f50a461e583bf14b1055e0ab838880db))))) (q (q (q (ReplayFast.packedGroup 6 0xfc34d40a5804a02941eb8021033608020f5c393183d066e0cd81eb014a0f5c1c98021047238fc0a68b13183e178c30f822d136e310c32e845d04c63bdc6a78fcf1a3619042ba8ec11e0e35c42d1847d10c9098e13382731dd235c46ae804b1de60adc6f5419b814a07ac1eb819b004238fc0a685e304ca198c131426595d2197456283010856098e30b8aea83d70f5c05280210402066c010814d03d620cc11c862d067a00841c98b13045a0c3469041eb8a12299454e8ac5133a3d244f087bf020207ac5454259955e0e4c604420195f630ea0a6cc2b07262b42052c3d7004217a42f3819b004a08045a68d0119ce311c6688d050a4a08ec67b82590b1a3a343398bfb07a20d2c0a68d0717f6199c14682951ae632c452984310149096632e845d19a2259443288d30ef610c416084f51df21484683423b8cca163c3ba89648403009401085e7136e080461d8b4719ba33f4188845d081a00843338d2717e209f42474201804a14240cd823b0402310c666899d1066293c333810117ed0806012823b0336080211dc50918562cfc7b683110f7e0dfc0f5858d1d1a2faa100c0250a12117432e88330c5e191c4bd41c184c60d5a04acd010a0a320a03dc61b05d5011e0f7856e8043008406f80d3003200ac03d823d012a070402385e300fe09641358e711c71011e03d8095004208f4023826d04e10706010807b1076008403d88370382178c418832b1089070604a807b004208f406f80d30686011c2858da104e1025603d8021047a037c0698019005601fc04a81c10bc6096431d826a83830084048808d00f617ac100823b038219b42c083e70bb630da11dc0210032034c03d85eb012a01fc11e83a70bb609aa100c4a30041025641b883b1062064421e8e19108e1dbc3d1823b104218340e0402180f60a9c2f1802107ae025410082650726301a132c43d072630f461482771d0e3862100cae3159e0cac556409587022b0a010c02504020f5c04a82a70042178c03d82eb087a1844118839306c230b45dc827706961e94172877104ca3c1445682b284030f5c04a82a707c20fcc2f1823107260f0c6104095804a008415385e307ae025403d82eb055210f42f1807b0402124c5694201973e178c195861715dd025603d8aa7152a2afc56383c5014219742d78ab705d63e0c54389dd0cce0d2c1258ac10c2e16145648eb90cd61f3404a83650db21e6410042a7804201ec18483d7063a0a9c1188388854f0a9c5618acf155a10f4259431d87aa0c741ad837907920db21bcc39318610d6e1ad8024863b0f541f98379070e20cc3318393063a117c61143f3872630021f0c39318310f5603d83d5004a0f8456b81910c422bca1f0c025087a24bc09283f50b1a3a3415443d580f62a9c54a8acb078a20cc3338663150e117c56443c984620d821dec1251ae50e061c98c1c86f30e4c61243698f2610021adc43d0d1614243a7898109090aa61e282a8864b1efc6fd85aa863b30940658bb680430f5c1ad8271033601ec18e838100f60f5c1ad827103360c741c9807b07ae0d6c13885e303360c740128239064a0da421e83610042150c09f82651e5a111c60985030c723c0a1b4cc2107863062192cb0b162a0cac586431d864a0092138c07b0336009411c831d07120e4c012833d06d209c46128fd31a4220ca18ec379077a0c746b387bf1e922b2c1b08ad6877b2a541b08a9687130de41c0c393180e30741b08c2886f32ab45618361159d0db61c98c0e86d32c2c583836116190d7654a843d15210c7618e8a5c86b70f5c136c07b14020d6c2f1832f004a066c41986630c4208c4136435b80f60094119823114c2299c1958a5e865f08cc1188a6a864b3ae430b827115910c761388a5e862b24448888b5084e310f41ef426d846629a2135c26d04d60c546b5426d84da098c1388d76861301ec2f542bf82ee244213fc3c9077908ae214849a822b16bc08a41a58cba0db2050c43b034a093a03dc07b01423a8442989c5014201ec7508853004e40ec74f843d04fd028603d822b01c2034c048808b005a00642f4851f089a13244e280a0845701ec750807b01a603842f4851f0bce0244045802d003208ac22684c9057e0c244af8915065625fa184c13111c222ec482866705df14240cf42bf92d60cbc257422b9396263449588d70b5e199c1a58975087a12b20dac233061106462928f1680f70f5c03d4173869e0f847168f1282c308cc10640ab840a02aa098c425095d041628485a501ab1f1c31740cb8cce20ca050c0a1084a02842f38379004a032c4c281610f4a1dc429e88a10c92291c4198a428197009425585a9169e12a467440a18142032c1bc8191004a0c7441983d48143179c1bc8191014226143d287a30ea6009428b844708b237e469683250889028664f8cd3198e28fc5f18f75020901ee2f4807a80fb16bc0b9407b80fa01ec212838680f7179c03e807b02620bbc21283690142318c4ae8c1d12b2331c6598433087e117406a8bdf069e117c22840d58cba16bc3338df906ba3e7c3d486890a5e08ac2e781b50cf21bac6e240a189420d6c05080d518be240c47f82be8143028441986670cc62f6c22f8cb8814314241ad83e5014220cc33381891982117c5ee435b8c2632dc633850901423f5c65f42ef80fa109403d81310bce32ec6698c6b1996) (ReplayFast.packedGroup 6 0x1b4c3b686ec83c70b5c4564017802e078a110c01305120e1400e82c10441086684c82e082af055c1d1847d079d07860f08262842f086410b8ec31f610b8e06c909c838f3b146ee84a71d9103b6170804f038d00ce2388473006603b214ac29514990b761c78010848b057412242db9e4e3c6c74681e708850b0e2789004853b276c28189de80bf017c54b424993f227d44fb835313fd084e5b980f306c22e520dfc38d00262e72049c66d1e1901be009824880bf009454a8a9d06562a7a020ca9f03e6278a008c01115ae2b2c0098a810692024c4f3820d065e2bb2008cad70126279c0df81ef056601bc09d884b07ae2a041a48661046e103c2088a8f15960f441f5832d0cce1bb4292812b045e0094008851700821da434184ed0776415c311805f16a217bc57941bf95960acc049806f02d2009400883bb157a145c10984391db1024e159809305862a3a049c34b077e024c55e819500de04ec5658ad70dda1dbc3b987510eba1c6c1b3802508720eec2428aed0466026c258409380d62a3c1a5858900de04ec56582b30e06362457983d115ae1bb43b48f8320ae105c535406f9596009414e8aa300de279c09f8011157a0eec28b8439088e390a008c9e7159604fc56b86ed05862a3c3b48fd1037e2b7c0c48a6b0022024c57942c3909608da008c13f0dda1dcc38d876920ae1dbc37b801115d906fe573884b127208dc547409395ae2b2c012862115e20cac576406f853a2a8c42583d715ae2b2c0128205037e2af41dd84391f561dbc3a8875d090a01bc0498f2a853b0fe415941f1853a10e40f841bf8b1206fc4d887891cbd0a6e0098f2884ef09dc14d42c1884211320f5c13703d50ade1e384bc8567004c73342ab822e14620e0c1e503810aa619580f2854f0a9c0098fe514f10a9e009838f07262d820bac17507610a5609f80f285272fa45e480f305260a545f9876f0f4612545f84295979203cc70c8bf085272f2407982930bce2a22149c3c917e109de07b832084e7140c258851d049d09c621c802484db004c884424d91c6295c1198a7a83fb28040f9822480c7161c457406187820a4c1a6865f0b66018c24e806083572a7c1c68a7c81e7004c5c4838f158609b460e827116660c9c2f38cc5134e2f7c1df824d12be0f5c5c4865f08ae318c20881ef08de0be40b68169196626dc51d81fd08ba188c664831f0f5610743cf86d106ca093c0d580f31a8d09c600983cb171209c41c7824d06f63312138c26d183a257c333823717bd09b6009838d171109a6208840f05ea0cfa133c3af05f5098e27980ee84b31324898906683ef1b940fb424d9586179c6634227844e09a211fc6711b1108ee0a4824c840f081c077410f821e4062116c38d14ed08967408ff7045a2c4a0e1c1c30555002e34086570015080606c80d707ed07ae1d6835883830eb4466414d83be0784339410190d61262052c35d153901ee06c80d707ee24ea010c02f003608fa009c07b0026008405285e90201029603d801300420294080c841072623c2052c5e700260384016847501a600844788983134a27044dc83c51232147c22e85091a5e0bba03dc07b0026023476780e101be0374069802d003200844658841047a199c1df89a5089a246403f846d014a178c41989c0814b20742f5826b0c82070203dc5e7002603840698091011600b40148019005600842f489a5137224644418983089a270428f850908ba132415c893e8027089403d8013014a00841eb8201029a09642f18e3f03d614242928f83088e08ec28b84391a5a35cc08082da847730541c98aba844b029403d801300420f5c0128201029a3e0c0f585eb0c2222b4112858f0476197422e8865087201141c98c14847708ec57440018002152c23b81998332098c74b42658a12234a131c1991b0238a20a0c14105c106960d28e9c838307041cf41a5874a11ec23e8f5681ab0b0c162407b81aa0f5c009807b004207ac0a6852504b2178c30b8263072609ec5458aeb15d20d2c21581a484c709ec6218bbb188a197422e826284770e4c62140d5802600841eb80d5040238fc2f582590c4220cc3318782844b2b6c1c98c3283d707ac56240d5879a0f1450c40138bd2004c01080d51a02339c6478cb1058233447da876f0ea2179c7b28d0481ab029406a846f0026111c28b8021004a0b8c1128cdd185632d46528307087234b417742258042009417184470a2e089416e8cab198a0f64292823a844b179c112423b9a5a0a32112c021004a0b8c28b8101136e0b6c41986671a5e11745fb40d58026029401080d51a02339c6478a5319623344281899d138a311a06ac013088e145c01080a507ae009417185e7136e035466e8c2b196a29146528225087234b206ac2e301aa33f466283d906a10356132845d07ca34bc41982db08be345a009c0131f060292009c02107ae097c05285e7002634046738cd1191e3414734823b031233da009c021004a004c66e8c2b148a14240f980d50b55004e01080a504ce292c6628cfd027e149432e845d0a7e1dbc3b487a920ae3f1c18f89650aae33fc2c6845f0ce62fc41e883150025099e284826507ca099c6678a51133a3112133c45f04cd099666682651885099e1ba826711a6163c524899d1865099e51e8be105fa32f2132c99d149d098e1a585b3175902f633280bc8337)) (q (ReplayFast.packedGroup 6 0x226044805f186a02bc1c98adc815f17a401b405f806e017c0a683eb0c76102a02fc03700be08ac057861d018502be057803701b6034c0cb40c3823a3d340ea40af806e17a4044822b0606115423480188113178c01b406583ca079c339405f806e01940a6846300bd0196032805f806e185c01b85e30bd2017c0124065806e39040a781d4806f00dc1fc80650535020e21e81251065019601b83c5026100de01b899f18720f5c5d0838f133e0f5c5d08349004a330c21e80110bce0c0c67c83db0b5e197c5a2873c806f00dc0328a99004a306c2f38c350656309a032c06501060c0c5ee4065804a16a40328ad90656179c6774065804a16a466b4037806e0e3c032801316bd019601285a913220f5c5cd402d973a0e3c56d402b8a12199c12040298a12009200cc0130ce6006430d80250c76185c30f805f1e9a102c10481e0803319cc2c6808913fa19cc00c8e650b41006605780fd0186004c014802d01ba03840ac846d003201940b4891c8033034c00c807f01be004c015825701c200b401480c3040a3d340a3851f004a38f422483a904fe1fdc09f88968187103c057c6730b1a022401286170c36017e057838f071a017a057c013015e02ee53b8a7514f6064453f40af80260e4c0378b5d16ce06445b14089854e009408282b2810f055c1d4824c810b184445682c481070efc3338c61010320cc0794037871e004c5c340058ad60ab2001c003006e06a4001808110aa020c04380050da9000e040800300260e34426400380060214041808701120adc38286d7082607440794089811202bc009800308261b5437b80870106268c1c688a8815f17a44d940898726004c1c688248007000c0d480bb0ff9020600980af010206a406380890186239a063c95501e6237c160877d0825022604280890106098a057c081000606a404280890ffa204440483730f0e1ca42b287f905b602ba01bc0030352021404180370ff9030e1c6889c810306a404280830186020446f81d1027e1b4c3b686ed11c902061c680810006040414988a31e4e3c6c1f6834f08be3a340638175054222bc1c185df122d040604082e101860b5c0d4866f0b0a031c442888f112a04fc0f888888187020400187f901860b5c3fa866f018f3c9c2b68e8c818706a4001838d0ff902be1c687f48103000c04080af01770e3414640af810202bc1c68013114502be04084130d9e415c2b24081800606a404280830ffa159439386d7006f074446f40038352078c0018037011201ac04080af12aa25dc4868437126502be33282c10f0a38443e64081810a02244c780f31226397449b40058dee268c4774003806e065405d80c7018602040428087015e13b4080813d0ce6052c0ee8ead0026080422980051d1e059c001849f1d5615642d185990e6a07da0b3c1dd010a021c30b86b303463aac75285a311d621b418889b2827b04040578037029619c409e801302cd04f604380851d4e07742fc86170836068c7478ea507fe04f20b3c45303ba07040b388ac838320a47488f968297180c7bb4101815e13b40a5857703ce233424080e30201052e3398faf03ca004c1fb40af806e02bc1728089010a021c75480371eee02bc7bc86170836068c74a8eaf080a0214043813d89ee22c2057c0890106021c6fe82b51eee02bc33988511ef2130417840af810602240438dfd056a004c38540378112020c04380af03c600dc09e814b1bfa0ad43398faf19f60704017813908b60aba0a5c4ed027a078c057814b03ba3e0c33981c10201052e01b81e3103504f601b81e3015e02140418087027a079c15a881b1ba104f60f18037015e04f427585a0827b022404180871bfa0ad47f188cd10a200bc32d8601139900de03580af0106022401b80871bfa0a8c15282b504ce06140f1893a806f078c0578f0f010200dc14c82a503ba21842768185053e04f423540af810a022404380af05ca052c0e68587115a0e641678ea91c260bac43541cd8296021404382ef039a13dc46041cd810a022433281cd06e50bbe042808709ee22e20e6c7870e521e142b28f011161052e04082e50296028c17d80850112021c17c88ef132a0bbc4dd414b814602a40e688ad02960b3c2ce83b707de03ba17cc08101460bec05780850112021c7878ea9059e106c17c42fb854a0edc1f8842c85f3021404480871e1e3aa468c8e95059a3abc17c84030fb6261c7e8896d06e6266a17cc8db11ce237c1da88f685df0f1434242eb80263a42172c1b305ae19ba131c3730f0e1b640e841a98352098c04082e512ee24344aa8525046e23042b287230eda3c144ca42e581020b043c387290aca08dc16087810eda22e445a85271e0a2322160c08501120dcc7b4894e84c706a44c7897d0a56020404280890ace1e1c3948565046e0a4a0d4c2630352078c16042e180262202160c2e1010a020c18182e50aca22e409f81d11faa0b02172c0850106021c39287270dee1b5c4d181d112c50b8617083030ff10b8604180870aca1c9437b89a3102d0a3600987f483530b5c45681a90fde06244028809101a0c0c40085251d621fe4333828c83530f34042808305ca06a417086d285cb0f34040813f0606240c13788b9019625ca170c76d079a021404181a90d9e415c2b282c1860622e437688bc84c7021404181e3102603cc09f81d112fa) (ReplayFast.packedGroup 6 0x4c0268003004e22bc308861b0c7218ec01a8023014e130c05684b7011226dc0d340038032000c009804d060622bc30e861f004e184430d83f101de056c07689b7088e18e4012861b066a0e6c01582a7080a010454e8a9701422a4a001c013009a22bc2c580050c3a186c30f825b004e184412280d500320fc40a083ab02e20204033846b1bde3d2c6e082c301a203c4012815907360d5c13f856907220b9c0d283a9023e0484001408980f6259c0ea407b832e19ca037c18f1ede04dc7e1404d815e013430e81d703b6053430d8617011201bc03d85e90c7600944db807f0c7202140d1408793ba27945bf89e0810b216422640018472012c223802502d600044e7802b008a0a74781405d8472021a026c5e9009a18740bf863b0186094c034404d8c36185c07b8189136e0094042805d0c3a037406b814d00ca076c2cf8d8b046a111c2c186730afe17a468f8587013e08e405b822703460134000813d016600ac15389e10142278a0d1c39b07220d5c213826c8313114c709417f810a3f2c2f48018818719c400c408581ee17a402e8617018608f42358def010a384c0c4863b00ca05fc0c641898bd218ec00c89470ce215fa042c5e90c220174168908d0b0e0354042846304020062061c05d0c7620ba02ec61704463ddc308805d0ce615a433740b39466276c51b89f5146a030c51c405d81ee185c1118f7700ba19c438582010c2214d4709857f0b0e18ec059405d8312005c2314035804e03dc6f7846b042e09dc01a80ad00ba13220cbc3f103a9060e1f88106819b184406641079c0e0752076c10701d9057604c8025087609ca027c04b1f1e013c84d411b8662046a0a9c57b005905060ef815d0281044e2818024818b35642ae8d928113007400d801f00be0d6429c865a810730a4615814b018a30c4012808302a6022460940c5805617a454b408987960f345868f831429017e00e801f0b7500de2c2802d805a068c0cb402d804a060c01b805f005a33dc65e82050112336201bc1b9005a06fc01b805f022500de0c180130302179c80e8f83015626dc13e828705b2057c0e080c5002600941d48036838321641d041bf837200945ea8c990cce0efc1af8ca8805b060c009859100be00b20dcc18300d624d411b41a98a0a00920c1c1830347017c0df41838306065e02f8c32806f00dc5ce41838026060c02f8cf7005617a456d418380be336402f81830bce044a0c1c05f19e601bc01281830c5a017c65e83e504ca16343398faf07d62e7452489970bd633d41a48623041a08a411d4191827e1a820c1c05f19d9044e0158ada81cf044c073413188fa009208bc02b0021039623d80248103045c0b84009832200242f48cd08013009407985090306052c3168131196a2f8404086650cc632f46678197166a00243108517136e039466641978622198c6678665197a0dac1bb858d03e60e7451e408183060bcc040419180562b12098c3bf0cce04c20c1c183060603cc012802b10660ba44d683bf08de2a1a0c1c3030cce22ec227862d037104c60798833004902360468025026200ac57285a900222b542f1832b15dd04c62f381310106340c1548ce0826317a42f38d09065633aa046c08d01e60094181844f02622e3c4198cd50bd22e2a098c96f07ad0236098814b0026393a005c19105320ca4046800b01220bea046c19105320ca404681828323022c05182fb03070614216417f8c222e9c0ea41758b1e099401240fb86560092065c247004901be1d9825c802f0c0c0c8806f002e17a428b872d02fe009200bc02500de0aac0c8872d029a0814104816d02c6111c2f58017002608e4415808680df064403787f108aa053407d85ea80df19cc3f889a9032205b403788591e960882037c19102a2060c2f4841f09e205b4012820502d2058c13f81750196140c0374191829a18a42f381970fe219cc31389a9041206420cbc5db032e0f9c20a41978bce00642f38629029a26a410484f3032303bc476811c830718840b38025136e17a428b830302ff05d40658503040a05b40b48163088e09fc037c01306c60d940ab82790752092410a806f027e2e12065c025136e05b40b480cb088e09fc656828506c60d9425240cb804a08140b68169088e09fc0658a37027e3272065c0cb0b520cac65340cb935a32840658bd282eb00944db851702fe05d465582a9194505fe012820502da05a4223829504fd05d6012817f08ba05d428282a91a0105fe66e843b049e08143d28a4301e61dc4450417582ea337412880f282eb10ec0f4824e82cf185c0bf400383b2000a053c331014d02ce16289cd003a02cc10c414f996e337c0128ce30b5233a42f4802b15a5052e0a7814b1849053e0158a10829703cc009802b16b62a542f383491842300460f8c1901420f942d78c111846092c1ba8c1a827b27e41c68a148007000c8164105827e090c1b34101871605ba063c3af0325030e0c1837d1c3101be333834b041a20cc5c8402b84be00641c78393002600940158b6307c62d5c5d18667077e004c455826f10662eba015c025071e0e4c0098231005601bc1b08b5c805700ac009825f00320f8c057ce2f04dd00ae12f801907c608c4012838f0026084c0158b9906c22e42015c5a900562d52044cfab0a0a08743b7405f804a00dc2f480130112017c566832b0535))) (q (q (ReplayFast.packedGroup 6 0x139c1b7403f801a000c181804b005200fc02480d91416199c70e404b800207ec506866714a6291c0008a410a4a207c2128f191f6a02343b483d70c42280c1768a5480930c0c0018a070cce010e00680291c3a00fe00683030006118406c89ac801b0c0c149866700062824079800d0bce004c01f813f0086109467e8ba30cbe3374292804f0a7e1dbc3b487a91f8e01162ab83710ba1010e0c880f2807f03cc5268a4b084a01f452140338c460352006c16700060c0c504800d011a33fa006c00d06060a4c079802b006604fc01f8039801e115c1e88038807f004c181829301e629e456785250a7e19843b486750b622b8201ec65f0b66019a01cc1ef002e0c5c053403386060a4c1a580f3000620544ef83d70bce003c4fd8a4d002e292c32f80a7084a149c19b400d86060a4c0018a09001a2d1c67f802b15c2179c67e801300c22e8a006c08d00563b9407989ed14c604fc2f38b49000b10941aa4003840a000400685170006104400682d11f1e0004009802b0066004405e8f2b02be08e400982750056065415882d3059619bc0d880cd013637646fa8dc9000a37fa019c4110506000e01c8001001a000c28b8411065a023c193840f05ea06541fc80330152018c0d981bb02de0f4c01e84f10056004405e804d007e0d940248e331c52352c0e4869a807f35d402e8f06807b3ecc2248423084239141c54033881e000c01c803d02be00040068411064e065401584470a2e0fe4019403d838a06f40b780c7012500e62088003065a0c9c207816b009601fc07681c5051e0ebc0494003881e104417a800100060444143833e800700342078411000206541fc8053000604a422383030056004402280bd00de057c0c940338022011405e806e8007017c000800d0a2e103c2088053088e08fc2f3825f032a0fe400982d902be00cc01c800300ba00fc01e89b71db900f634d80c1039e3a22001c0131b4635046ba8d551ad2073c02180f503ea0a0436f82bb0e3a360c0018f6b06e235fa01cc01307f204c401c80f91a6e34e46a18d3504fa168c69d837115ed00e634e869f0e3a1b8400180391a9a09f41cb403982063fc40e58d5680670fe403780331a7a35bc6cb8d630086073c2d18281091608cc04a4033806600f401c8de8806703fc072801300e21a3c34990550dc21c7c001807b1cb23b5c6ef83710d6a00cc0e3809c80f7030419d8e7e80df365476c8e7d068e3c0a02fc00d081e1044029801b081e05140b7826102e60e2a029c10b016a006c02980130201013672183651e05003620783eb00d63e0c009801500de060411f85e704be103c20882f501c6070c0558589032a0fe407780bf136e13b4042828304fa0a1c061812f001a057c0a181af009a017c066808101a6073c0cd405f80be031407f80d101ca3bfc73c8eb3007a256a02fc13100be36642ae8d5a809b03840268153006a0c62037c4111f0600041d383d71f061044000840f05ea0cfc037813b00d6038c182802b00220b1c14884650e2a0d9c03d8a0081db012c61f40d98052109434c879306490226199800f0292047403280cd00ba022475d40d7821a102a06acf3b0a2d034e7ac855d1d6d034609880e51e3903366c18d7f1aaa00146af40c38186365c6d1805f1b39030e061813101ca3d5a061cf5b00ba3d8205ec02903522ae205dc435080e0fea051c069014644dc4c440b784123b1a059c01306460062057c613068a08bc19c40ad806e19ba012cfb50ed6013c01240a7806e3e4a051c9fd131101be06d80d901a601bc18940a18c2600dc266409f8452009a04cc0370082131a044cedd1ea23c9479b83fd003d021e53d838d153902067718edf0aba3a5a03dc0290d5501be0ff820680cf013c5d64063882219bc08582d504d100b601b80410059009623f802480bf11dc012405d88f20092027c45d004900b62bf802c809b12440164041892e00b201ac5350059009e1e681048047000420f401f80564202002c02b2221000e01583948003004c02680010006009c45786110c3e17a431c80050c3a01ec31d81d301da046a002c00100260134012800300c63cb431c86171e2a009c4578611088e187c30d85e91056008c002820303a606dc0d6814d13fa13bc08380350036007c02f81590a72196c1d582df009e0ea401580ba806b009403f81a704fe367c1b2815680470134000800300c63cb430b8f15004e22bc22385e90c3606cc05480a3136e069c00c83b9059a060a002c0010026013400180630c2e186c0c38005003e051402f81bd030a14e4778893a800b004c00185e90c760332001c00103420132000c02b000a00d400080f70046000c2f48a9d14b6275c54d815d1525001601a8013000203dc00185e9004a0e344e98a5714f629e40028a72806b004c011861b0bd206aa000c0230026186c2f48001005606aa000c61b136e186c009804d006a0fc430b806f0ce20ab431d8639004a000c2f48239105600b401180010862441480d805d20ce043c01580870082067202ec23913d209ac04382a70082017404183c31539017605e8efd157d0106126838d044900060128239008200040ab4041939e07f40128001066a058c02e4001a0ce05b42648000806b19cc30b80350006004c026861f031500d630d81e70c2e01ba011c01306060132002c43b013209ca001c6170bd2) (ReplayFast.packedGroup 6 0x2a011c001003701d4014801e800f0004004800b0cba013c00d8005005a007c0148035000e008c2c68032803f007c1c68076806b0004014858f000e00ce43284251a9100b61c68077003e044c5c140238ce6006c0088037005a01cc011806b1f26036c276805d02a600d401984c904b23c440b7403380b612340b7402d806e182c00a8041005a13140f5806c8037002402780010016004427a82e301ce139c0a8862b003605bc03c805b0b1e00aa004c00b00220f140a7838d175600245c6400b80a6004400c8011001a009402885250015009600080510a4a03ec022804702ea00a41a48005004a10c401580550cc600f2015c0010a2e00dc30580410065006601d803901f60142008c5e70019003e08c8042801b003400780010022001421a801900d601640318f90801f019c02681130ae60012006c02b001a01bc024800f00131494004404d80560134015838d14e50036006805080f710d403d406f805601ba03dc011000900fe01f838d174a00a45d8403f807e00a402b4077805203cc5ca80fb1745007e5d4838d003d01d6029838d17310046015801080e701640758022802300440148066801f003c0294049878a0f34024405b80b644140a3844700d60212025c051084a09c40254003800602ea038c003014501be001808680d3000c203406780060a9a032c00302f9018e001820080c3000c20c405f80060f7202ec00304150166001806880af000c61e405580063112029c00301050146001814a809b000c549404b80063052024c00313ad011e0018c46808b000c61d404380060d0201fc003189500ee0018b648073000c5b1401f8006310200bc0030579003e01580130459002621283bc800b003c01580130002001400380110bce0e345d88baf002e2e62002c00f00260024807802b00260f141c68a770bce053c5cb8005084a0d941ef4009801e00ac00980090bce0034292838d14f610941e283bc801b00ac009800c801326dc007801b007200240278d2f003d00260098008807326dc007801b0a4a00e401d8425024a1a641b48d728077004c1c68baa8073013c697803b001d007e1e2819e8037000c00982a701e6179c1c68ba517462e5400bc4250049003e001814b0106003c00d8017187a00942128c3a8037000c00789b70296020c292800100262da462583490cc2013c6238d2f0b5e032a00bc003001e26dc0a580830a4a000400985eb0016009400b842516c5002e0018c43084a04941fa8f19061e0c2c164800b1891005e0018525009e00940ba8d2f086210941388c15069200f462280158c160262007c0030296020c2928003029600ac2f380a5153a3c643108aa0801b0e3453a4009871a2e32003c00300022c640a5400380020c0c0078013002a000c21a8048800700340038001005600442f38303001e004c00a8009007e000c00b9105098a0214411825d00ae01441448127033201940c64017801a001c000802b00220c0c0078013002a000c00b9067003e0ccc09380b102de006c0bd401f8006003c8338007000200ac00885e70026007c058801d00aa009e12e8288803f000c0079067001a001c000802b0022179c0098109051605bc1c5802f0042035a00bc001000e00ac00880170606003c0098015025e0ccc05b4017801a001c000802b0022179c004803f0606000c00b80270332019400f818d0272188c1084027802e001c000802b0022179c009800f000605e46df80b900ea007406b401f802e001c000802b0022179c181800f002600540018065031a02cc017802107d2097411d400d800e000401580110bce0c0c0078013002a002400183f9043e057c0b4816b074211c4006805901ae385412e82f7017e0ccc3e9812f004e00e4077811d011208d40f38f4f1e423adc00f8f32807303ac276812b00e601dc15c805d012e1102006c01d005e051a004c00d0226009c0038001005600442f3830300260a5c007803f00722cec5f38b911976334c00481b50cce19841198cd50d8a182c29580ac8073004c14b8039160a2fb40b08bfa807304fc01580110bce00e45a0814f022a339a01cc667027e00ac00885e70026083429286ed0ede1da43d48fc700722ebc6828661009e011201cc233169e0bb457e4027801e001c01f830300022cb46508bd9069632c40b08ca6801f001c000800f0942005c021400f8096001c01f83030002003c045809101ba037c07089751296235c05080af0696027a007c00700020f5c01380a7002e2e0c00782dc804f03f41e88039000e000418183d7052e013401f83cd1c6e009c3b487730452415c36c82bf17b200ac30980111d32011c0074039809a001c01f830300022f9c01c8116809b001c01f83cd001a0c0c0008003041e04fc4ba8cbb19420f5c07e80a717220f440bb858f0435010e0078116800f00fc1e6800d008600a4003800f03de005c2d580a70f2619943434007801a00a401f83cd1c3a003402180290bce00fc1e683030002000c3328667136e001c004827b17d62fdc09f8025009e048c1388d2f1a2a16345eb8435025600b2003c0430bce26dc33186670cca0034014803f079a0c0c000800301b202345818be317b608cc0278d2f1a46145c3b18007006e182c0208e57099d010e00683030056010c3338a8b01b22a1a025c0010a2e3e4c25d831b01fa0fac0008049819e)) (q (ReplayFast.packedGroup 3 0x1c00e878900be005c453815904aa04cc882865b1f7e00544c48065021607e4264401d800e179c00e807b02b100760aa80068023001c00881ed07160bfc01781350191004600380110bae179c00e807b114d0076439865b01d204cc0ac4011800e00444b48672802300bc12e400f80420a22006c165000d002e2388473006203ac0ac400980ae03ec0224007801a199400380010012002c01183c51c3a01d2006c001002200a4002843505c6039c006805900c23fbc015805b02dd00360008029000a145c01b80e705c60044006806b1f2601a4007816f00b600ac09681471b8200740134029800e000400dc0090036) (q (ReplayFast.packedGroup 2 0x441432d8fbf0d0201c40154005800a006c00e803f001e0024027865d0016007c01a80a68017007401f802500310026003801d0016058c28b84470011003e003801d0016058c007805f002e00540ac82551f660026002803f005a014c02880090096013c32e88650b463b5a007c00700220034007817a802b) (ReplayFast.packedGroup 1 0x4c0008003003a17aa001c007003a00340b1815f0f12003c00486fb000a10d400188a70266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31966 : (runProg 6 (evenMask 217) (s31966,get4 s31966 0) p31966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h76 h90 h94 h100 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have good : Claims4 f s31966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4075 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),Z4962,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u28 Z1618 28),(R (R Z5588 u100 100) u106 106),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u119 Z2758 119),Z6986,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z194,Z4315,Z194,Z194⟩,⟨Z1008,Z5099,Z1008,Z1008⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5684 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3323,Z7272,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4474 u100 100) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5223 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2038,(R (R Z5840 u112 112) u114 114),Z2038,Z2038⟩,⟨Z3530,Z7540,Z3530,Z3530⟩⟩,⟨⟨Z624,(R (R Z4598 u107 107) u114 114),Z624,Z624⟩,⟨Z1384,Z5460,Z1384,Z1384⟩,⟨(R Z2346 u125 125),Z6823,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4991 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5612 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7055,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z272,(R Z4342 u112 112),Z272,Z272⟩,⟨Z1051,Z5123,Z1051,Z1051⟩,⟨Z1924,(R Z5714 u106 106),Z1924,Z1924⟩,⟨Z3378,Z7327,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R Z4499 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5250 u100 100),Z1212,Z1212⟩,⟨(R (R Z2082 u100 100) u112 112),Z6359,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3589,Z7607,Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R Z4650 u112 112) u114 114),Z663,Z663⟩,⟨Z1464,Z5485,Z1464,Z1464⟩,⟨(R (R Z2449 u107 107) u112 112),Z6871,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z5018 u106 106),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1729,(R Z5635 u112 112),Z1729,Z1729⟩,⟨(R u116 Z2923 116),Z7146,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4391,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5149 u106 106),Z1088,Z1088⟩,⟨Z1966,(R Z5764 u106 106),Z1966,Z1966⟩,⟨Z3430,Z7404,Z3430,Z3430⟩⟩,⟨⟨(R Z462 u12 12),Z4534,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1232,(R Z5282 u107 107),Z1232,Z1232⟩,⟨(R (R Z2160 u44 44) u58 58),Z6726,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3635,Z7706,Z3635,Z3635⟩⟩,⟨⟨(R Z702 u94 94),(R Z4684 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1509 62),(R Z5521 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6902,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4212,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5064 u107 107),Z971,Z971⟩,⟨Z1777,(R (R Z5664 u100 100) u106 106),Z1777,Z1777⟩,⟨(R u57 Z3034 57),Z7209,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4432 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),(R (R Z5172 u112 112) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5798 u107 107) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3472,Z7476,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4566 u106 106) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 (R u26 Z1299 26) 28),(R Z5436 u112 112),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨(R Z2316 u46 46),Z6780,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3679,Z7824,Z3679,Z3679⟩⟩,⟨⟨(R u71 Z740 71),(R Z4915 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R (R Z5545 u106 106) u114 114),Z1580,Z1580⟩,⟨(R u119 Z2658 119),Z6939,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4083 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z801 76),(R Z4972 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1640,(R (R Z5592 u100 100) u114 114),Z1640,Z1640⟩,⟨(R u126 Z2800 126),Z7011,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4323 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5108 u112 112),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1879,(R (R Z5690 u100 100) u112 112),Z1879,Z1879⟩,⟨Z3335,Z7284,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4480 u100 100) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,Z5236,Z1191,Z1191⟩,⟨Z2047,Z5863,Z2047,Z2047⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩,⟨⟨Z635,(R Z4608 u107 107),Z635,Z635⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5466 u106 106) u112 112),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u126 Z2394 126),Z6833,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z4995 u100 100) u112 112),Z864,Z864⟩,⟨(R u65 Z1701 65),(R (R Z5618 u107 107) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7063,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z290,(R Z4347 u114 114),Z290,Z290⟩,⟨Z1072,(R (R Z5129 u100 100) u107 107),Z1072,Z1072⟩,⟨Z1937,(R Z5726 u114 114),Z1937,Z1937⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z4503 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1220,(R Z5254 u100 100),Z1220,Z1220⟩,⟨(R u57 Z2091 57),Z6579,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3596,Z7620,Z3596,Z3596⟩⟩,⟨⟨(R Z677 u46 46),(R Z4655 u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1472,(R Z5491 u112 112),Z1472,Z1472⟩,⟨(R (R Z2478 u46 46) u64 64),Z6886,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4178,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R Z5030 u114 114),Z940,Z940⟩,⟨(R (R Z1760 u100 100) u106 106),Z5643,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2943 57),Z7158,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4399 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1102 u54 54),(R Z5153 u106 106),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1972,(R (R Z5770 u106 106) u112 112),Z1972,Z1972⟩,⟨Z3446,Z7417,Z3446,Z3446⟩⟩,⟨⟨Z493,Z4542,Z493,Z493⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5293 u112 112),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2202,Z6742,Z2202,Z2202⟩,⟨Z3647,Z7718,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),Z4699,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1516 62),(R (R Z5525 u100 100) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2633,Z6912,Z2633,Z2633⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z5069,Z976,Z976⟩,⟨Z1790,(R (R Z5668 u100 100) u106 106),Z1790,Z1790⟩,⟨(R u62 Z3183 62),Z7222,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4442 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5178 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5808 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3498,Z7494,Z3498,Z3498⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4571 u106 106),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1341,Z5440,Z1341,Z1341⟩,⟨Z2322,Z6788,Z2322,Z2322⟩,Z3707⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),(R (R Z5552 u107 107) u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6951,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4980,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5598 u106 106),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2813 126),Z7037,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4328,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,(R Z5115 u100 100),Z1028,Z1028⟩,⟨Z1899,(R Z5698 u100 100),Z1899,Z1899⟩,⟨Z3353,Z7299,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4486 u100 100) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R Z5240 u112 112),Z1197,Z1197⟩,⟨Z2054,Z6039,Z2054,Z2054⟩,⟨Z3550,Z7575,Z3550,Z3550⟩⟩,⟨⟨Z649,(R Z4624 u112 112),Z649,Z649⟩,⟨(R u28 Z1399 28),(R Z5470 u106 106),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2403,Z6856,Z2403,Z2403⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z879 26),(R Z4999 u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1712,(R Z5622 u107 107),Z1712,Z1712⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7076,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z294,Z4371,Z294,Z294⟩,⟨Z1076,(R Z5133 u100 100),Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5740 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z424 65),(R Z4520 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5269 u106 106),Z1224,Z1224⟩,⟨(R u57 Z2100 57),Z6679,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3610,Z7661,Z3610,Z3610⟩⟩,⟨⟨Z685,(R Z4662 u112 112),Z685,Z685⟩,⟨Z1490,Z5500,Z1490,Z1490⟩,⟨(R u57 Z2512 57),Z6890,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z945,(R Z5043 u114 114),Z945,Z945⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R Z5654 u100 100) u107 107),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4407,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5159 u107 107) u114 114),Z1114,Z1114⟩,⟨Z1976,(R (R Z5776 u106 106) u114 114),Z1976,Z1976⟩,⟨Z3452,Z7431,Z3452,Z3452⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4556 u106 106) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),Z5307,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,Z6757,Z2209,Z2209⟩,⟨Z3656,Z7777,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),Z4904,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5529 u100 100),Z1553,Z1553⟩,⟨(R (R Z2638 u52 52) u55 55),Z6920,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3841⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4231 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z984 28),(R Z5090 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5674 u100 100) u107 107) u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7242,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z334,(R Z4448 u114 114),Z334,Z334⟩,⟨(R u71 Z1158 71),Z5184,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5819 u112 112),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3505,Z7504,Z3505,Z3505⟩⟩,⟨⟨Z599,(R Z4578 u106 106),Z599,Z599⟩,⟨(R u28 Z1349 28),(R Z5446 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2330,Z6799,Z2330,Z2330⟩,Z3713⟩,⟨⟨Z772,Z4952,Z772,Z772⟩,⟨(R u127 Z1595 127),(R (R Z5566 u112 112) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2740 u54 54) u55 55),Z6964,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4985 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R (R Z5608 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2854 119),Z7042,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z267,(R Z4334 u107 107),Z267,Z267⟩,⟨Z1046,Z5119,Z1046,Z1046⟩,⟨Z1919,(R Z5709 u106 106),Z1919,Z1919⟩,⟨Z3372,Z7307,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4492 u100 100) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1206,Z5244,Z1206,Z1206⟩,⟨(R (R Z2078 u100 100) u112 112),Z6271,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3569,Z7599,Z3569,Z3569⟩⟩,⟨⟨Z654,Z4631,Z654,Z654⟩,⟨Z1450,(R Z5478 u107 107),Z1450,Z1450⟩,⟨(R Z2425 u63 63),Z6863,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u90 90) u114 114),Z5007,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1723,Z5629,Z1723,Z1723⟩,⟨(R u119 (R u116 Z2910 116) 119),Z7112,(R u119 (R u116 Z2910 116) 119),(R u119 (R u116 Z2910 116) 119)⟩⟩,⟨⟨Z298,(R Z4383 u106 106),Z298,Z298⟩,⟨Z1081,(R Z5141 u112 112),Z1081,Z1081⟩,⟨Z1960,(R (R Z5757 u106 106) u107 107),Z1960,Z1960⟩,⟨Z3424,Z7377,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R Z4528 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5273 u106 106),Z1228,Z1228⟩,⟨(R (R Z2131 u106 106) u107 107),Z6717,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3619,Z7673,Z3619,Z3619⟩⟩,⟨⟨Z693,(R Z4676 u114 114),Z693,Z693⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5512 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z6895,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4206 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z966,Z5059,Z966,Z966⟩,⟨Z1770,(R Z5658 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2963 121),Z7194,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4422 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R Z5165 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3458,Z7463,Z3458,Z3458⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4561 u106 106) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1282 u90 90),Z5428,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6771,Z2295,Z2295⟩,⟨Z3665,Z7803,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R Z4909 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1576 u63 63),Z5539,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u119 (R u116 Z2645 116) 119),Z6927,(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4239,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u116 Z1000 116),(R Z5095 u112 112),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1822,(R (R Z5680 u100 100) u112 112),Z1822,Z1822⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),Z4458,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5216 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,Z5829,Z2032,Z2032⟩,⟨Z3521,Z7516,Z3521,Z3521⟩⟩,⟨⟨Z611,(R Z4592 u107 107),Z611,Z611⟩,⟨Z1359,(R Z5450 u100 100),Z1359,Z1359⟩,⟨Z2339,Z6810,Z2339,Z2339⟩,Z3719⟩,⟨⟨Z782,(R Z4957 u107 107),Z782,Z782⟩,⟨Z1606,(R Z5573 u114 114),Z1606,Z1606⟩,⟨(R u119 Z2748 119),Z6974,(R u119 Z2748 119),(R u119 Z2748 119)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4076 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z4963,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1620,(R (R Z5589 u100 100) u107 107),Z1620,Z1620⟩,⟨(R u119 Z2761 119),Z6987,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4316,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1009 116),Z5102,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3325,Z7273,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4475 u100 100) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5225 u106 106),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2041,(R Z5843 u112 112),Z2041,Z2041⟩,⟨Z3531,Z7541,Z3531,Z3531⟩⟩,⟨⟨Z625,(R (R Z4600 u107 107) u114 114),Z625,Z625⟩,⟨(R (R Z1389 u92 92) u123 123),Z5461,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2347 u125 125),Z6824,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z4992 u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z5613 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7060,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z287,(R Z4343 u112 112),Z287,Z287⟩,⟨Z1054,Z5124,Z1054,Z1054⟩,⟨Z1925,(R (R Z5718 u107 107) u112 112),Z1925,Z1925⟩,⟨Z3382,Z7329,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z4500 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1213,(R (R Z5251 u100 100) u112 112),Z1213,Z1213⟩,⟨Z2083,Z6375,Z2083,Z2083⟩,⟨Z3593,Z7612,Z3593,Z3593⟩⟩,⟨⟨Z664,(R (R Z4651 u112 112) u114 114),Z664,Z664⟩,⟨Z1469,(R (R Z5488 u112 112) u114 114),Z1469,Z1469⟩,⟨Z2463,Z6875,Z2463,Z2463⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4170,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5022 u107 107) u112 112),Z917,Z917⟩,⟨Z1732,(R Z5638 u114 114),Z1732,Z1732⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4392,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1098 u54 54),(R (R Z5150 u106 106) u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1968,(R Z5765 u106 106),Z1968,Z1968⟩,⟨Z3441,Z7405,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z467 76),Z4535,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1233,(R Z5285 u112 112),Z1233,Z1233⟩,⟨(R (R Z2161 u46 46) u58 58),Z6728,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩,⟨⟨(R Z703 u94 94),Z4694,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1510 62),(R (R Z5522 u100 100) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6905,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4214 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),(R Z5066 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1782,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1782,Z1782⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7210,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4434 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5173 u112 112),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z5802 u107 107) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3473,Z7480,Z3473,Z3473⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4567 u106 106) u114 114),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R Z5437 u114 114),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R Z2318 u46 46),Z6785,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3689,Z7834,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),Z4916,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),(R Z5546 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6940,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4084 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u112 112),(R Z4973 u114 114),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5593 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u126 Z2806 126),Z7016,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4324 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5109 u114 114),Z1023,Z1023⟩,⟨Z1893,(R (R Z5693 u100 100) u114 114),Z1893,Z1893⟩,⟨Z3341,Z7293,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R Z4482 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R Z5237 u106 106),Z1193,Z1193⟩,⟨Z2048,Z5999,Z2048,Z2048⟩,⟨Z3546,Z7554,Z3546,Z3546⟩⟩,⟨⟨Z644,(R Z4610 u107 107),Z644,Z644⟩,⟨(R Z1393 u123 123),(R (R Z5467 u106 106) u114 114),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6834,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z873 26),(R (R Z4996 u100 100) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1703 65),(R (R Z5619 u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2874 119),Z7068,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z291,(R Z4348 u114 114),Z291,Z291⟩,⟨Z1073,(R Z5130 u100 100),Z1073,Z1073⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5732 u112 112) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3388,Z7338,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R Z4504 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R Z5255 u100 100),Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z6603,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3606,Z7624,Z3606,Z3606⟩⟩,⟨⟨(R Z678 u46 46),(R Z4658 u112 112),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1484,(R Z5494 u114 114),Z1484,Z1484⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6887,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4180,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R (R Z5036 u112 112) u114 114),Z941,Z941⟩,⟨(R (R Z1761 u100 100) u114 114),Z5644,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2944 57),Z7160,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4400 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R Z5154 u106 106),Z1103,Z1103⟩,⟨Z1973,(R (R Z5771 u106 106) u112 112),Z1973,Z1973⟩,⟨Z3447,Z7420,Z3447,Z3447⟩⟩,⟨⟨Z512,Z4544,Z512,Z512⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5294 u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2204,Z6743,Z2204,Z2204⟩,⟨Z3649,Z7720,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),Z4700,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u26 Z1518 26) 62),(R (R Z5526 u100 100) u114 114),(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6914,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),Z5070,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1791,(R (R Z5669 u100 100) u106 106),Z1791,Z1791⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z7232,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4443 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5179 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5811 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3500,Z7495,Z3500,Z3500⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4572 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u28 Z1343 28),(R Z5443 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2323,Z6793,Z2323,Z2323⟩,Z3708⟩,⟨⟨(R u71 Z749 71),(R Z4925 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),(R (R Z5553 u107 107) u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z6952,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4095 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4981 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5599 u107 107),Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z7038,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R Z4330 u106 106),Z247,Z247⟩,⟨Z1032,Z5116,Z1032,Z1032⟩,⟨Z1900,(R Z5699 u100 100),Z1900,Z1900⟩,⟨Z3355,Z7300,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4487 u100 100) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1200,(R Z5241 u114 114),Z1200,Z1200⟩,⟨Z2055,Z6079,Z2055,Z2055⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩,⟨⟨Z651,(R Z4626 u114 114),Z651,Z651⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z5473 u107 107),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2406,Z6857,Z2406,Z2406⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4148,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z882 26),(R Z5002 u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1715,(R Z5626 u114 114),Z1715,Z1715⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7077,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z295,(R Z4374 u100 100),Z295,Z295⟩,⟨Z1077,(R Z5134 u100 100),Z1077,Z1077⟩,⟨Z1951,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1951,Z1951⟩,⟨Z3413,Z7370,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),Z4523,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1225,(R (R Z5270 u106 106) u112 112),Z1225,Z1225⟩,⟨(R u57 Z2102 57),Z6713,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3611,Z7662,Z3611,Z3611⟩⟩,⟨⟨Z687,(R Z4663 u112 112),Z687,Z687⟩,⟨(R (R Z1495 u94 94) u125 125),Z5503,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6892,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,(R Z5044 u114 114),Z948,Z948⟩,⟨Z1765,(R Z5655 u100 100),Z1765,Z1765⟩,⟨(R (R u57 Z2948 57) u58 58),Z7183,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4408,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R Z5160 u107 107),Z1115,Z1115⟩,⟨Z1977,(R Z5780 u106 106),Z1977,Z1977⟩,⟨Z3454,Z7438,Z3454,Z3454⟩⟩,⟨⟨Z519,(R Z4558 u106 106),Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5419 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),Z6758,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3658,Z7782,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),Z4906,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,(R Z5532 u106 106),Z1565,Z1565⟩,⟨(R u119 (R u116 Z2640 116) 119),Z6924,(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4232 u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z987 28),Z5091,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5675 u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7245,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4450,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5187,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5823 u114 114),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3506,Z7505,Z3506,Z3506⟩⟩,⟨⟨Z602,(R Z4579 u106 106),Z602,Z602⟩,⟨(R u28 Z1350 28),(R (R Z5447 u100 100) u112 112),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,Z3715⟩,⟨⟨Z774,(R Z4954 u100 100),Z774,Z774⟩,⟨(R u127 Z1597 127),(R Z5567 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6965,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4986,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1680,(R Z5609 u106 106),Z1680,Z1680⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7044,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z268,(R Z4336 u107 107),Z268,Z268⟩,⟨Z1047,(R Z5120 u112 112),Z1047,Z1047⟩,⟨Z1920,(R (R Z5710 u106 106) u112 112),Z1920,Z1920⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨Z386,(R Z4494 u100 100),Z386,Z386⟩,⟨Z1207,(R Z5247 u100 100),Z1207,Z1207⟩,⟨(R Z2079 u100 100),Z6275,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3570,Z7600,Z3570,Z3570⟩⟩,⟨⟨Z655,Z4635,Z655,Z655⟩,⟨Z1455,(R Z5481 u112 112),Z1455,Z1455⟩,⟨(R Z2427 u63 63),Z6864,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4156 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u114 114),(R (R Z5014 u106 106) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1724,(R (R Z5632 u112 112) u114 114),Z1724,Z1724⟩,⟨(R u119 (R u116 Z2911 116) 119),Z7122,(R u119 (R u116 Z2911 116) 119),(R u119 (R u116 Z2911 116) 119)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4384 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R Z5142 u114 114),Z1082,Z1082⟩,⟨Z1961,(R (R Z5758 u106 106) u107 107),Z1961,Z1961⟩,⟨Z3425,Z7378,Z3425,Z3425⟩⟩,⟨⟨Z440,(R Z4530 u114 114),Z440,Z440⟩,⟨Z1229,(R Z5274 u106 106),Z1229,Z1229⟩,⟨Z2145,Z6718,Z2145,Z2145⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨Z696,(R Z4679 u114 114),Z696,Z696⟩,⟨(R Z1499 u125 125),(R Z5515 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2556 u114 114),Z6896,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4207 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,Z5060,Z968,Z968⟩,⟨Z1771,(R Z5659 u100 100),Z1771,Z1771⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7196,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4427,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z5166 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5793 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3469,Z7468,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4562 u106 106) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5433 u106 106),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2306,Z6772,Z2306,Z2306⟩,⟨Z3670,Z7809,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),Z4910,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),(R (R Z5542 u106 106) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u119 (R u116 Z2646 116) 119),Z6932,(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4242,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1002,(R Z5096 u114 114),Z1002,Z1002⟩,⟨Z1825,(R (R Z5681 u100 100) u114 114),Z1825,Z1825⟩,⟨Z3320,Z7266,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z339 7),(R Z4470 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5218,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,Z5832,Z2033,Z2033⟩,⟨Z3522,Z7517,Z3522,Z3522⟩⟩,⟨⟨Z620,(R (R Z4594 u107 107) u112 112),Z620,Z620⟩,⟨Z1378,(R Z5451 u100 100),Z1378,Z1378⟩,⟨(R Z2342 u125 125),Z6811,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3722⟩,⟨⟨(R Z783 u12 12),(R Z4959 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u28 Z1611 28),(R Z5574 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u119 Z2749 119),Z6975,(R u119 Z2749 119),(R u119 Z2749 119)⟩,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),(R Z4967 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u28 Z1623 28),(R Z5590 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2764,Z7003,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4319,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1012 116),(R Z5103 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5688 u100 100) u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3326,Z7278,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4476 u100 100) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5232,Z1182,Z1182⟩,⟨Z2042,(R Z5854 u114 114),Z2042,Z2042⟩,⟨Z3533,Z7546,Z3533,Z3533⟩⟩,⟨⟨Z628,(R Z4602 u107 107),Z628,Z628⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5464 u106 106) u107 107),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u126 Z2382 126),Z6831,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z4993 u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5614 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7061,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z288,(R Z4344 u112 112),Z288,Z288⟩,⟨Z1058,(R Z5127 u100 100),Z1058,Z1058⟩,⟨Z1928,(R (R Z5719 u107 107) u114 114),Z1928,Z1928⟩,⟨Z3384,Z7332,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z405 1),(R Z4501 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1217,(R (R Z5252 u100 100) u114 114),Z1217,Z1217⟩,⟨(R u57 Z2086 57),Z6427,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3594,Z7613,Z3594,Z3594⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4652 u112 112) u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1470,(R Z5489 u112 112),Z1470,Z1470⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6884,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5023 u107 107) u114 114),Z926,Z926⟩,⟨Z1734,(R Z5639 u114 114),Z1734,Z1734⟩,⟨(R u57 Z2940 57),Z7152,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4394 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1100 u54 54),(R (R Z5151 u106 106) u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1969,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1969,Z1969⟩,⟨Z3443,Z7415,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z477 76),Z4539,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1234,Z5288,Z1234,Z1234⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6740,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3644,Z7712,Z3644,Z3644⟩⟩,⟨⟨(R Z704 u94 94),Z4695,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 (R u26 Z1513 26) 62),(R (R Z5523 u100 100) u107 107),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,⟨Z2613,Z6909,Z2613,Z2613⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z5067 u114 114),Z973,Z973⟩,⟨Z1787,(R (R (R Z5666 u100 100) u106 106) u114 114),Z1787,Z1787⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7212,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4435 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5174 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5803 u107 107) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3475,Z7489,Z3475,Z3475⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4568 u106 106) u114 114),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5438,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2319 u46 46),Z6786,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),Z4917,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5547 u106 106),Z1585,Z1585⟩,⟨(R u116 Z2699 116),Z6941,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4087 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z4976,Z811,Z811⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5594 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2807 126),Z7017,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4326,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,Z5111,Z1025,Z1025⟩,⟨Z1894,(R (R Z5694 u100 100) u114 114),Z1894,Z1894⟩,⟨Z3351,Z7294,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R Z4483 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,(R Z5238 u107 107),Z1195,Z1195⟩,⟨Z2052,Z6007,Z2052,Z2052⟩,⟨Z3547,Z7572,Z3547,Z3547⟩⟩,⟨⟨Z646,(R Z4612 u107 107),Z646,Z646⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z5468 u106 106),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨Z2401,Z6850,Z2401,Z2401⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4139,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z875 26),(R Z4997 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u65 Z1704 65),(R Z5620 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,Z7074,Z2878,Z2878⟩⟩,⟨⟨Z292,Z4350,Z292,Z292⟩,⟨Z1074,(R (R Z5131 u100 100) u112 112),Z1074,Z1074⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5738 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3390,Z7340,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),(R Z4514 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5265,Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z6611,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3608,Z7637,Z3608,Z3608⟩⟩,⟨⟨Z682,(R Z4659 u112 112),Z682,Z682⟩,⟨Z1485,(R Z5495 u114 114),Z1485,Z1485⟩,⟨Z2507,Z6888,Z2507,Z2507⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4195,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R Z5037 u112 112),Z942,Z942⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5647,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u57 Z2945 57),Z7173,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4403,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z5157 u107 107),Z1105,Z1105⟩,⟨Z1974,(R (R Z5774 u106 106) u114 114),Z1974,Z1974⟩,⟨Z3449,Z7427,Z3449,Z3449⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4554 u106 106) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5300 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,Z6749,Z2206,Z2206⟩,⟨Z3651,Z7770,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),Z4711,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R Z5527 u100 100),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6918,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4227 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z981 28),Z5088,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5672 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z3207 126),Z7233,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4446 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5180 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5817 u112 112) u114 114),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3501,Z7496,Z3501,Z3501⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4575 u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u28 Z1346 28),(R (R Z5444 u100 100) u106 106),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2325,Z6795,Z2325,Z2325⟩,Z3710⟩,⟨⟨(R u71 Z751 71),(R Z4930 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1592 127),(R Z5556 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2719,Z6953,Z2719,Z2719⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4982 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5602 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2821 u114 114),Z7040,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z263,(R Z4331 u106 106),Z263,Z263⟩,⟨Z1041,(R Z5117 u106 106),Z1041,Z1041⟩,⟨Z1902,(R Z5702 u100 100),Z1902,Z1902⟩,⟨Z3357,Z7301,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4488 u100 100) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,Z5242,Z1203,Z1203⟩,⟨Z2072,Z6143,Z2072,Z2072⟩,⟨Z3566,Z7583,Z3566,Z3566⟩⟩,⟨⟨Z652,(R Z4627 u114 114),Z652,Z652⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R Z5474 u107 107) u112 112),(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,⟨Z2408,Z6858,Z2408,Z2408⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4150 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,(R Z5003 u107 107),Z887,Z887⟩,⟨Z1717,Z5627,Z1717,Z1717⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7089,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,(R Z4375 u100 100),Z296,Z296⟩,⟨Z1078,(R Z5135 u100 100),Z1078,Z1078⟩,⟨Z1954,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1954,Z1954⟩,⟨Z3415,Z7371,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,(R (R Z5271 u106 106) u114 114),Z1226,Z1226⟩,⟨(R u121 Z2126 121),Z6714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3613,Z7667,Z3613,Z3613⟩⟩,⟨⟨Z689,(R Z4674 u114 114),Z689,Z689⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5509 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z6893,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,Z5048,Z952,Z952⟩,⟨Z1767,(R (R Z5656 u100 100) u112 112),Z1767,Z1767⟩,⟨(R u121 Z2961 121),Z7185,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4410,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R Z5161 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5783 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3455,Z7455,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z522 76),(R Z4559 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),(R Z5421 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),Z6759,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3661,Z7798,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),Z4907,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5534,Z1574,Z1574⟩,⟨(R u116 Z2642 116),Z6925,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3861⟩⟩,⟨⟨⟨Z164,Z4235,Z164,Z164⟩,⟨Z997,(R Z5092 u106 106),Z997,Z997⟩,⟨(R Z1817 u107 107),(R (R Z5676 u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3317,Z7259,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),Z4451,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5210 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z5824 u114 114),Z2030,Z2030⟩,⟨Z3517,Z7506,Z3517,Z3517⟩⟩,⟨⟨Z605,(R Z4580 u106 106),Z605,Z605⟩,⟨Z1352,(R (R Z5448 u100 100) u114 114),Z1352,Z1352⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,Z3716⟩,⟨⟨(R Z779 u12 12),Z4955,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1598 127),(R Z5569 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2743 u54 54) u55 55),Z6966,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4987,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5610 u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u119 Z2859 119) 127),Z7047,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z269,Z4339,Z269,Z269⟩,⟨Z1048,(R Z5121 u114 114),Z1048,Z1048⟩,⟨Z1921,(R (R Z5711 u106 106) u114 114),Z1921,Z1921⟩,⟨Z3375,Z7320,Z3375,Z3375⟩⟩,⟨⟨Z387,(R Z4495 u100 100),Z387,Z387⟩,⟨Z1209,(R (R Z5248 u100 100) u106 106),Z1209,Z1209⟩,⟨(R Z2080 u112 112),Z6307,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3583,Z7605,Z3583,Z3583⟩⟩,⟨⟨Z657,Z4636,Z657,Z657⟩,⟨Z1458,(R Z5482 u114 114),Z1458,Z1458⟩,⟨(R u127 Z2441 127),Z6866,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4162 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z5015 u106 106) u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1726,(R Z5633 u112 112),Z1726,Z1726⟩,⟨(R u119 Z2914 119),Z7139,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4387 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1084,Z5145,Z1084,Z1084⟩,⟨Z1963,(R (R Z5762 u106 106) u114 114),Z1963,Z1963⟩,⟨Z3427,Z7383,Z3427,Z3427⟩⟩,⟨⟨(R u26 Z450 26),(R Z4531 u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1230,(R (R Z5278 u107 107) u112 112),Z1230,Z1230⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6723,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3627,Z7699,Z3627,Z3627⟩⟩,⟨⟨(R Z699 u94 94),(R Z4682 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1504 62),Z5516,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6898,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4208 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z5061 u100 100),Z969,Z969⟩,⟨Z1773,(R Z5660 u100 100),Z1773,Z1773⟩,⟨(R u57 Z3032 57),Z7199,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4430 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),Z5167,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3470,Z7469,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4563 u106 106) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5434 u107 107),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2310,Z6773,Z2310,Z2310⟩,⟨Z3675,Z7818,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z736 71),(R Z4911 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R Z5543 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2649 116),Z6933,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4243,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u116 Z1003 116),Z5097,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1831,(R Z5682 u100 100),Z1831,Z1831⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R Z4472 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5219,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2035,(R (R Z5838 u112 112) u114 114),Z2035,Z2035⟩,⟨Z3524,Z7533,Z3524,Z3524⟩⟩,⟨⟨Z621,(R (R Z4595 u107 107) u112 112),Z621,Z621⟩,⟨Z1379,(R Z5454 u106 106),Z1379,Z1379⟩,⟨(R Z2344 u125 125),Z6812,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3733⟩,⟨⟨(R u76 Z785 76),(R Z4960 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u28 Z1612 28),Z5578,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2755,Z6976,Z2755,Z2755⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R Z4969 u106 106),Z798,Z798⟩,⟨(R Z1630 u64 64),(R (R Z5591 u100 100) u112 112),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2770 u125 125),Z7010,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1015 116),(R Z5105 u106 106),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1871,(R (R Z5689 u100 100) u112 112),Z1871,Z1871⟩,⟨Z3331,Z7280,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4478 u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5235 u100 100),Z1184,Z1184⟩,⟨Z2044,(R Z5857 u114 114),Z2044,Z2044⟩,⟨Z3534,Z7547,Z3534,Z3534⟩⟩,⟨⟨Z631,(R Z4604 u107 107),Z631,Z631⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5465 u106 106),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u126 Z2384 126),Z6832,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z4994 u100 100),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5617 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7062,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z289,(R Z4346 u114 114),Z289,Z289⟩,⟨Z1070,(R (R Z5128 u100 100) u106 106),Z1070,Z1070⟩,⟨Z1931,(R Z5722 u107 107),Z1931,Z1931⟩,⟨Z3385,Z7334,Z3385,Z3385⟩⟩,⟨⟨Z410,(R Z4502 u100 100),Z410,Z410⟩,⟨Z1219,(R Z5253 u100 100),Z1219,Z1219⟩,⟨(R u57 Z2089 57),Z6507,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3595,Z7618,Z3595,Z3595⟩⟩,⟨⟨(R Z676 u46 46),(R Z4654 u112 112),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1471,(R Z5490 u112 112),Z1471,Z1471⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4176,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R Z5026 u107 107),Z938,Z938⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5640 u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u57 Z2942 57),Z7153,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4396 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1101 u54 54),(R Z5152 u106 106),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1971,(R (R Z5769 u106 106) u112 112),Z1971,Z1971⟩,⟨Z3445,Z7416,Z3445,Z3445⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4540,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1235,(R (R Z5292 u112 112) u114 114),Z1235,Z1235⟩,⟨Z2200,Z6741,Z2200,Z2200⟩,⟨Z3645,Z7713,Z3645,Z3645⟩⟩,⟨⟨Z705,Z4698,Z705,Z705⟩,⟨(R u62 Z1515 62),(R Z5524 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2629,Z6911,Z2629,Z2629⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4216 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z975 28),Z5068,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1788,(R (R Z5667 u100 100) u106 106),Z1788,Z1788⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7221,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5175 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5804 u107 107) u114 114),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3495,Z7490,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z583 76),(R Z4570 u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5439,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R Z2320 u46 46),Z6787,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),Z4918,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1586 127),(R Z5548 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6946,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4088 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4979 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5595 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2812 126),Z7022,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4327,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z5112,Z1027,Z1027⟩,⟨Z1897,(R (R Z5695 u100 100) u114 114),Z1897,Z1897⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z365 71),(R Z4484 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5239,Z1196,Z1196⟩,⟨Z2053,Z6031,Z2053,Z2053⟩,⟨Z3548,Z7573,Z3548,Z3548⟩⟩,⟨⟨Z647,(R Z4623 u112 112),Z647,Z647⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5469 u106 106),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2402,Z6851,Z2402,Z2402⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R Z4998 u100 100),Z877,Z877⟩,⟨Z1706,(R Z5621 u107 107),Z1706,Z1706⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z7075,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z293,Z4358,Z293,Z293⟩,⟨Z1075,(R (R Z5132 u100 100) u114 114),Z1075,Z1075⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5739 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3410,Z7347,Z3410,Z3410⟩⟩,⟨⟨(R u65 Z422 65),(R Z4516 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R (R Z5268 u106 106) u107 107),Z1223,Z1223⟩,⟨(R u57 Z2099 57),Z6635,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3609,Z7654,Z3609,Z3609⟩⟩,⟨⟨Z683,(R Z4660 u112 112),Z683,Z683⟩,⟨Z1487,(R Z5496 u114 114),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R Z5042 u114 114),Z943,Z943⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5653 u100 100) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 Z2946 57),Z7176,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4404,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,(R (R Z5158 u107 107) u112 112),Z1112,Z1112⟩,⟨Z1975,(R (R Z5775 u106 106) u114 114),Z1975,Z1975⟩,⟨Z3451,Z7428,Z3451,Z3451⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4555 u106 106) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1274 121),Z5304,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6756,Z2207,Z2207⟩,⟨Z3653,Z7771,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z714 7),Z4712,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1520 62),(R Z5528 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2637 u52 52),Z6919,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3840⟩⟩,⟨⟨⟨Z141,(R Z4228 u112 112),Z141,Z141⟩,⟨Z982,Z5089,Z982,Z982⟩,⟨(R Z1814 u100 100),(R (R (R Z5673 u100 100) u107 107) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7235,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4447 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5183,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5818 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3503,Z7498,Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4576 u106 106),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1347 28),(R (R Z5445 u100 100) u107 107),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2326,Z6798,Z2326,Z2326⟩,Z3712⟩,⟨⟨Z758,(R Z4931 u114 114),Z758,Z758⟩,⟨(R u127 Z1594 127),Z5563,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2738,Z6963,Z2738,Z2738⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4099 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4984 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5604,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7041,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z266,(R Z4332 u106 106),Z266,Z266⟩,⟨Z1044,(R Z5118 u107 107),Z1044,Z1044⟩,⟨Z1905,(R (R Z5708 u106 106) u107 107),Z1905,Z1905⟩,⟨Z3359,Z7302,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4490 u100 100) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,Z5243,Z1205,Z1205⟩,⟨(R (R Z2077 u100 100) u112 112),Z6247,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3568,Z7585,Z3568,Z3568⟩⟩,⟨⟨Z653,(R Z4628 u114 114),Z653,Z653⟩,⟨Z1447,(R (R Z5475 u107 107) u114 114),Z1447,Z1447⟩,⟨Z2412,Z6860,Z2412,Z2412⟩,Z3761⟩⟩,⟨⟨⟨Z35,(R Z4152 u106 106),Z35,Z35⟩,⟨(R Z911 u90 90),(R Z5006 u114 114),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1720,Z5628,Z1720,Z1720⟩,⟨(R u119 (R u116 Z2905 116) 119),Z7101,(R u119 (R u116 Z2905 116) 119),(R u119 (R u116 Z2905 116) 119)⟩⟩,⟨⟨Z297,(R Z4376 u100 100),Z297,Z297⟩,⟨Z1079,(R Z5138 u106 106),Z1079,Z1079⟩,⟨Z1959,(R (R Z5756 u106 106) u107 107),Z1959,Z1959⟩,⟨Z3422,Z7372,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R Z4527 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,(R Z5272 u106 106),Z1227,Z1227⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3615,Z7668,Z3615,Z3615⟩⟩,⟨⟨Z691,(R Z4675 u114 114),Z691,Z691⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5511 u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4205 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,Z5058,Z964,Z964⟩,⟨Z1768,(R (R Z5657 u100 100) u114 114),Z1768,Z1768⟩,⟨(R u121 Z2962 121),Z7190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4412,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5162 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R (R Z5789 u107 107) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z525 76),(R Z4560 u106 106),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1280 121),(R Z5425 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u44 44),Z6761,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3663,Z7800,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),Z4908,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1575 u63 63),(R Z5536 u114 114),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u116 Z2643 116),Z6926,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4236,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z999,(R Z5093 u107 107),Z999,Z999⟩,⟨Z1819,(R (R Z5677 u100 100) u107 107),Z1819,Z1819⟩,⟨Z3318,Z7260,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),Z4455,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5215 u112 112),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2031,(R Z5825 u114 114),Z2031,Z2031⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩,⟨⟨Z609,(R Z4591 u107 107),Z609,Z609⟩,⟨Z1358,(R Z5449 u100 100),Z1358,Z1358⟩,⟨Z2336,Z6807,Z2336,Z2336⟩,Z3718⟩,⟨⟨(R Z780 u12 12),(R Z4956 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1600,(R Z5572 u114 114),Z1600,Z1600⟩,⟨(R Z2744 u54 54),Z6968,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4988,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5611 u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7054,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z270,Z4340,Z270,Z270⟩,⟨Z1049,Z5122,Z1049,Z1049⟩,⟨Z1923,(R Z5712 u106 106),Z1923,Z1923⟩,⟨Z3376,Z7326,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z389 1),(R Z4498 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5249 u100 100) u107 107),Z1210,Z1210⟩,⟨(R (R Z2081 u100 100) u112 112),Z6327,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3585,Z7606,Z3585,Z3585⟩⟩,⟨⟨Z658,Z4640,Z658,Z658⟩,⟨Z1461,Z5484,Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z6869,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5016 u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1728,(R Z5634 u112 112),Z1728,Z1728⟩,⟨(R u116 Z2916 116),Z7145,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4388 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1087,(R (R Z5148 u106 106) u107 107),Z1087,Z1087⟩,⟨Z1965,(R Z5763 u106 106),Z1965,Z1965⟩,⟨Z3428,Z7385,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z459 26),(R Z4532 u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1231,(R (R Z5279 u107 107) u114 114),Z1231,Z1231⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6725,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩,⟨⟨(R Z701 u94 94),(R Z4683 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z5518,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6901,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,(R Z5063 u106 106),Z970,Z970⟩,⟨Z1776,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1776,Z1776⟩,⟨(R u57 Z3033 57),Z7207,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4431 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z5169,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5797 u107 107) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3471,Z7474,Z3471,Z3471⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4564 u106 106) u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u26 Z1296 26),Z5435,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2313,Z6774,Z2313,Z2313⟩,⟨Z3677,Z7820,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z739 71),(R Z4914 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),(R (R Z5544 u106 106) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u119 Z2652 119),Z6938,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4244,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1006 116),Z5098,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5683 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3322,Z7269,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4473 u100 100) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5222,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2036,(R (R Z5839 u112 112) u114 114),Z2036,Z2036⟩,⟨Z3527,Z7539,Z3527,Z3527⟩⟩,⟨⟨Z623,(R (R Z4596 u107 107) u112 112),Z623,Z623⟩,⟨Z1381,(R Z5458 u114 114),Z1381,Z1381⟩,⟨(R Z2345 u125 125),Z6813,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3735⟩,⟨⟨Z787,Z4961,Z787,Z787⟩,⟨Z1614,(R Z5587 u100 100),Z1614,Z1614⟩,⟨(R u119 Z2757 119),Z6977,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4074 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31966 ok31966)
