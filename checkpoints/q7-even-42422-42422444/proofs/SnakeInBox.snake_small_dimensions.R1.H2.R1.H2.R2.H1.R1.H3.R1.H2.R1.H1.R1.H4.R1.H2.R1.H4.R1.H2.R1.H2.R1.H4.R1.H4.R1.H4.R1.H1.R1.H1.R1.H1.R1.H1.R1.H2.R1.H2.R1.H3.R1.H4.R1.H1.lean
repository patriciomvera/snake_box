import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s34664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 7010456379322219577356) (lf 90117)) (node (lf 125905692565667) (lf 1116978477548650524) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874296258756) (lf 1008918479602712652) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 860233) (lf 1130522264061280282) (lf 860233) (lf 860233))) (node (node (lf 1206980094170578948) (lf 126455381057638) (lf 8560262109091584475156) (lf 1206980094170578948)) (node (lf 16040452263) (lf 123156845822036) (lf 16040452263) (lf 16040452263)) (node (lf 5436448841) (lf 8486529204579442917448) (lf 5436448841) (lf 5436448841)) (node (lf 2007219) (lf 134703463465030) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 918844280247222283) (lf 8560036937906308562980) (lf 1237015)) (node (lf 12953559227) (lf 1035940071326974004) (lf 12953559227) (lf 12953559227)) (node (lf 794715) (lf 1026943867054456918) (lf 794715) (lf 794715)) (node (lf 17249018049) (lf 972854491231649800) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846487) (lf 94568469659676) (lf 999910180299456586) (lf 2214846487)) (node (lf 112713432342723) (lf 1053942375477051446) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 134705073340424) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 1071947978161569800) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138823) (lf 3506553) (lf 7674611223571009454092) (lf 1138823)) (node (lf 1035927981061849222) (lf 128654404042804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 126456722931798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 1103473179177041956) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 136348502523956) (lf 882806692101259286) (lf 647199)) (node (lf 1387137825643986964) (lf 1053965469650600032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 112158642438220) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 1103490773510832196) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139157) (lf 1026932874287022156) (lf 828755801064947750) (lf 14564139157)) (node (lf 106115691405471) (lf 136347495612468) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1117018059967332442) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 720658405899026440) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 7379517370382741323804) (lf 8560181070686570725444) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1053942376819408950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1130525561656688652) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309887) (lf 936853181466918920) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 9060384779) (lf 7010456383720266088468) (lf 1409392645)) (node (lf 1342130966965346314) (lf 900822191598796858) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 130306155323589) (lf 1117021363334217834) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1103512761596231716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600842271574581133446) (lf 105565598990347) (lf 6272613645666841002010) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 100061598367796) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 9150639015030982262860) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 1130531063107223622) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 102814874558611) (lf 136348770959444) (lf 8560172046994641551398) (lf 102814874558611)) (node (lf 869299194305118368) (lf 128651317035060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332690018385) (lf 1117019159881777254) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 909811792090447880) (lf 3244303) (lf 3244303))) (node (node (lf 10805813393) (lf 105563585986588) (lf 8781623067663315697738) (lf 10805813393)) (node (lf 40136939708425) (lf 9150485882748046737466) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 1103512760522489876) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260747) (lf 936859778536783880) (lf 3260747) (lf 3260747)))) (node (node (node (lf 581639) (lf 1026906486276390940) (lf 7453250299084138692628) (lf 581639)) (node (lf 95119232770189) (lf 12886311038) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 109957203279944) (lf 6375989319) (lf 6375989319)) (node (lf 131407344681134) (lf 1130525563401519142) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403111059) (lf 12886040662) (lf 8560027928508030550048) (lf 10403111059)) (node (lf 34638576050203) (lf 128655746220084) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565960) (lf 1053965465221333076) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105595) (lf 1130531064717836382) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397525) (lf 1053965467167572064) (lf 882809992917844030) (lf 88521223397525)) (node (lf 13624729795) (lf 900819986669961270) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 134701583253512) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244315) (lf 765702099425329160) (lf 3244315) (lf 3244315))) (node (node (lf 3422904355) (lf 8412634117704157593628) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745161) (lf 1026922978078392378) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1103503964563554326) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3457393) (lf 6125057699778824273932) (lf 548871)) (node (lf 1026915284114751620) (lf 1026906485403975708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 1117004870659801164) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915977) (lf 1130534358689366042) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 11543863422) (lf 7674566193072293806102) (lf 95118293082253)) (node (lf 3959857203) (lf 11543756884) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 8634112164368642523208) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 138003608961118) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 109960223178824) (lf 936849888569327652) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 5772050484) (lf 12953559197) (lf 12953559197)) (node (lf 794709) (lf 1053967664244621398) (lf 794709) (lf 794709)) (node (lf 3187075) (lf 720657306387382280) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 1116987276057837596) (lf 1044949475108126800) (lf 4228112411)) (node (lf 112713432342661) (lf 1008906378532274230) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442787) (lf 134706147213320) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 909820588183601160) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3416479) (lf 972878683977744396) (lf 1204363)) (node (lf 2617548809) (lf 105565331488822) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 123158187999322) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 1130507971080994852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 900819990092513334) (lf 7969849206241004863510) (lf 1302673)) (node (lf 34638307581975) (lf 1117018063457157220) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 1026932871938129996) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 1130525565414785092) (lf 8523800663) (lf 8523800663))) (node (node (lf 972878685320429716) (lf 112158642372619) (lf 882806693175001126) (lf 972878685320429716)) (node (lf 105015911309471) (lf 128649974726708) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 126452293746778) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 101165136265224) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 8412535038512355262492) (lf 8560226106682844512324) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 105565599252538) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 1130485979774369812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 909834881834975240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 94568470110236) (lf 7305631310497920057364) (lf 4630683653)) (node (lf 102815948431523) (lf 1053944578929672250) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 918844281186779208) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449960527) (lf 138001058676774) (lf 7449960527) (lf 7449960527))) (node (node (lf 114359947894924) (lf 1026922976333217803) (lf 7305658335394219212826) (lf 114359947894924)) (node (lf 9076653869361651925158) (lf 900822184887795764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 123151745466452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956299961) (lf 1130522267282505802) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 837755303000948874) (lf 123151745466379) (lf 8191246172719034187814) (lf 837755303000948874)) (node (lf 1153027620231119008) (lf 837769592289312822) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332287299617) (lf 134700106678280) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 747685501624123400) (lf 3178773) (lf 3178773))) (node (node (lf 123705863938193) (lf 105563586281500) (lf 8781695132953935151192) (lf 123705863938193)) (node (lf 57730333745223) (lf 918836587021303866) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288199) (lf 1130493676490096662) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 972891874627551240) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899020805) (lf 109962706608200) (lf 1044936278552674324) (lf 4899020805)) (node (lf 103915460010125) (lf 1008916279237279816) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 109959619199048) (lf 14027448519) (lf 14027448519)) (node (lf 909417) (lf 1130534359494672422) (lf 909417) (lf 909417))) (node (node (lf 14161240211) (lf 125357211574372) (lf 8560036935707285307424) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 109956800512052) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904298930377) (lf 125352782102612) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 666609712007053320) (lf 2105581) (lf 2105581))) (node (node (lf 103914386186389) (lf 123153758814219) (lf 891820490707484740) (lf 103914386186389)) (node (lf 15235375299) (lf 8633977046484216512566) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 134702925594632) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 936838887815544840) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 85767679016988) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 918844288031883336) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032807) (lf 1130534358420930582) (lf 8121032807) (lf 8121032807)) (node (lf 3391845) (lf 7231790286609372577804) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 7305658327697637818380) (lf 548883)) (node (lf 3691307043) (lf 102266124582964) (lf 3691307043) (lf 3691307043)) (node (lf 99740291179273090748661770) (lf 123158187999316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 1130507970812559392) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093893) (lf 109955995041799) (lf 8191093041535610290198) (lf 112710479093893)) (node (lf 12550856883) (lf 126455380754518) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 1117002667207360584) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 138004682702958) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 1026930675532202056) (lf 7453367401470543560740) (lf 10805764245)) (node (lf 69823216705567) (lf 126450682986548) (lf 69823216705567) (lf 69823216705567)) (node (lf 696349) (lf 126452293746774) (lf 696349) (lf 696349)) (node (lf 3252619) (lf 882786895388639240) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 900805692213329948) (lf 1071984267011932264) (lf 6375858207)) (node (lf 918844288368394372) (lf 1026920777310224438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1603336999258325028) (lf 1130491476795719692) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 111063023042568) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7453367388276404027404) (lf 1597587)) (node (lf 7046750217) (lf 100067101556790) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 136352327729242) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 1103492970386636836) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 8191246163922941165590) (lf 1433739)) (node (lf 11437512780695877238806) (lf 126455380951142) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385237) (lf 8412724216084984234060) (lf 5973385237) (lf 5973385237)) (node (lf 7986667575) (lf 1130514570432561222) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 123154362794068) (lf 972878685722574886) (lf 1269787)) (node (lf 864796144299262110) (lf 1117015860944044084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15034212558) (lf 9150612004428334268512) (lf 15034212558) (lf 15034212558)) (node (lf 3178765) (lf 936831191234035720) (lf 3178765) (lf 3178765))) (node (node (lf 158336117121054) (lf 837755298235498524) (lf 8781560015069509140550) (lf 158336117121054)) (node (lf 8486430125394151096454) (lf 1116998273187381306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616103) (lf 1103473178103300116) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 1044942872669356040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 105563585478667) (lf 8191093040436098662420) (lf 13221601413)) (node (lf 129204361715875) (lf 12886310996) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695823) (lf 918844283602698312) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1103490771497566246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 109964048785480) (lf 936849887898239002) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 109964048269364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 8456421460) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 1103509466014089296) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236557) (lf 136348502523990) (lf 7969930279830390702118) (lf 18143888236557)) (node (lf 5033730115) (lf 918839889314283574) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 134700509380616) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 882793492458504200) (lf 3162391) (lf 3162391))) (node (node (lf 8265006124671624773776) (lf 8265042150715703230492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874309) (lf 1035930175722405946) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 138001058545686) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 1044953867785797640) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 11543830614) (lf 8191237155624174780436) (lf 221195)) (node (lf 1062944631225090188) (lf 112161729445964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 1053952271081750600) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 1130512369530224682) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 128655746457706) (lf 999900283084193824) (lf 46732801187861)) (node (lf 105015911276715) (lf 1026930672914726964) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007624) (lf 1117021358502264916) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 738667307118723080) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 125352782102539) (lf 1044942878038360132) (lf 103914386137229)) (node (lf 55531042021443) (lf 918834385582129206) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 134703462531080) (lf 7181492323) (lf 7181492323)) (node (lf 3326241) (lf 101166210138120) (lf 3326241) (lf 3326241))) (node (node (lf 12013887651) (lf 1035913683047972892) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906183) (lf 1026930679088971848) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 1130496975293464602) (lf 7047274569) (lf 7047274569)) (node (lf 3408231) (lf 7969660049559096819724) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 8560036924712169029644) (lf 1138821)) (node (lf 127005875298467) (lf 11543412788) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 136352327729236) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1130517866417356832) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 6040223755) (lf 7305658333195195957270) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 125355869110362) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1026932871938080844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040053) (lf 1130522266477199422) (lf 2040053) (lf 2040053))) (node (node (lf 14563942551) (lf 112155823800331) (lf 8560181053094384680996) (lf 14563942551)) (node (lf 1432213954964668446) (lf 6040502324) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 69825498701915) (lf 1053965465221333082) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 972858889278226440) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 1026906483658752028) (lf 8191246185913173721150) (lf 14966595743)) (node (lf 1026932878649892996) (lf 8634103147273783115830) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 125909316706469) (lf 1130507969470382092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 127555697704968) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 6124994653782087483412) (lf 872488965)) (node (lf 860169) (lf 1053942379906416694) (lf 860169) (lf 860169)) (node (lf 130306155323595) (lf 1053965470992777312) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 1103500666968145956) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 1053942377423388726) (lf 8781623039076013375510) (lf 1695879)) (node (lf 101717107859607) (lf 105565330522164) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 9150611993433217990732) (lf 48934106587207) (lf 48934106587207)) (node (lf 136356019617974) (lf 1130522267014070342) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 85231410240267290920763402) (lf 126452897726548) (lf 7305793449980110340134) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 125352782102580) (lf 106115691389089) (lf 106115691389089)) (node (lf 123160269275294) (lf 9150621013826612281444) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293453) (lf 720660604922314760) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954589) (lf 900825489059938332) (lf 8560262136579375169606) (lf 123705863954589)) (node (lf 1646665) (lf 900822186095870010) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1130514567077117972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457353) (lf 972886377069330440) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 85770967351324) (lf 7674593213570546450452) (lf 1105927)) (node (lf 8633859947400709554314) (lf 125357211877476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1026930672914825288) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 1103496269055787046) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 12886007892) (lf 7969885237237047148570) (lf 10134659219)) (node (lf 16711688377) (lf 12885639220) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 128649974726740) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 1103503968992739416) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888187405) (lf 136347495645195) (lf 8781623047872106397734) (lf 18143888187405)) (node (lf 13356277955) (lf 1026926280371372086) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 134701180551176) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 972865486348091400) (lf 3293463) (lf 3293463))) (node (node (lf 3422855203) (lf 900805695837372444) (lf 3422855203) (lf 3422855203)) (node (lf 57729259970569) (lf 1053944574500356154) (lf 57729259970569) (lf 57729259970569)) (node (lf 8781695141208057757862) (lf 1130512368188047382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490135) (lf 5534689831825006821388) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1269899) (lf 123156846141536) (lf 8191246162823429537812) (lf 1269899)) (node (lf 11745452199) (lf 1117004869317623884) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8486511190180933402696) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 1130531061228175402) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981059645083369476) (lf 12886007934) (lf 828753601907441700) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 109959619084340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 126450683035734) (lf 52232909905995) (lf 52232909905995)) (node (lf 1720444884563640382) (lf 882782497342062600) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 846763051944411276) (lf 128651921178730) (lf 972886383511928902) (lf 846763051944411276)) (node (lf 55531042086981) (lf 100061330178102) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 134704133701640) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 936839987327189000) (lf 3162411) (lf 3162411))) (node (node (lf 3557072931) (lf 85767947468828) (lf 3557072931) (lf 3557072931)) (node (lf 128107668971721) (lf 109964048711752) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738633) (lf 1103490770692259866) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 5682272791614206427148) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 6272613637970259607564) (lf 155653)) (node (lf 125905692565637) (lf 85770363420700) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766045382) (lf 1026932878112227404) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8121032777) (lf 1130525562596212762) (lf 8121032777) (lf 8121032777))) (node (node (lf 9887797112474035109892) (lf 128654404313194) (lf 8560289130689348747284) (lf 9887797112474035109892)) (node (lf 16040583343) (lf 125355869110356) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 8634103157169387765832) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 138001998348358) (lf 2056439) (lf 2056439))) (node (node (lf 10256632915856606773254) (lf 109956800512007) (lf 828755800930730020) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 1053954470104891444) (lf 12685107373) (lf 12685107373)) (node (lf 745557) (lf 1035951066443415638) (lf 745557) (lf 745557)) (node (lf 17248821441) (lf 999876089398525960) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228128799) (lf 94568469676060) (lf 1044946176573243466) (lf 4228128799)) (node (lf 125907571876035) (lf 1116992771199762486) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 138003608223752) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 101166478606344) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3539321) (lf 882806691430170636) (lf 1204359)) (node (lf 1035927981531652230) (lf 136350985551924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576194228362) (lf 128655746220118) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1630363545428901930) (lf 1130494776941264932) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1216014782356865030) (lf 105565331185718) (lf 891813891356016662) (lf 1216014782356865030)) (node (lf 169328347742228) (lf 1117015864433901664) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107603027) (lf 1035940071327055948) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1130512371275055172) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139169) (lf 1026932871938015243) (lf 7305676356389798494246) (lf 14564139169)) (node (lf 106115691372719) (lf 8456421428) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451359) (lf 125352782102618) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 738672804676943880) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 819740899725983772) (lf 8781541999571487998020) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 900825491073204282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1103512759985618956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 972881979022753800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 9060401163) (lf 7305604288900155785236) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 918836590108311610) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 128655746383978) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 102260219002891) (lf 7010483408616565243930) (lf 10805715085)) (node (lf 135802505322663) (lf 1053942375476805684) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1053954471447314508) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307046488) (lf 1103512763877933126) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6862900449933387776138) (lf 9060728916) (lf 7453376409769309945894) (lf 6862900449933387776138)) (node (lf 1153027620231151800) (lf 7379535399074901999670) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018337) (lf 1117021358905032810) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260687) (lf 936833390257324040) (lf 3260687) (lf 3260687))) (node (node (lf 12953329821) (lf 1026926278626541596) (lf 8560262142076933308496) (lf 12953329821)) (node (lf 48933703852103) (lf 900822188511789114) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726957799) (lf 1130534358286712852) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293515) (lf 972888576092618760) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 85770362912779) (lf 882806691967041556) (lf 1237127)) (node (lf 130303739125925) (lf 109962706190408) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 1008916274136924232) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 1103509463195516966) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 12885639175) (lf 828753601639006240) (lf 12013723795)) (node (lf 1414164371814629418) (lf 136352327729204) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900403601495457864) (lf 1117015860944044116) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056429) (lf 1130534363252768862) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397517) (lf 1117015861950873696) (lf 891817192172601406) (lf 88521223397517)) (node (lf 14161600707) (lf 900819987072614454) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564909216) (lf 138000118136840) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277083) (lf 101166075904008) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 8486421093999130017820) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877768) (lf 8634112156672061128762) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274597) (lf 1130525562327777302) (lf 7047274597) (lf 7047274597)) (node (lf 3342687) (lf 6272559594774731063308) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 7453223273088327909388) (lf 155659)) (node (lf 125355399856260) (lf 9150638988642703196188) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 112163071967308) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 1130493677161185312) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479126669) (lf 100064618266676) (lf 6125057705276382412822) (lf 112710479126669)) (node (lf 3557187619) (lf 11543461974) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573321) (lf 1035937873914544200) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056419) (lf 134705745166440) (lf 2056419) (lf 2056419))) (node (node (lf 12282159251) (lf 1008916276754251848) (lf 972878685588357156) (lf 12282159251)) (node (lf 12684992669) (lf 6040485940) (lf 12684992669) (lf 12684992669)) (node (lf 794701) (lf 1117018059967332438) (lf 794701) (lf 794701)) (node (lf 3195139) (lf 738671705165299720) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 94568470003740) (lf 999917876880851032) (lf 6375596059)) (node (lf 125907571875973) (lf 1053942375477067830) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 138004682096648) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 936842186350477320) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3359103) (lf 999900281742016524) (lf 1335435)) (node (lf 7046750245) (lf 900819992575541302) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921925) (lf 125357211287642) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498250) (lf 1103489671851704356) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433745) (lf 900819985864507403) (lf 7674728322658879438870) (lf 1433745)) (node (lf 65424633159703) (lf 125355869323364) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161559698) (lf 1035940071327088716) (lf 14161559698) (lf 14161559698)) (node (lf 8523800631) (lf 1103509465208782916) (lf 8523800631) (lf 8523800631))) (node (node (lf 118759605059732) (lf 9060401236) (lf 891813892429758502) (lf 118759605059732)) (node (lf 7084410014100092207262) (lf 136347495645236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105785658228184424664121374) (lf 1117021358502264922) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227913) (lf 882787994900283400) (lf 3227913) (lf 3227913))) (node (node (lf 158331889238044) (lf 8633895967397272535068) (lf 8781587035567761784900) (lf 158331889238044)) (node (lf 127007083520195) (lf 1008911882130292794) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041038983332) (lf 1130488178797658132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227973) (lf 936856480001851400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 819740897712504839) (lf 6125057704176870785044) (lf 4630814725)) (node (lf 129204227498147) (lf 102266125140026) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697804) (lf 8265060189303468556360) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735143) (lf 1130507971215212582) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 1026922978950807610) (lf 7453250302382673575962) (lf 1204243)) (node (lf 9076653869361651925142) (lf 102260219002932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 125351037157460) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 1130525565817438282) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 837756402512576650) (lf 125353386082390) (lf 8560181054193896308774) (lf 837756402512576650)) (node (lf 1153027620096901280) (lf 8412553067204515938358) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123710025179345) (lf 137998641561608) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195157) (lf 765699900402040840) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454621) (lf 7527172387765978988572) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 102260621869114) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805324288167) (lf 1103473178237517846) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 999913472794427400) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989884648439812) (lf 11543412743) (lf 7305766418486741418004) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 1026930677746794568) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1008916274136957000) (lf 14966989007) (lf 14966989007)) (node (lf 909393) (lf 138001058709546) (lf 909393) (lf 909393))) (node (node (lf 7748434236364146507923) (lf 125357211287563) (lf 7453250305681208459296) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 109956934729780) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 1053968763756265556) (lf 15101272265) (lf 15101272265)) (node (lf 2105533) (lf 675616911396012040) (lf 2105533) (lf 2105533))) (node (node (lf 103914386186381) (lf 1053967664244621323) (lf 936856486981271620) (lf 103914386186381)) (node (lf 8338874188302428700867) (lf 9150485880549023481910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 138001460477960) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 972867685371379720) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 85767947452444) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 109964048367688) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 1130491477735243802) (lf 7047274569) (lf 7047274569)) (node (lf 3424613) (lf 7305577262904345001996) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3506547) (lf 7453232280287582666764) (lf 548899)) (node (lf 6912663591) (lf 12886310964) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385855918090) (lf 125357211287636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117020816129425608) (lf 1130511269347491872) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835717) (lf 109960223064116) (lf 8560027923010472411158) (lf 112711552835717)) (node (lf 12282388643) (lf 136350985551958) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 112155958083660) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763))) (node (node (lf 12416376981) (lf 1035937874518523976) (lf 8560172045895129923620) (lf 12416376981)) (node (lf 69823216672799) (lf 128649974677556) (lf 69823216672799) (lf 69823216672799)) (node (lf 630813) (lf 1117021358502264918) (lf 630813) (lf 630813)) (node (lf 3285391) (lf 891794094777597960) (lf 3285391) (lf 3285391))) (node (node (lf 10805829787) (lf 918820090991247388) (lf 7305793463174249873470) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 1053942375477100598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 1103473177566429196) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359035) (lf 114361557975048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3473791) (lf 8560172032700990390284) (lf 1597603)) (node (lf 303113) (lf 100067101589558) (lf 303113) (lf 303113)) (node (lf 44535388872717) (lf 12885934170) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 1130514568150859812) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695883) (lf 1026920777309929483) (lf 8781541974282720559126) (lf 1695883)) (node (lf 101717107957927) (lf 1117021361992040554) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 8634085144969901506636) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1103496271203270726) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 123151745449995) (lf 999900283486847014) (lf 50031738724379)) (node (lf 864796144030826654) (lf 123153758814260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 1026943868799320160) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195149) (lf 972859988789870600) (lf 3195149) (lf 3195149))) (node (node (lf 158336117121052) (lf 837755298638151708) (lf 7969930297422576746566) (lf 158336117121052)) (node (lf 1035937878814244998) (lf 105565599547450) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 1130494775867523092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 1071964470836232200) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 900805692213133319) (lf 828753600833699860) (lf 11074183301)) (node (lf 129205167055019) (lf 12886310998) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 109956934828104) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 1130512369261789222) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570207763) (lf 112163072041036) (lf 999900282681540634) (lf 5570207763)) (node (lf 12953526455) (lf 112163071557684) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 123151745499220) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 1130531063778312272) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214830107) (lf 9060728918) (lf 8560226090190170095654) (lf 2214830107)) (node (lf 5033746499) (lf 105565330767926) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 137999044263944) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 891800691847462920) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 8412616103305648078876) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1053944574500323386) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 1130507970141470742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 1071975465952673800) (lf 3359063) (lf 3359063)))) (node (node (node (lf 352267) (lf 11543461895) (lf 7453376399873705295892) (lf 352267)) (node (lf 1062952877763674252) (lf 1008918478260535372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040714443) (lf 1117002666804461640) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 1130514568553513002) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 128655746220043) (lf 7969876233336327274528) (lf 46732801122309)) (node (lf 105015911276699) (lf 1035937872303685684) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087627) (lf 128651317035092) (lf 6376087627) (lf 6376087627)) (node (lf 1153058959936815292) (lf 747674506507681800) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 720662262378037388) (lf 1053968765970890854) (lf 1071964475802632260) (lf 720662262378037388)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 138001997414408) (lf 6913024035) (lf 6913024035)) (node (lf 3211559) (lf 882796790993436680) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 1053928081825890332) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 1035937878343729224) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032805) (lf 138001058578458) (lf 8121032805) (lf 8121032805)) (node (lf 3424615) (lf 8191020978444014092300) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 7231889365801174908940) (lf 1204357)) (node (lf 127005875364007) (lf 11543461940) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 12885934164) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801067) (lf 1130525562998865952) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7527046280383705464964) (lf 123154362794036) (lf 7674593214670058078230) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 128654404042842) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322190992) (lf 1035940071327039564) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 14564139159) (lf 112159514853452) (lf 7969930278730879074340) (lf 14564139159)) (node (lf 11732696719070832541726) (lf 123151745466420) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701911) (lf 1117015860944044122) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 999880487445102600) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 1053928081825628188) (lf 8191327250706466537534) (lf 10671579287)) (node (lf 1630279) (lf 1026920779055136822) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1130511268005314572) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162431) (lf 130854232637448) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 102263641554955) (lf 7305586274501646270484) (lf 1409359877)) (node (lf 1400875) (lf 1116992774689718326) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1053967670016032868) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1103503965503078436) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 1053942375476805643) (lf 8560289131788860375062) (lf 1433759)) (node (lf 135802102669479) (lf 900819985864507444) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 1026932873683042380) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 1103503967784779846) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 126450682986507) (lf 7674728331454972461094) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 1053968763756265524) (lf 141300197744825) (lf 141300197744825)) (node (lf 14966964382) (lf 1035953267077333092) (lf 14966964382) (lf 14966964382)) (node (lf 3326221) (lf 101165404733448) (lf 3326221) (lf 3326221))) (node (node (lf 12953329823) (lf 918839887569453084) (lf 8781623065464292442182) (lf 12953329823)) (node (lf 44535120453701) (lf 8265042167208377647162) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 1103503964429336596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 999907975236206600) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 85770967367708) (lf 7969741118750436147220) (lf 73735)) (node (lf 8633913991695816810634) (lf 126456723505254) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1053952271081701448) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877774) (lf 1130517866820010022) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403094675) (lf 12885590027) (lf 8781623041275036631066) (lf 10403094675)) (node (lf 136352328261814) (lf 123158187999284) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 136347495645268) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854496202495295672) (lf 1103509466550960216) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2214830101) (lf 1026943869403299936) (lf 8560289140584953397286) (lf 2214830101)) (node (lf 13624713411) (lf 1053947878135644214) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441441) (lf 137999715434504) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326231) (lf 999887084514967560) (lf 3326231) (lf 3326231))) (node (node (lf 6644080675) (lf 918820091528314908) (lf 6644080675) (lf 6644080675)) (node (lf 57730333810761) (lf 1116994970223067194) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076843046387410583718) (lf 1130514567211335702) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277145) (lf 5682263784414951669772) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1400971) (lf 123156846174304) (lf 8560181044298291658772) (lf 1400971)) (node (lf 12819226795) (lf 112161729790028) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 8634085142770878251080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 1130534359763107882) (lf 2023669) (lf 2023669))) (node (node (lf 10537312403) (lf 12885934091) (lf 7305658340891777351716) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 112155823800372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 128649974726742) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720444884563509310) (lf 891789696731021320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 846764701413179532) (lf 136348502573176) (lf 999907981276201030) (lf 846764701413179532)) (node (lf 97926090784102505085681668) (lf 100061598613558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 138002668584968) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 972868784883023880) (lf 3195179) (lf 3195179))) (node (node (lf 6778298403) (lf 1008892084881145884) (lf 6778298403) (lf 6778298403)) (node (lf 8560262142083443769540) (lf 112163071623244) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032805) (lf 1130512368456482842) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 6124994649384040972300) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 7010483400919983849484) (lf 286725)) (node (lf 94569074278532) (lf 8634103132980131954716) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766045380) (lf 1035940077366984780) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835916005) (lf 1103509462390210586) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1207006482449645572) (lf 136350985674872) (lf 5903651740395191353366) (lf 1207006482449645572)) (node (lf 1466419) (lf 128654404042836) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 9150611991234194735176) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 109960223162440) (lf 891813892295540772) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 1117004865827602484) (lf 12685107357) (lf 12685107357)) (node (lf 745549) (lf 1117015860944044118) (lf 745549) (lf 745549)) (node (lf 141303889002688) (lf 1044912086343319560) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375612447) (lf 94568469708828) (lf 972891881070067792) (lf 6375612447)) (node (lf 125907840311491) (lf 100064014532662) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 134705744510984) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 882798990016725000) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3187075) (lf 891813890684928012) (lf 1335431)) (node (lf 8486322024707295297670) (lf 11543756852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 136352327729238) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1630361895557480490) (lf 1130496975964553252) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 105565330522123) (lf 999900282413105174) (lf 1187979)) (node (lf 1499191) (lf 123156846067808) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 112158642454604) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1103496271069052996) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165808402580) (lf 1053954470104891403) (lf 8781415882289246978086) (lf 101165808402580)) (node (lf 106115691372703) (lf 123151745499188) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 1053968763756265562) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 747680004065902600) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 819740899860201500) (lf 8560199085085080240196) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 105565599203386) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1130534357749841932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 999903577189629960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 6272613642368306118676) (lf 4630618117)) (node (lf 102816082665643) (lf 102266124795962) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 136352327778424) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 1130496976098770982) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 102260621656075) (lf 7305649328194964455450) (lf 14026940557)) (node (lf 135802505322647) (lf 100064014286900) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1117004866230616140) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956300009) (lf 1130534361642156102) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 711654513434574986) (lf 9060434006) (lf 7674737338654227218470) (lf 711654513434574986)) (node (lf 9445602264933595545760) (lf 837769591886659638) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332689952801) (lf 134699569741832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293455) (lf 972862187813158920) (lf 3293455) (lf 3293455))) (node (node (lf 15100813469) (lf 1035933477881298972) (lf 8781623070961850581072) (lf 15100813469)) (node (lf 57729796874311) (lf 918836584202731578) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 1130488178931875862) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 999910174259494920) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 100067101958198) (lf 891813891221798932) (lf 1368199)) (node (lf 103915460059277) (lf 109962706206792) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 1053952271081717832) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1130531060959739942) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161207443) (lf 12885639179) (lf 7231871362397781671968) (lf 14161207443)) (node (lf 1414164371814629402) (lf 12885934132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449987498056) (lf 123153758814292) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056381) (lf 1103512766159634536) (lf 2056381) (lf 2056381))) (node (node (lf 103914654638235) (lf 1117015862219309152) (lf 972881985465417790) (lf 103914654638235)) (node (lf 15235342531) (lf 8412616117599299239990) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564843680) (lf 16443179016) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293467) (lf 891802890870751240) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 8633995046589074866204) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485861384) (lf 9150639005135377612858) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755045) (lf 1103509462121775126) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 828753600296828940) (lf 548875)) (node (lf 125355869642884) (lf 1053928083168247836) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 12885606484) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117020816129425608) (lf 1130494776672829472) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552868493) (lf 12886007860) (lf 828752501456273430) (lf 112711552868493)) (node (lf 3557187603) (lf 123156845822038) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 9150639012831959007304) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 138004280049768) (lf 2056403) (lf 2056403))) (node (node (lf 12282224791) (lf 1026930675263766600) (lf 1044936279626416164) (lf 12282224791)) (node (lf 1564735) (lf 123151745450036) (lf 1564735) (lf 1564735)) (node (lf 794653) (lf 125352782102614) (lf 794653) (lf 794653)) (node (lf 3219847) (lf 747678904554258440) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 819740897712701468) (lf 1044953873154637912) (lf 4228112407)) (node (lf 125907840311429) (lf 100064014549046) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 1103463281961631756) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408183) (lf 107764488110088) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1044936278015803404) (lf 1597579)) (node (lf 319497) (lf 918834391085056054) (lf 319497) (lf 319497)) (node (lf 5436448843) (lf 126456722931802) (lf 5436448843) (lf 5436448843)) (node (lf 9224444023324234498218) (lf 1103490771363348516) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695889) (lf 100064618528822) (lf 8191237156723686408214) (lf 1695889)) (node (lf 11437512784544503578662) (lf 1053968768185483366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933445) (lf 1117004865827717196) (lf 5704933445) (lf 5704933445)) (node (lf 7986798679) (lf 1130531062973005892) (lf 7986798679) (lf 7986798679))) (node (node (lf 118759605141654) (lf 9060434004) (lf 909828290939273254) (lf 118759605141654)) (node (lf 864796144299327662) (lf 8456454196) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 105785658228184424395685918) (lf 128651317035098) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260681) (lf 891795194289242120) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455674396) (lf 7379535384781250838556) (lf 8191327254005001420868) (lf 1297089471455674396)) (node (lf 127007486189767) (lf 1026926280639807546) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1130491477332590612) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 972885277557686280) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 819740903148535836) (lf 7305649324896429572116) (lf 10000375941)) (node (lf 129205167038635) (lf 109964049088584) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062962225558880396) (lf 8633995070778330677320) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735119) (lf 1103489671985922086) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 1053944576446644282) (lf 882806692369694746) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 102260353220660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 128649974693972) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 1130534361910591562) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 126452897726550) (lf 8781541983078813581350) (lf 1286173)) (node (lf 1597507) (lf 8633913996089433210934) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 134700240912392) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227925) (lf 101165807435784) (lf 3227925) (lf 3227925))) (node (node (lf 15101075617) (lf 900805693018800156) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 1053944574500307002) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608413863) (lf 1130494776001740822) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 1044949469739221000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 11543412747) (lf 7305793440084505690132) (lf 1138699)) (node (lf 846771849111306380) (lf 1117002670294368328) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730831) (lf 1026930672914874440) (lf 16040730831) (lf 16040730831)) (node (lf 860241) (lf 1130507971483648042) (lf 860241) (lf 860241))) (node (node (lf 1220629) (lf 126456723202150) (lf 882806692772347936) (lf 1220629)) (node (lf 105016045559963) (lf 109957203165236) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 1117019159478976596) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 693631310173929480) (lf 2007277) (lf 2007277))) (node (node (lf 88521223348365) (lf 1117018060974129252) (lf 972885284000301124) (lf 88521223348365)) (node (lf 1613893) (lf 900819989488533558) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 134703328296968) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 1044925280483049480) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1008892084881096732) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 109964048384072) (lf 119311039013063) (lf 119311039013063)) (node (lf 860263) (lf 1130493676758532122) (lf 860263) (lf 860263)) (node (lf 3457381) (lf 7453151215494289850380) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7969741114352389636108) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 109962706092084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 126456722931796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093896) (lf 1130512368859136032) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552966797) (lf 5637570571) (lf 828753600967917590) (lf 112711552966797)) (node (lf 12282388627) (lf 11543756886) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 112156226519116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1728691) (lf 1130514569895690302) (lf 1728691) (lf 1728691))) (node (node (lf 14563860629) (lf 1117002667811340360) (lf 7674737337554715590692) (lf 14563860629)) (node (lf 1432179320012849182) (lf 136347495596084) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1826911) (lf 136347898544214) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 909808493555515400) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 85767544537116) (lf 7969876249829001691198) (lf 10805829783)) (node (lf 1026930679425286276) (lf 100064014581814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 1130494775330652172) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 118759604551688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 8781623033578455236620) (lf 7158066364012550996100)) (node (lf 860197) (lf 1008906383632629814) (lf 860197) (lf 860197)) (node (lf 5167947789) (lf 1026943873228505184) (lf 5167947789) (lf 5167947789)) (node (lf 15906726117) (lf 1103496268921569316) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 8560226081394077073430) (lf 1302663)) (node (lf 105015777091751) (lf 128654404206698) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 9150593979034708475980) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 1130517868967493702) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 125353386082388) (lf 1044936279760633894) (lf 50031738740763)) (node (lf 860289795624386718) (lf 1053967664244621364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15034212510) (lf 9150639026026098540640) (lf 15034212510) (lf 15034212510)) (node (lf 3244301) (lf 999881586956746760) (lf 3244301) (lf 3244301))) (node (node (lf 10805829789) (lf 8412553052910864777244) (lf 8560226107782356140102) (lf 10805829789)) (node (lf 1035941177416278150) (lf 7527172404258653405242) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029808365639) (lf 1130496974890811412) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 909835981346619400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 7231871355800711905300) (lf 13221666949)) (node (lf 129205167022243) (lf 12886311002) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 109957203263560) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538450182222) (lf 1103492970520854566) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1812127763) (lf 112163071557643) (lf 1044936278955327514) (lf 1812127763)) (node (lf 136902151184567) (lf 12885590068) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 125351037190228) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 1103512764549021776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944730714125) (lf 8456421387) (lf 8191327237512327004198) (lf 15944730714125)) (node (lf 5570617411) (lf 105565330784310) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490593) (lf 134700912082952) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227927) (lf 909815090625380360) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 8486403079600620503068) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 1008908577555562554) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394310) (lf 1130511268676403222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 1044957166320730120) (lf 3408215) (lf 3408215)))) (node (node (node (lf 614411) (lf 11543461899) (lf 7674737328758622568468) (lf 614411)) (node (lf 8707709974640019669132) (lf 1026932876770050124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 109959619231816) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 1130517867088445482) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 136352327852152) (lf 8560172043696106668064) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 1053952271081603124) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087579) (lf 136347898544212) (lf 6376087579) (lf 6376087579)) (node (lf 69826438225983) (lf 765688905285599240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846764701413228692) (lf 1117019160754192486) (lf 909835988728627270) (lf 846764701413228692)) (node (lf 55530505183301) (lf 8633995060882726027318) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459523) (lf 134703730999304) (lf 7181459523) (lf 7181459523)) (node (lf 3260711) (lf 891803990382395400) (lf 3260711) (lf 3260711))) (node (node (lf 8338730055520019054755) (lf 1116978477548601372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 1053952276853243976) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258185) (lf 1130507970409906202) (lf 7047258185) (lf 7047258185)) (node (lf 3457383) (lf 8559955859918876213260) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7305676342096147333132) (lf 1335429)) (node (lf 819750800901554310) (lf 123156845822004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 123158187999318) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 1103509462792863776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 128651921014836) (lf 7969741119849947774998) (lf 7527046286980775231620)) (node (lf 169328347856932) (lf 136350985551962) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322158224) (lf 1053954470104957004) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 1130531062570352702) (lf 2023543) (lf 2023543))) (node (node (lf 12416458901) (lf 112159246434380) (lf 8191327236412815376420) (lf 12416458901)) (node (lf 106115691405495) (lf 126450683002932) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690001951) (lf 123153758814298) (lf 53332690001951) (lf 53332690001951)) (node (lf 3449251) (lf 1044916484389896200) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 85770363109404) (lf 7674737355146901635140) (lf 12819095707)) (node (lf 47834058006599) (lf 1035927978309894198) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132901) (lf 1130512367516958732) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244351) (lf 882809985133166600) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 12886007819) (lf 6125012668180596998164) (lf 2483101701)) (node (lf 1342104577679573002) (lf 100067101884470) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 112713566560397) (lf 1117018064799334500) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1130525563267301412) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 1053942377691824182) (lf 8781695096670051434518) (lf 1695903)) (node (lf 105015642841255) (lf 100061195714612) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 8634112166567665778764) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264484952) (lf 1130525565549002822) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85232590957989897410068490) (lf 128649974677515) (lf 7969876236634862157862) (lf 85232590957989897410068490)) (node (lf 106115557171361) (lf 126452293746740) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 1053967665586847844) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 882790193923571720) (lf 3162383) (lf 3162383))) (node (node (lf 15100813471) (lf 105563585937436) (lf 8560289158177139441734) (lf 15100813471)) (node (lf 48933166964805) (lf 8412616119798322495546) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118569510) (lf 1103509461987557396) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195211) (lf 1044943972181000200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 8191102047635353419796) (lf 188423)) (node (lf 8633913990596238000266) (lf 128655746760810) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 1117002666804412488) (lf 6375989323) (lf 6375989323)) (node (lf 131407344877742) (lf 1103500667102363686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 12886007894) (lf 6125057710773940551712) (lf 12013707411)) (node (lf 1531963) (lf 125357211287604) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 8456454228) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056427) (lf 1130534362850115672) (lf 2056427) (lf 2056427))) (node (node (lf 2214830093) (lf 1026943867054456843) (lf 1044936280029069354) (lf 2214830093)) (node (lf 14161584323) (lf 105565331111990) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 134701314785288) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162395) (lf 1044923081459761160) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 918820091930968092) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 102263037837370) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 1130517865746268182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 5903624713299868942348) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1663115) (lf 125355869110279) (lf 7969930269934786052116) (lf 1663115)) (node (lf 16040452267) (lf 11543429204) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 138001461477438) (lf 2056437) (lf 2056437))) (node (node (lf 10537312389) (lf 918844280247222279) (lf 7674593222366639472676) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 112156226453556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 136347495645270) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 909804095508938760) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302559) (lf 136348771008632) (lf 1044943977549987910) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1008906378532257846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 134704670638088) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 999890383049900040) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275619) (lf 1026906483659063324) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882211819716) (lf 112163071639628) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121032777) (lf 1130514567479771162) (lf 8121032777) (lf 8121032777)) (node (lf 3162479) (lf 6125012663782550487052) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 7231844329804901122060) (lf 548869)) (node (lf 125355869642914) (lf 9150611967044938924060) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 1053954475876499532) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 1130531060154433562) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1207006483456303114) (lf 136350985707640) (lf 6125039690877872898070) (lf 1207006483456303114)) (node (lf 3691421747) (lf 136350985551956) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292552) (lf 1026930674659786824) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023635) (lf 138002669437008) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 109956800512011) (lf 909828290805055524) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 112158642372660) (lf 12953559213) (lf 12953559213)) (node (lf 745501) (lf 1035953265466703958) (lf 745501) (lf 745501)) (node (lf 3162371) (lf 675621309442588680) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 1053936881274535964) (lf 999913478834339920) (lf 2080595991)) (node (lf 125907840344261) (lf 100061598629942) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 138004279394312) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 891806189405683720) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3219847) (lf 936849886958714892) (lf 1597575)) (node (lf 319525) (lf 837769597792239670) (lf 319525) (lf 319525)) (node (lf 1053955576127045770) (lf 12885934166) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411765419) (lf 138001058660388) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 900819985864507399) (lf 1044936278686892054) (lf 1187975)) (node (lf 30239992635415) (lf 1053967668673855588) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151171) (lf 1008918473160212556) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 1130522266879852612) (lf 8523800679) (lf 8523800679))) (node (node (lf 118757994446996) (lf 112159246762060) (lf 855785095410728998) (lf 118757994446996)) (node (lf 105015911309487) (lf 125351037190196) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418591) (lf 1117019159478976602) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178761) (lf 765694402843820040) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 819740900128636956) (lf 7969930296323065118788) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 105565599219770) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 1103464382010146836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 891820483057057800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 136348502523915) (lf 7010483405318030360596) (lf 2483200005)) (node (lf 129204361732267) (lf 102266124845114) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 918844280784126024) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 134702523793446) (lf 8523735147) (lf 8523735147))) (node (node (lf 14027071633) (lf 1008908580172857402) (lf 828753601236353050) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 105565598990388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 6040502356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299993) (lf 1130517869235929162) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 837756402579759242) (lf 123154362794070) (lf 7969885243834116915238) (lf 837756402579759242)) (node (lf 1153027620231151776) (lf 837769592020877366) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6510223393) (lf 137998104625160) (lf 6510223393) (lf 6510223393)) (node (lf 3326223) (lf 738678302235164680) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 1053947876390813724) (lf 8560289168072744091736) (lf 106113677893777)) (node (lf 44535120453641) (lf 918836584605384762) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 1130491477466808342) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 1044946171204288520) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 12886310923) (lf 936849887495585812) (lf 1630343)) (node (lf 130303739125901) (lf 109962706239560) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1117002666804428872) (lf 14027448523) (lf 14027448523)) (node (lf 7449944145) (lf 1103512761730449446) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013756563) (lf 123158188318816) (lf 7305658338692754096160) (lf 12013756563)) (node (lf 1414162721943142426) (lf 918844280247222324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449987481672) (lf 1117018059967332436) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2105589) (lf 1130534363923857512) (lf 2105589) (lf 2105589))) (node (node (lf 86322065875085) (lf 123154363039840) (lf 1044939579503476798) (lf 86322065875085)) (node (lf 14161633475) (lf 8486403093894271664182) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214162190496) (lf 16845832200) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326235) (lf 909817289648668680) (lf 3326235) (lf 3326235))) (node (node (lf 12013838499) (lf 918820094346887196) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 1053944575842664506) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274597) (lf 1130531059885998102) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 7010429357724455305228) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 7231871351402665394188) (lf 286739)) (node (lf 1368103) (lf 100067101294644) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 12885639252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 1130496975696117792) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049477) (lf 12885327883) (lf 7674584207470803320854) (lf 95118293049477)) (node (lf 3959873587) (lf 125355869110358) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1053952272424058952) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056371) (lf 134706147819630) (lf 2056371) (lf 2056371))) (node (node (lf 819742003734659206) (lf 1026930672914726923) (lf 7305793448880598712356) (lf 819742003734659206)) (node (lf 69823216705591) (lf 125351037141044) (lf 69823216705591) (lf 69823216705591)) (node (lf 696397) (lf 1053968763756265558) (lf 696397) (lf 696397)) (node (lf 3227907) (lf 101165002031112) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 105563585675292) (lf 1071978769453793374) (lf 6375596055)) (node (lf 1026932878649893058) (lf 1008906378532306998) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1603338648727339044) (lf 1130484879725854732) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424567) (lf 108863999754248) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3408255) (lf 7305793435686459179020) (lf 1335443)) (node (lf 860199) (lf 100067101540406) (lf 860199) (lf 860199)) (node (lf 44535388921869) (lf 128655746220122) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 1130512369127571492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 8560172038198548529174) (lf 1302667)) (node (lf 11437512784544503578646) (lf 1117019162968784998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385285) (lf 112158642487372) (lf 5973385285) (lf 5973385285)) (node (lf 7986798647) (lf 1103512763743715396) (lf 7986798647) (lf 7986798647))) (node (node (lf 118759605141652) (lf 9328869460) (lf 936849888703545382) (lf 118759605141652)) (node (lf 864796144299327646) (lf 1053965465221333044) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 105785658223678075989245982) (lf 136347898544218) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326217) (lf 909809593067159560) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455674396) (lf 7527109337371195686940) (lf 8560262135479863541828) (lf 1297089471455674396)) (node (lf 927851487757353094) (lf 1053947878404079674) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029942616135) (lf 1130493676355878932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 999906875724562440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 105563585478663) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 102816082649251) (lf 112163072344140) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027648652) (lf 9150503904843137646664) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438324327) (lf 1130511269750145062) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 1053944576715079738) (lf 891813891624452122) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1053944574500094004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 136347495612500) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956185273) (lf 1130525566220091472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236565) (lf 126450683002891) (lf 8781559997477323096102) (lf 18143888236565)) (node (lf 4765294659) (lf 900825490804768822) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 137998775795720) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 855771894291628040) (lf 3326229) (lf 3326229))) (node (node (lf 123708011454609) (lf 900805693421453340) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 102260621885498) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 1130496975025029142) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 999917870841004040) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 11543863380) (lf 7674728321559367811092) (lf 106507)) (node (lf 1062952877763674276) (lf 109962706534472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893198023) (lf 1035937872303833160) (lf 13893198023) (lf 13893198023)) (node (lf 202317522337872) (lf 1130511270018580522) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46732801122323) (lf 126456723234918) (lf 891813892027105312) (lf 46732801122323)) (node (lf 103916399583387) (lf 1008916274136809524) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 126452293746772) (lf 16711885001) (lf 16711885001)) (node (lf 2007229) (lf 720652908340805640) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638221) (lf 1117018061242564708) (lf 999906881764573252) (lf 103914654638221)) (node (lf 46734143692867) (lf 918834385179476022) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778806307) (lf 138001863180296) (lf 6778806307) (lf 6778806307)) (node (lf 3277089) (lf 765703198936973320) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 1026906483659014172) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035271) (lf 109964048416840) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 1130494776270176282) (lf 8121032807) (lf 8121032807)) (node (lf 3359079) (lf 7674512144379207122956) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 8191102043237306908684) (lf 1106053)) (node (lf 127005338427555) (lf 112161729380404) (lf 127005338427555) (lf 127005338427555)) (node (lf 113813212455107) (lf 128655746220116) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080077512) (lf 1130514567882424352) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 6346382602072256233604) (lf 9060401204) (lf 7231871356900223533078) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 123156845822042) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 1008918473160163404) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9224480056518695862450) (lf 1130517868430622782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458903) (lf 112159246417996) (lf 7969885242734605287460) (lf 12416458903)) (node (lf 1432213954964701214) (lf 8456405044) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 53332690034775) (lf 1026943867054456922) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 936830091722391560) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 85767947190300) (lf 7969885257028256448574) (lf 12819112095)) (node (lf 1026932878448541828) (lf 8634085132875273601078) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425509) (lf 1130496974353940492) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 122058139484168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 9060122635) (lf 5682272796012252938260) (lf 1089541)) (node (lf 7046733833) (lf 1026920782142144566) (lf 7046733833) (lf 7046733833)) (node (lf 114912724082885) (lf 1035951072483262560) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 1130517866685792292) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433735) (lf 1053942375476805639) (lf 8560262110191096102934) (lf 1433735)) (node (lf 105015777091735) (lf 136350985601144) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544182333624451366932) (lf 1008918475173527628) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 1103500669249847366) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 125351037141003) (lf 1071957877524906022) (lf 50031738707987)) (node (lf 106115691421881) (lf 1117018059967332404) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160269275294) (lf 1117015861346893920) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260685) (lf 1044917583901540360) (lf 3260685) (lf 3260685))) (node (node (lf 106113677910173) (lf 8633913981795782049820) (lf 8191327255104513048646) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 900822185693216826) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 1103490770289606676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 936857579513495560) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 918820094950866972) (lf 7305658332095684329492) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 123158188621920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1008916274136907848) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 1130514568285077542) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422740499) (lf 12885590023) (lf 7305793443383040573466) (lf 3422740499)) (node (lf 16711622839) (lf 12885606452) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 126450683035732) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812229816) (lf 1130534362313244752) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1946378261) (lf 126450683035659) (lf 8560262118987189125158) (lf 1946378261)) (node (lf 6644359235) (lf 105565330817078) (lf 6644359235) (lf 6644359235)) (node (lf 141302345441489) (lf 137999446966280) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277079) (lf 936836688792256520) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 8633977032190565351452) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1026922976333479994) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 1103490770423824406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 1071984262045827080) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155211) (lf 11543863386) (lf 7969885233938512265236) (lf 1155211)) (node (lf 1062952877763625100) (lf 1053954474534322252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714439) (lf 8412724213885960978504) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 1130525563669954602) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 136352327884920) (lf 7969885240535582031904) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 1117002666804314164) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107521051) (lf 125351037190230) (lf 6107521051) (lf 6107521051)) (node (lf 1720444884563640414) (lf 101164465094664) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846764701413228684) (lf 1117021359777448042) (lf 936857586492899398) (lf 846764701413228684)) (node (lf 55531042054213) (lf 918834387998048310) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 138002265882632) (lf 7181459491) (lf 7181459491)) (node (lf 3309863) (lf 909818389160312840) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 85770363371548) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1117002671636545608) (lf 128107668906181) (lf 128107668906181)) (node (lf 860261) (lf 1130511268944838682) (lf 860261) (lf 860261)) (node (lf 3391851) (lf 8781316788803793485836) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 7453250294686092181516) (lf 1597573)) (node (lf 1035923583015338118) (lf 126455380754484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 125357211287638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630363545429098570) (lf 1130534359092019232) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 128652189450292) (lf 8191102048734865047574) (lf 253963)) (node (lf 169328347856916) (lf 11543756890) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229187940496) (lf 1117004865827668044) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 1130534361105285182) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942549) (lf 112159514902604) (lf 8781695104366632828964) (lf 14563942549)) (node (lf 106115691405487) (lf 128649974693940) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 1053967664244621402) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 693636807732150280) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 864791194482688028) (lf 7969885260326791331908) (lf 14966579355)) (node (lf 56630687899719) (lf 9150639002936354357302) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1130514566540247052) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277119) (lf 891817184522125320) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 112159246352395) (lf 6272586620770541846548) (lf 4630585349)) (node (lf 1342130965958639626) (lf 105565599924282) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871693) (lf 1053968769527660646) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 1103509463061299236) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 6125039693076896153626) (lf 1695919)) (node (lf 105015642841239) (lf 100061329932340) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426915254343) (lf 1035940072937799756) (lf 65426915254343) (lf 65426915254343)) (node (lf 206716307161192) (lf 1103509465343000646) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 102815008792731) (lf 136347495596043) (lf 8191237165519779430438) (lf 102815008792731)) (node (lf 141300197695649) (lf 1117021358502264884) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338129) (lf 9150639029324633423974) (lf 6510338129) (lf 6510338129)) (node (lf 3211535) (lf 891797393312530440) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454623) (lf 105563585953820) (lf 8781695123058330501190) (lf 123708011454623)) (node (lf 57729259987013) (lf 8633977048683239768122) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 1130531059751780372) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244363) (lf 1071965570347876360) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 1026906483658555403) (lf 8560036929110215540756) (lf 319495)) (node (lf 8633913991695749628042) (lf 136352328155256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 109959619182664) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 1130522264866586662) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161191059) (lf 12885606411) (lf 7231862355198526914592) (lf 14161191059)) (node (lf 34638576115755) (lf 126456722931764) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769417) (lf 1026943867054456916) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 1103509466953613406) (lf 2056379) (lf 2056379))) (node (node (lf 1946329101) (lf 1035951068658057312) (lf 8781541985277836836906) (lf 1946329101)) (node (lf 15235326147) (lf 7527172402059630149686) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909264) (lf 137999849668616) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195163) (lf 747687700647411720) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 8265060165114212745244) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 8634085135074296856634) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 1103500666028621846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 6051198665889813790732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155085) (lf 125355869429860) (lf 8560226080294565445652) (lf 1155085)) (node (lf 12819226791) (lf 11543461972) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 1008916276150272072) (lf 5436465225) (lf 5436465225)) (node (lf 2007267) (lf 134703329247300) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 918844284206678088) (lf 7969741127546529169444) (lf 85771907383428)) (node (lf 9224218816401005428890) (lf 1008918473160097844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287405265141786) (lf 8456454230) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 936825693675814920) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846491) (lf 900814493943660572) (lf 1071965575314260038) (lf 2214846491)) (node (lf 97926681115943859833552900) (lf 1026920777310175286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789603) (lf 138003205521416) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 1044926379994693640) (lf 3260715) (lf 3260715))) (node (node (lf 6778429477) (lf 1053928081825939484) (lf 6778429477) (lf 6778429477)) (node (lf 1044949476249747652) (lf 112163071672396) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 991337) (lf 1130517866014703642) (lf 991337) (lf 991337)) (node (lf 3285391) (lf 6272586616372495335436) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a86017898300661b7405e81a50342109c6e28ddb1bc6187427e8a9aa53f4a7c6e747258dca1b8436f80a901861c9294fcdf11cee39cc038929581aa119427e87c08f231b7c36e929e81eb1b9437186df0dba03d494a80770f22497413f826f253f07ac12f529d8b5a0ea292ec7911c86089c73447138e261d5c0814791a4ba019413f81e30f22087294dc18702054a660b1927ca52f08b47345295a51e03d2949c8270ebd4a3e37286e30dbe1b74139827700f609ec947529184ee4a3e0f2825ea51b11c429d47af904a1eba945c45500c2062c051873d0e821c2438887c70f66121c28b83a0a513209c39f47c182761d7c3b1870d0e261cfc3e080a30012103a943c7630ffe1f02942c76903594a0e0d59281814649fe9398768a4fb1b7c93dc079028d49e637286e10dbe49de1a5832ca4e31b7c0cb8339066149a606a80a30e7a1cfc3a087090e1a1c443b4875f0eaa06b409d85170209260e0ce925690ef1d44412872690e71dac38ec8270e9503d674880f50e3a1b7c1038e43044e39a443982b5066903d607a898324d121ce38e827f1cd2089c1038e4281eb21dc43980f50dba02a40d281a1033a065c7718de91c1203549388ecd244e3b142628a8aa4d31b740d281a1033a3b8c6f48e0909fa3b349138ec5098a2a52106c6df0dba01ec106520d8876108a3bbc07d24191c5e38b877693071b9437086dd015202bc05e81a5033a065c7718e091c3e147c28c84fd24d23b342118983151a05dc21d85648fef20a43fb52758dbe49d2106c27b04b503d693b8e1f01ea38240c38de9065e3a42103c207003a0832197c6df056e0ce419640f5a4ee387c0be809f0e3a0cbc36f8079028e052c0b0814d02c6006c01780cb1b86369402080810e6a1c443a682091c8607fc07a527782fa1b7c0bf81811c1237a4930c07924e9496629d8ee28e3b1c749309258a4eb03840a55273904a1cf2938ce091c3e49a4932807109fa04ec937c75f24db1c34935c73f014549a60a6814f02a2370c6d29267809a025a932c6dd08c21174931cec5244e3b32930c6df016a02dc19a5259a4b209fc92ece69045a362a92cc71d1b1608b41198e6923a71c8c7214a6d80ca202613f872383c6087238ec71d0dc21a0c33e872305ae1b52391c71d0e461b44748471f8e3e202238eca6d0e3a474a91ec5150ac9474e52f82d31d211c762f0872309960c3476e871d0d462a52392c34b06611c762f0872309961af440d871d100e205c392830d1dba474c537866f247a2ac46c583c7045a3b142e68e68a47b1fbc53786dd156a15c42dc839f1529474e36e8ab50bc2132c3038d8b15621a842b886bd102e1c943f7822d0b753b7634f86f9155f474c35e4a6d94da17fc7734a6d8d1619f437185a31dce1a0c76e8a6d0be22abc3c885d69dbb221c54e86dd15660e1c1c1923c8e471b84341867d1dba1c8c92c925d0da63b9c53683e11b15497692e86e10d0619f416b86d6a4bf007c0198204a4bb1c8c54e8ab70bc20c3492c925d0cde200c392882b0dfa2a4e28f8a92a4bb29b476e83dd1b15496692c860b24b72a1c2818a9ca4b31b8c37086dd0d161a0c33e85a30da60e1c1c18ab3153a221c91eca79084a102476647238e4648f292bc6df24a701e40a5523d8f223b743458683061a37a491e8ee70bae494c25e84c11dc63b140d2925588ea14ea929c5ef152148f66f48edd0dba17848ea8ab5247a29bc3038ab10ae21a8435f88170e4a1fbc2dc84c1152948f676e84d71529475634f91d48f230ad47484723856e3a42197ca990a062a0a196c32f01760cb238dc7230f2108ae17287930f2a1c9438d8783102e1e3414e86bf04560ab20f7d23d0f2507b60f681ef0d2d48d618492348e431c844105247a47e491c41552518116113a927c69f0df5493614f924b903249264148784a48f1c9440b86c0a48b1ab41cf84c6a4871ad434c870105aa1b5a920d211006948fe35586fa8f1720b43c5523d905a1e0a91dc509150520464088678a473072c2b347d3905a1f4a91bc6df05f60bf414b8258a46b071c0458176a4671a2c33f91e4a46309ec12b522f84f209623d3c37b002a1e9c4128706893f1bdc337882b105a200a24ac495015a127a916c01b00620e42915c1e703ca488a914c2fb244601ec0f2827b04b147de1b091f6a44f01f42378361084d48969128fc9078a3ee2912d21d1f9a0f247db42ff8dbe0c0c17f52238dbe0bfa910c0a9015a14ca3cdc8250f35487e18386f2a43b0f6c1e18fbca437019c1d752198f6a485e3ff8756a42b0ec42dfc5bf0b921a5a909c0b3017200d2908c1e703d21a5a907c06708de0eba906c471084d482e03386d30d660eda904c4790181481e0cc85328db71c0436d52058d661b62901c03101fd480605380b503a147fe27486daa3fb154c8fdc46b09392f9e36e86df17cd47e641287c6a3ef01f4237841ea3eb157437951f38aa21bca8f8cd7709fa360a8f7c7030de547a603e835b23d114d6234806707ce0d641d845318a6a02f429851ed8332154c8f5c46b0a6d47a621b8467083d479e18586f2a3cb0c2437951e383d6095a8f0c6bf0b1e477e40c87e990521fa28eec63f0de5476e06f80e902e9476624584930181475e34f85db0bbe178432191d58d7e1be48e9c81723a320b441551cf81d205128e6c60309be1b0a8e5c6a50d81) (ReplayFast.packedGroup 6 0x97612e825b005e02ec92b532d83264a622f2c5e523c136be0cd8daea65701e436f80db02ce0522994c28f061e0b92993c6dd05064c962368660a64720b4415924e8e971d2c4138728a63f0a241728793105a205c35f52b99be218746fe4a9395261c9410692b89527083454992b99c9208b46b351f1a3e2354a549c6df05064c7c19a820d061a1b74160865d0ba6171c9908dd11d122a4c95c8a9495274c8474486830cfa1b8436a8643263211b49918a9315394c8e74485ff0dc23b047698edd098a132c2a0855f15194c8636e84790cc14c7e10686e50dc206940cb834b14c22954529851f1d114c7623c8536a6234c4419a52f988c2117497c42b78dbe068415b83349c4708cc711531b85064c6636e8660a62b036c4c1420d841a4c54197531783c60812933c0a9015e499a985c6df26150836106931585061b7c98582830dba4c42989c6dd0cb94c4605e8660a61f1144330530b866a0b4c198420d841a03d4323930aa5cf385c0c08dda841b083436e86df1536292411381350dbe1b74524830d14422ac614481ee8e274b9c6e2817f1b8d1c360be8e0f02fe06046f88daf1b9d083611680f5041e08346b18ab10e19194e38986528eeb040c06a80cd1b55194e02f87430eea028c3298214a61b017c03986470c9a49b23bcc8250ef14c2e36f8a4b044e08bc9858a3d065a0a3c16c8ab7144a1a94975530b85a62982984c1a50a752ac622f84630e111c3602f80f500e6028c39f870d0ef6077436e868b0d0608fc30e8d770e12489c2db85df15614c1e36e8e73244e39c2981c6dd08464bb4214803901054bfe0818dce9ab7089c1168d5aa5e31db4395c8150e554aa61168d528e2308b46ab47098dba35dc9138d72865f03d439292fb0e221c240d08daf065e37bc706817f0226357c6d9805b029e4a0a384c7250e2203d46e687090302063c7068e6123da4c12388c6df0dba01b403880731bde39140ce92a88e131c946e692f100ba03d497d86df01461cf43a087090e221da43aa92ff1c8a4c0c7068339065a0a9408153058cd6396a981d2f100ba1b7408281b10a7a14c473084c50a2e146c7298d2d244e4c0630e8e56a5ff1b7c36e807b04f6097c0f28e230466357a97ec14d03554bee36e845f08c64be672b92271ca54bde02e80a3256e0422978c0cb01aa4bc297ac4c50a7639820f7c29d03de0b92979c82d0f254bc64c18deea5df02f419a52ed8dba01f491384231b3a10ec75a52eb853a4ba692586bea5cf06040c38deaa5cb1e1414e52e38dbe1a3c341819724e20b3419a52e19cae16dc75852df904e1cca96ed1d10fcd4b6e75a92551d9d4b663b992d7904e1dea96ac1cb06952ac636e8aad0c8e2ac2969c17f02a24b460518083259f1cf44128730a41b119c90652cd88be118c75847198f6e028c38c8746a5971c44964c74101454b1e3358e74a58b028c1d18741258720543d952c180be0184729520d80ee1b7490652778dca1b8436f868f0d060b3493b52bf86a613141d452af8b6e0e8a954d25704f64a8e017825ea4eb09ec12f4daf80f249d2441d2271d791c96392928f041a03d46d78e6b01ea1c946d7827f0dca1b8436f807311060d2c1968331054a0b040be81a5033a4aba743c0d52565220e07a87251b5e4a3c13f86df032e0cc419a82a50582374403292a3030e035402e807311064aa4060845101461d043888755021219ac743846b08d23a2495cc4c51d054aa6063866b1d0d220e36e807d1106187474252a39be6070c93e52a180fa49a623380c09b5f4a3c106827f00ca1b7c36e82b524e20cd410e80af017a05f40d2819d0066074c2138daf00ba382c95092a91c2e367c6fe8ecb02a2119493452a18dca05dc6cb8df11c1e39cc73b815109fa26126d7c1a1015e08349508dce8e4b09fc0328daf03c64a8c13f80f50dca1b8436f872502fa06940d0819d032e0d2c19682a525714af695b80a2a5674acc05152bb902a1d5295cc0770f22382c957cdd11be6017406a8103255e4ade3aa88150e814ace38987428e4b09fc3928daf03c601dc3c8806501ea1b9437086df06620cd4060834b054a0b0494c8e0b043e4acc6f9868b0d064adc2ea8469256a08e474652b788a217346e8805d01aa028c74187410e221d54084866b098a3a1c2358e88a56b19ac6bd52b39ba2061c6f952ab8cd637fa952d29f1c06063c6e2529f830e062c6f14e0b80e201cc6f84daf9b5e382a94ac8250ea1382e13f86df066a0ad49524dafa52a1b94371827f00ee1e4413780f5015205f40d281a1033a065c94f8073255637246f68e0b1c7a11949348077029a053c04b804d1b5d49a602e9268a563028c939d2730e4d4aae07a827f00ee1e4494a929f03ae06840be80bd00ca4a8c95552af9ba23a2402e846501454aae03b86dd0cd63744743805d2552483474252a784fe0194951c2b504394a7e13f8065043a0ad473552958dca1b8c13f80770f2209bc07a86dd003a00bc0198983254e02a405e817d034a026c04b84270852053494a81a1253d4a56017898303a601cc951805d25564a52956c7ff0ec54aae1198d77255301cc22f861d24db08fc936877aa52b37b471e92951c654a9e37286e304fe01dc3c8826f0dc21b7c1988335056a1c941a581c3012d4a9671382331acd4a8e37286e304fe1e4413786df25420cd415a82c11ba1)) (q (ReplayFast.packedGroup 6 0x2f405d86dd0b8e19926d4c46524c9343e70b92271c291d5e3b7875702fa02bc02d86df0206041c0658517029205340d64d098ffe1e7a5f1c17d015e016c36f81030356032c5f14be7814649fc0d84be58dba11742308ddb244e37625f1c14d02912f7e00a80a325121c2a3c0c7e10f012f365e68e0897a7109c7194bcd85c239ea3d5c8150f552efe1058ba183ca09ca3dbc7a30f6d2e7e1088b97a4964cca5c9d2cf01452e2e0278261169b07941024b358146121c8fc873c9653033c0668def1b5e3732558c07b0f2128360f192a6936f014c98b49ab80b6020403588cd8e561cd245ec0d5020522ee170823c9173145c699478580e608f20a3c1ef0a6a08cc45d8147119a22f445c82d30472084440c88290f0a1b7436f8baf26662b82466cdaf00f21b9434786830dc6064c94c928f1199051e29a81ef028e22e4169933c92f320a497248cfa4ae036c0bd41478a6a01e436f8193028e070c99e48cd85a21e4413948bd83de14d445c82d705a61b7462047918dba1b7c3c848bb8dba34b42818cf2917336bc3478683024a4c54165479590521e5245bc05b030206ac08192bb0ed920d63ff877e8ea30844144924c8a6b14d46d58751023a37ca3a8cd5303de14d46d586dd047208b46f98e071bde0b4c09081131b8a1d44611482b8f9a1e8c39d477580ce11a41ac83ae8e731e043f087388ea3019470086e1097a13047018dfb0a6211d42e6856707de0ed229ac1ef054a03b46f982d31056045c0918dc51aa6380402e803b106a37d499d818d0eea1d4441287270472381c03583dd07960f5c6ff8dfb1bee173429a4835856a0c42415c6e501da05d40f78df305a61b744e381ef1be60b4c36e8ae1101303c460b47d1839a159a3c8c1eb04f2097a188c22d1bdd07e629e853083df07bc18881f88e430c341a3467d9bc61bd46f443118dc21b9499b830d03520d1a0fcc1ef266e0c3437286e103f20d1c3c881ef0cfa1c8437286e3062236ac6d7819324ae4a646d4802f055236cc10e827904e64ce2188c67d03de0c3c99b86dd038628345a080f119e507e618881f88f330f1c3c9c0a324e601aa188c6dd117a1e440f793370dbe070c0dd89ab028e36ac56180f1170107e63c88deb1b5a36bc6e380cd0dca07bc99b86e1061a0d1433e86dd17420c4445d88b70f22040c16c81270eae2b0c5cf84cb0ffe0a2434f86c10efe206441487850f2a0a7417381f9047d06be94081ae8f2307bc99b830d0dca1b841a1811d068d1c8636e8979061e22e2388c6611bd119f636e86df17b2140c5e6422b8e421f42106c2331bd907be0f7820d268237d436f86dd119e040433e822b028e1c4474c8bcd0f222f7c0e281268f231b7436f84cd17a51c4636f86dd1cfa2f645f3871117be14642988e9a8e231b7436f84ed09d60b6c5f28bbf0c061c42115c6dd0dbe2f641158be68cfb1b7436f8bd917ce036c92b822b833e19f474d420d8dba07bc36f8acf119a233c196820d0f22067419a827f0f2608ac72482271c4d1e4e36f81ef0dba2d34567832d119e23341068791033a0cd4141827f0d161a0c197821317c6175c2f087118dba1b7c5ec8be705b21c445f247918dba1b7c3728df31b560ce40ba89b701e22f32106c6e50dc64c546f987931bda089c1068def04de09fc3c84793a62a20249548dee8e23084440b882d1056493c33ec51f17a507be36e81ef0cfa07dc5588ac28cfb1c4436f81ef0cfa1e4c0ce833504f61b7437286e304de28e23c9c79305064aa419747938dba2e4c5d086df066a06949a28e028cfb1b740f78ac30dba07bc14482e50f261e6441687a50f06205c41a867d16522e7a33ec6dd174219f434586e30d3e1afc14e85e10bf607dc2d28b9896531b745d0867d0d061b8436b84ed17164cd45cb47119cfa1b740f78ac30dba07bc5ad8ba10cfa1a2c371828905ca1e4c4168783102e0a740fb81ff173216942f0821105b22e7a108c69f0d7d07be36e828f166a07dc10881ef15c1084659a82111cfa08ae93c8df3032e260c94c802f00364a3c1024211a6921b7c594833904560cd413d8283065e08449548daf0e220cbc07a822d1ac6353c0c0930c84572ca49a4819d034a380c35586dd04552ca66848df484570b649a3822b1651342603c86e50dc21b7c1a381930386051a3eec8290fb92cd69a486ab051e2cd49a682e50f261e5c3cc882d103a1e943c1878f106a0a7415681ff042634249a386fa9a1348fc33e868b0dc634249a786dd1a4a147c6874d098dba347c28f8d08a69f18142d2534da6924d3c91f934d105d4d3e36e8b299652147c58f4b358d5608ac59a86bf10324d36414879526514d2e1f78498966b19f434586e30dba17842fd85a5166908ae147822aa6930a3c36e93491a861a941158b40a6930a3c36e8c430dbe0b943c9882d0f060b6473e8df3033a0cd413f8b411c92089c14e53478dba350c695851f1a254d1628f8b8aa6870b4c165481b903a206a3a2c74501454d066fa8daf1ba537466e88daf1be51f3e41487cea67f0a2414f53378dba1b7c99b533d8dba297299bd337175d4ce636e86df2672292299dcdef1bea1a3c34186dd0dbe371416882a9266e2d3299ccab5061e28e299bc6dd266e0c3c62153378dba2d6a99ac6a90a361bea999c28905394cc674a845f1d3d097603c86dd0dbe0972997c19d0669) (ReplayFast.packedGroup 6 0x4b34762845b1d99381e39e80a29bab483474a4dc985c228fa6cece291cfa0ae43914069817a02ec36e866100d1069e36e845d08c23a549138e9280d3069c0d08ee1017602bc36e86df00d239a474f8ee31b3a39ec12f81e50452390a6cec0d71c1201c40be805b24ca1c46051873f104e1dec17081dd047901a60d381a11dc2035c36e80691cc23a6c70187111cee0b846ce845f08c6220e4418eca9b3b1c4473b81dd01ae380c038817d017a02bc02d86dd01461cfc3a08827102a1dec3d982430c3a3b2c91384271d7a0d341ad85b71b37381c7544711817602bc36e86df04be054e0f282291c7901a60d38195034205f402d86e50dc211941a380690e2201c40518741102a1ecc0a9822d1c96395c37a84fd18651c4606b831080d3035c034831082a702f405d80af00b61b7436f8407084e00cc1a6835b04be39bc7228dc9260d01a6232817d00b601c40518741102a1ecc39f88270f7a1d7c39e88250e62069c0ca81a1017a02bc36e8153244e108c2138429069a1c441ad847d241a37546cd80691b3a05449814d9b80e2393c6ca803f02a2020a034c07100b616dc1d1806907824b4c6cd4dd580b6383470a8e131b9316dc7034711815e02f436e81a703420654232817d00b601c4051873f104e1d7c3de8153084e0d349138741102a1ecc3888e0d1c3238541e392ae8e23069c0ca86dd015e02f40d0846502fa016c03880a30e7e209c3af87bd0e861ffc3cf8153084610a4913873d104a1f1c38886f505c20c5a388ce971d2615141e3848682a701c4232817d0e22372474a84fd0c3a054a6e4c6df0dea0b8427a8bdc8e231b7436f87111c212f9630e8bd88e23385c170861d09fa2f620d3c1a7017602bc36e86df1b9a1c446e7825f03ca08a46e44711834e02f405d86dd0e22069c6e68ee11bc62f9406b8dc500e205f405d805b0dba37546ed84fd0c3a34b437a8dd325c6371c051873f104e1d7c3de8153882a00440a9813a9bab035c6e2807102fa02f4057805b0dba489c2138dd9069a0d6c2db8dd507824b12770c1a7034608b46e64d0f8dba117c2318d0e834f08b40d34e9981761982414c199034a3842407c829101e19e2711c8150eaa22f26f3ce03033237aa6d9c3ed0939069e05d80bd0dba069c93f4dad8dbe2d5c619830f17512f8e28f8ba6834f069c70681991cc202ec08092e31c96035c6f786df0dea2f8c72282e103762eca5f1c0bb015e2ca636e86df2501069e0d3822d0352040405e80bb0dba49dc330832e834f06a408080d7034e1a3c34182d1045a37bc7258be31b2a2ca40a6814f1b66499c6c880d71bde392c72282e10dca1b8436f8347266e2ecc6d686471cd136b605e80bb263136461308e229653035c6f7817d017602bc36e86df16520b849414be381ae37bc038817d02a206ac3b787ff0e6e00e40404b2981aa01c409c875f104e1dac0fc81ac846f16b433240d782fa02f405d80af0dba1b7c0cf8193045a379c11b80d71cc238348fc8e4504be00bc0198149084e053472b807524f206ac45b876f16521ffc6d98737265602046ca40d79bce064c0cf80bd01761b745588be312923a6406b49498dc201cc03780751c1e365c7399307241a13142b28e750a8a252206bc2371bce05f402d80d700064aca06bc2371bce05f4057805b0dbe035c0a480cb25651d5e3a180a281af05345f1817d00b6028c77082371bce064c0ce8daf02fa016c34786830e7a1d043a18825102a1ffc39387690eaa01ac0818107019a035c6c88757035a146c5ca82cb05ae2cb4697829f249647326c8cd91265636b2770c17d00b637b65c9808097c72ac411b8de70326067c0be805b1c3639dc0398ded01461cf43a08825102a1da43aa8be29bdb067c05e80bb0dba37b476592271d7a118c3308ee29bdb02f405d86dd08b6117c75e8ee31b57174c33242379bda067c152822d1cc21c8c71e8ab11cee04c40a380bd017602d405786dd046e087477080331b56109c771861d1d9537b611680bb015e1b7436f8ded23f24a0e722928184be079471151f9845a474c098814702fa02f405d805b0dba01cc0518741102a1ecc8fc8e570c3a49fe3308e68a4f300e401d8d95265636ca939c05b007e0f6403551f9845a474c6f380bd015e016c36e9227084e394c1a6835b098a0e841e08e4ea3a71b7497c4ded817a02ec36e8ded1d33119433092649bdb37b43d988150e8205f402d8e9900ea028a712cab10e4638926f6cded1d313b0605e80bb016a02bc36e8e95244e109c7498033069a131494e82249d332ac4152819302fa02f405d80b5015e016c36e86df043a00bc0198149084e053470b8e7300e64a0a717c8250ed206aa6f6cab1054a379c0988147017602d402d8ded0c3a1c8c7128237044639e42d685cd257e39c2391c0bb016a1c8a6f6c2a51bda379a713c2a5017602d48e94ded817602d402d821d0446078c2d692bf1bda3b1472185cd046e3b9a6f6c5d31b5638bc11b8ec09bcf08b40988147033e36bc0be805b1b9a378c5588be51b9e01cc0518741102a1ecc6f682a51c4e376c30e8de91b5608e46f34e27817a02ec05a80af00b61b7491384271bb200cc1a6835b044a37542d68e0787820e8a700c5ad043d37b66d7819f1bc62f940ce8dd3045a37345588dcf02fa016c03980a30e861ffc3cf82390632379c37a8de91b57))) (q (q (ReplayFast.packedGroup 6 0x495470647919cf601ec3c892969dc3152c29b4ec188b611547398ea91d8d3a7e0348e8588f214ea727c2a925ed04de09b84f51d0a368474d822d1c9d368603881891dc61b749138ebd08c601f402d80a30e7a2094398866b1d9e48342338d0f1b413a1627a84f71d95393e3928e609c7b19145e9c3c700fa016c36e8e25074e0d3428b8bd30849343e68782b6865f0cbc7244d9d9b3a109a714c0f51d3d0ade01c8084826f04dc15b8e3d08e64c6215bc1371c7a38a409b82b71c7b0a04719c22d1cc10ade36e82b70cc137ae229805b06a637aa712c05b1bd70f1c1d142b7826e3b2c76784771d7a389474d8deb056e4a7a6f5c3c7026e3b2c1a9845300b61b746f58ecb08a601c402d87189c4b04dc23b8ebd078e0d4c229807100b61b740c480a30e8220543d98deb874637262d6865c826f372409b8281017e02c427e818b00e21b746f59227084610dc213834d0dba196c2d68d9b00b61184965805b0f660e8c1e0822d1c9d38061168e449bd70a042064dc9826e0a0405f80b109fa1b7420692270846109c214834d1b9237561168e5a9b9338cc6cdc22d1ca510361168e56826f1b74992813682a71b7436f807b04be00946e441378dba498c0a984fd031604dc038805b0dba3b1c22b80a30e7e1d0441388150ef61ecc3308ec708ae02e46cd415389fa1b740a9840d00fa11cc01384269b931b9437186dd0dbe01ec12d825f018207948fc4d9b88ee3ac41e3823d00b6074c00981dd0746380472b440d89fa054c8e693071d8238f20a9c6dd0dbe39cc03d87911c4904de09981371bd610346cd828302a63a6a6cdcde300d21b7c0a98e9b066a0a9445b8e1b24e23a22206c133026a01c402d840d1b3611f46e482831baa069c01c8dec9c5311b498c4d9d804e03026cdc40d00e21b8c36e8d9b00fa11cc211842708520d341ad844f00fe37241418dd51c5236726e4c6dd24c6366e20684fd1bd604dc09980690dbe372474a8283066a0a9445b8e1724e23a12206c4fd0dba1b7c1708d9b004a008401380b70172097c2064deb9bd6054c74d8283056f0adc74441538dba1b7c1708e7700f61e4413e825f02a639826f5c0631b3637ac6ce828324c937ae0318d9b09fa04cc09a807100b61b742308deb08fa11b49938dd51dc23a526f5c4fd00c6366c37186dd1bd601f42398423084e10a41a6835b089e01fc93282831c663752932c6dd09fa37ac931c4730cc137ae74a82831bd5388e14186609bd70adc7424d9b89fa1b7436f82e11bd6366c03d879104fa097c0f291cd1c4547e60628276a39b1b7c03d86dd04fa097c0198473084d388e7118e569bd70b8427e8133026a01c402d86dd08c238f4760847d08da3aa47398deb1dc301f4211803908524b42760c4fd00d21b8c36e8e2700fa11cc211842708520d341ad844f018638cc060827d1ce938f623084fd00e2016c36e8e3d08fa11b47548e731c1e37ac03e8423007210a49694ea988da3a4636e8e7d84fa198271ec4fd0dc61b7436f8e2700fa11cc2118427085200cc1a6835b089e01fc7198deb04fa097a719c0711c530f1c9454e278dba1b7c739807b0f2209f4712c25f1cae0794711c2291c6538662ac849c9c2b3b8c2628de89c2739b46e78e771cf6131437a8cfe9bab3a6c74b8d9909fa37526f5ce771b2e39d427e920d1ce5379e2628bce9ba73b1470a8e0d08b2054497647478e8e028a6e4cde309fa376a6d5c6dd24c5367636e8e931d36489c27e8e949b374c1c27e8e768cfb382c36f8d9b17ba04f406a867c9b372f341708dcf1cee1bd4262852e9a1f10a42114c43878e01aa5e9c429090d22f62628dda9053051c95c8e08882b187420a47239bee00fc1e0806a8c9b0a9410e440d884e39ca18bc72b0f95083636e8daa81af0b840088013027a10341214069817a02ec36e86610c9a035c0348ab11c1605f402d8725105201a455887250c9a035c705817d00b61b9437086dd0dbe310c18b80a3041a1d046f58e0f068e20541708bb3175e1ecc30e8bd2862f117c45e420d833219340348ab11886035c705817d00b6028c3a187ff0f3e083437a8de71cee0b8418a82a50e4608cc71e420d81ae01a45588e0b02fa016c05187430ffe1e7c18c82a5062e08341198e24841b035c03482e10e460832621c0d700d22ac4705817d00b6387c5e681991dc6499405187430ffe1e7c18a82331c4d2f4e45e80bd015e016c36e86f50c9e2f4c0cc8e17244e109c70a834d06b60e8c1e08e1297a702f4057805b0dba3b2c91384271d7a0d341ad8d9a917b1b74687846508c606644414829905238446fa8e9f1cda3a6c0ca81a71ba6028c06a873f104e1d7c3de88bd0c3a13f409d8513082522f60be81a701461d0440a87b30dba3a547609227054a3a4c3cec4c525ed193603480bd0dba02ec33087250dc21b940d483471562035c37186df117a19347048e7b1b9209bc0f180691562035c5e68e0902fa02ec05a805b043a3a4415282b9062a37a4711879c8c9b01a405e80bb016a02bc36e82330c9a087471293370066078c30e8bd28c9b035c0348ab11c1605f402d864d01461d0c3ff879f0e7a20943b486dd054a0c6418a86470a6a30bc09981aa917b035c0348ab11c1605f402d8df51d3e193445e80a28c9b1b74324864d188522f611987411c52367440a87231ba61d5415288bc9c1b) (ReplayFast.packedGroup 6 0x35c696807100b6028c39f88270f7a1cf44128731026e1b742958e971c524b2c74a807d241a119c6878d988a57054c06b8d2d1c21054e45e80d702a62ac409b8e7b1cea39ac2958be51ce219f43348e788cfb01941f785cd076914ae29581531562035c73a8e6d117a34b4038805b01461d0c3ff87df0e7e209c3af8137026201a437286e1165236b41a391ed022e19f2594cab1057214ec709452b82a62ac406b8e751cda22f473d8d2d00e2016c05187430ffe1f7c39f88270f7a04dc23584671b4239cc37a8353081e142c29548bd81ae34b4038805b02a6028c39f88270ef61d7c36e8281117a3a8c74b846d0cca171c11c8e9c917b0a0455886dd1cea11b433285c7047239e20a9c0d71a5a01c402d80a30e7e209c3af877b02a6374c09b80d7047b34b4038823c8a5f4c0473441539ba614bc06b8d2d00e2016c5e680a30e861ffc3ef813700d208b47348e531c8a49dc72d84691cc2054c37a88bd0a5514be06b8d2d00e2016c051873f104e1dec3af8e890d062f34345839b0bbe04dc36e92cd026e035c5e68d250d061a2c1cd85df1a5a01c402d80a30e861ffc3ef822d1cd2391459492710a5e3982594c0bf16513496341868b0736177c36e8e5b1a4a3b5a708c07100b6028c39f88270ef61d7c09b823c979b035c5e68d2d831205fc7088e5e979b2f3409b807100b6028c39f88270ebe1dec1168e4b047b0b8411e4bcd979a3aa47004bd5885212625e6c0d71ba92d2614e869f25d122f629e80ab0dba34b4234868b0d06127432283ef0bae34a206bc0d708aa116422992cf1d3e36aa197c2e105522d2211bc22d065d035e33580d7117a2ac4038805b253a0624051873f104e1dec3af8131046d22f606b9296846f39ec5e68e2681af08dc03486df01ae0a0c19a88bd25020ad474148bd917a4c6a06bc237026e01c402d8bd515624a0423c847308ee397c7588e931ce2028c39f88270ebe1dec3de80d7085a103a5eac23700d222f475e8dd300e2016c051873f104e1dec3af8bd51d470b847134bd5846e22f436e866104fa380245ec4771b3508de11b88bd0e4a19ac92e48bd917a01a475e82371d462ac45ea4ea3a52e08de45e86dd1c4622f494080691d7a01c402d823701461cfc413875f0ef63a2671382e11ba708b47254237917a01c402d86dd014638048e6827d046e374a45ec8bd262e4c4c55888bd17ab01c402d80a30e7e209c3af877b17aa389c170929c9c4f04dc038823d827a003c11e4bd58cd639ea45ed313017e01a436f8479117a397c957929e917b11cc23c9313017e01a436f8e27066a0a9415a82c1078e01c402d80a30e8220543d9875517aa3a2475188bca62f062494e5313a6264a5e3359296a62711e4989818b1c653a8e038805b01461d0440a87b31d454c4e03880bf08e6016c0518741102a1ecc98985ad045a37ac72b4e2788e602fc038805b0dba389c0515283a4aa108a5f2d283261a4c5c98c9339266a2f9299cce9708d23a4a99ac6df05c21bd45ee5319a61a3b5c2348ec4a62f39d42348e70a61b11b423b8eb4a607028c976873ea5f311e42368ece9d7b14ec72f4be58dba1b7c75e8e771dc6489c1708be51d95368609b80711dc639dc6d092cb1d953a0e23b8e82a5970d4c20a4bd5874200441a981091bb52f3e36f8bdd17aa146c5e74eb9898a0412751c6dd2595397e0c4818b1d35389e6e48dd38e8220543d9873f104e1d7c6f58e251c4e3a52211c45100d214dc09b81310dca1b747068eb500fa108c90691e923da152c24681771d46374c75c83d7139d14be37a852f1a5212ec1cf85af1cbe31d41fc8e64a5db209c3de52e580fa108a967c6dd08ae114c441452f8dea14ba966ce4b1c5234962db8d290c8e3492965cdc91bd54ae602d92b89c4f062409b807100220d4c09e82e11c4d47e605192b7020904de09b806923f214ea963c0a30e7a1d0441288150e4e1ecc95cc06b000e0e82708ce9723da3842957c2c106694aa636e92a780fa109a8fcd1f9026e11e423592a71d2e1c946ea52a7826e11e48fc929d8cd638a2931c039085e020c39988270f92498a941c46b08ea3ad2753c07d0dba11c4213835b00d214dc21182e104761b9437186df1baa48342a5848d04e629041e583c11d4d47e609b8069251a47e293fc3d3090d47e609b806923f2114429d420d850208328fcc13700d247e493f52818dba4a0a8fcc13700d247e429d4ec987960f1c764854b1d8d47e68fc84f7026e11ac3358ec6a3f304dc36e928123f23b34944c47925070a043305281a50610328fcd1f900e2062402d80a30e7e209c3bd873d104a1f1c17081372502498c2048240a50747e4038818900b6028c39f88270ef61cf441287c705c204dc940806924c61024121853b03ba11e4734528180d214ec932c46b08f23b5a931c3c703f2121a8fcc13724c647e2737c07d0dba11c4213835b00d214dc2118407061a04c437286e1260e39bc22a83c11cea48348f6848d1b2e05dc707834702a226e2931c069251947e609b80691d3e47e4931813724ca2ac4938846b258d49c6034853aa4cb498c09b927124c949fe27b92551d6149de03492551ca549c6034822d1652499e05f853a965301ec594526580e2062402d80a30e8220543d980691ce6391493292551ce1499603485b71bd639d4235853aa4c704dc74f8790a3f3)) (q (ReplayFast.packedGroup 6 0x28c39e88250e4e14ac954835b0e4514ae06b8e0908ce4aaa1d7c473250108de946823686231b740d392271b36069c18886dd00fa01a434786830dbe14bc6d7814b05a200c4213852b08ce11c46ee8e5b1dae3b3c15486f5098a2e32188c0d700d211cc954803124ae0c420d3c0d7028e069c3bd8ab1105236bc3af81a70ef62ac441486df00f201a40a580db019600c40178daf0ca6016c3c88eb11bb636e4739803b00e60ebc05184511b5214ec76543af80ca016c39e8741104a2054393875500d6040c1dc82a5075d1e460d3877b156220a436f807900d2052c06d80cb006200bc6d7865300b601d43c880a308a2117422f92588f23035c0a38ab100ca016c39e8741104a205439387550f2218747388db525fe00ec152806b07720ebe10e80bf075d1e4639e88250e4e019402d8dc31d8a00ec035823907723b9c2e683b28ef7194c06b80690a5e36bc3bd818d046e49546ec477b881a069c29780791b5e1b7c034814b005e032c3bd879d04761ef422f87908f7b097403a806924fa053402d80a30e7a2094398822d24f202046c88d948f3b2ca4938879c8ca7069c06b8147129e2ac44148daf0ebe20a436f807900d2052c06d839b1c1a016c32987bd1ce636e4039803b01461cf4412872700d60f1c76488830a6d1ef6034853b00b601d4051873d104a1da439380d7028e1b7c03c80690296036c93e814d08d6220c5e992630c3a06ac3de465390521b7c03c80690296032c6d7839b1c1a035c0a3805b179a01d40518741102a1d543298be50c3a38540824be580b63ae473b46538ca637a25e6c05b1ce6376c7658073098a47e24a7c1a701ae14bc4a782371a1e14ac441494f834e14bc36f807900d2052c065802f1b5e1dec29d81a70a5e01e46d786df00d2052c01780cb0ef60e6c706805b17ca1a0c1cd868b0bbe01d47668ddb1d964b84262894e8ef71b7436f80bf04be1dea0d3c1a72502069c5e6852f00f201a436f814b004600c41168e53076e171411c8e64979b069c94081a7179a343c621840c9a1f035c034853b046d310e22d80750dbe01e4034814b019636bc02d8be581461d0440a8755045a373497a8104979b069c940852f81ae0c420d3c0d700d2016c36f80b3017202fc228847908ee08dc5e68daf029600bc06581a71d62376403a80a30e8220543aa822d0206193472941a78dbe02fc0598069179a052c01780db01ae11e411b846d0172069c10f85ad0b8e14bc11c8ed297a7016c6da8e750076310a0d3c46d1baa103422880d708f208dc05f81a6979b035c23c823708da11dc22880bf1bfa37fc0d38dfa96531b7c03c80690296032c6d780d7028e016c03a845f0c3a39143c98dce8f3b035c11b86df00f201a40a580cb1b5e016c73d8ee30f3a01cc6d492bc9053035c41448bd9b9e22dc7074883817e02cc06b814700d21b7436f846b24ca11c46ff8ec702961874017825f1ce91e4e15492b28ef7114406b814700b61e4c03980a30e8220543aa879d0c3a395c3bd8dda8f3b016c6f4877b1cd11e4e22880bf0166016c20a8e451b9e01d415480a3256e4bfa297c3c708a202fc059805b02a610546dc807300761e4a295c6df017e1b740598069029600bc12f80cb1b5e035c0a3868f0d060b4429584710a5e1d7e0c68de91bb6194e30e8dce8a5f114406b814700b6194c3af807301461d0440a87550a5e016c2db8de90ef70aa4081465387361a0c34585df08a202fc059805b02a63b3472b84151bb6077403986528a5736bc347868305a20e6c34585df0dbe02fc36e80b300d2052c017825f019600c493e814d078e11f422880d7028e016c11b847b084a10a43bd852b1c2601cc051873d104a1cc43e384870a8a021c3ce86450f7b387c94c8da48f3b34a428d8cf88ef7035c11b839b0d061a2c2ef805b1dc639dc7308de300e616dc0ee86538552194c5ce452b878e035c0a3805b0a561d7c03980a30e7a1d0441288150f8e1ecc2438e3d0a2e37a47278e688ebf39ec2db8e448a570e6c341868b0bbe016c3af80730a551d7e73d8e451b9e1bd41548b9c8a57028c39e8741104a20543e387b317a5108e3d78726847b035c03486dd0dbe37d473680790479105606b80690dba1b7c6fe8e73047b4a8c0a54237831a06446f18daf1c05069e36e8dc902a7016c03a87191bd504de08b82d081af054c06b813701ea1c9411692fa826f035c0a984512635035e0a981370dca1b8436e86df046e069c6d4823d01ae0b845ec8bdd0ca21d7c77140d782a6069c6d480d70dba4cc47148e9b244e118c21141a782a6069c14086dd261d069e0a9845100d210540d3853b1d35105620a8237026e1b9437086df05c214ac3afd1ed068e2ea2295ce3302a608b48e94415846e054c06b80690dba3a5c20a8eb5244e3b1c22e92da882b054c228928101ae116c2308ec71d4e3b3a11bc15301ae01a411b8da90f22118c22f92830dba220a11ec1531b52035c36e8ed71d9e118c22f8423244e3b1a11bc153046e39b411e930708ba3a7c73b423d88c23b047378e76846f1144748415382a608f43928236847b1b740a9828301ae01a436f8335045a4c9415280711cb60b049408ddd261a4be406a81870f39054e06b813700e2016c36e8d2d01461cfc413875f0ef61ef445e81530a5608f47148e93244e3a5430e8415002608fa295c153117a) (q (ReplayFast.packedGroup 6 0x20439988270e7e10540518d7b08ba47b46c141ef80d235ac0348d7703de2ac437086e5068e035c03a8daf00d2353c6ab805d031a102c6a580cd0a5e067c6c1845d01461cf43a08825102a1da43aa81b10206041415285171b5914be0348daf1a9e017403a927d029a06ac3b787ff0e86028c228845d0a76360a205c0690dca1b8c99580db04e6495c52a819f09e6360a0f7c0691ad601a46bb80d71b5e1a3c34182d10dc21b941a38dad026207bc20580751b5e083403c80690dbe357c6a78d5705520634051873d0e82209440a87690eaa14ac6a580db25fa0522295c0cd02050cbe0348d66863307fc8f0420d80ba017c6e640d784b604dc32682e1065e035c55886df063208345d480690a5647c2106c0d70dca1b841a1820d003a14ba18cc0691b161e6418c452f956214bc061807700d2019437286e30dbe0a0410681e304de025c52381b7241247c2106c069041a35cc14080650dbe087415c93211a9e47c46f38d828a5f01a46bb86e50dc61b7436f82730e2247b45248a47089614ba3cfc033072d193606b80691562358a197c0691ad61b84372834701ae2ac436e86df0c9a39cc1708bb3175e0cbc29586471d99193606b86e10dca0d1c326479d83c6082a3afc0a9015a14ea326cab10c9a14ac3af479188ba117c771420d88ee083206bc0d704b701a46a940d781ae04de0348d6a81af035c12d813723da1e423ccd1ed084d1e463bd842780d24ad209bc137029701a46bb41378296096c0348d830d1e1a0c27e8427026e36b218cc0691ac647c499a8d82829701a46bb86e10dca0d0c12d80d700d2357c3bd805f08be062403880691b061bd405187430ffe1e7c18c82a5022e052a3bdc0691b15096e06b86e50d1e1a0c370834704b61dec72b8ecd00be1ecc76581a305a2376c99b82a90c8e2d723bdc25b0f3a068c347868305a21b84372834709ee36b212dc6e10dca0d1c06b81890ef6395c766805f0f321ecc765825b1c2e01c437286dd1b3e05dc3c88151017e27244e385370ca214f40d747b39c2e3b340c480710dbe36a437a80a318662ecc39e81331c5d1e6676686e10dca0d1c36e86df1ce60b845d7864717651dee06b877b0f3a1e643d9853b1cd211ac98247b38f66096e29d807b0dba1b7c05f846b04b6098433582271c6d1ece3d9853a8f7b14f40d847b380f61b7436f80bf04b609841138e428f3b1b84372834701ae01a46c591f11b061bd46194799a4ce1e4603d86e50dc61b7436f929104b51dee37086e5068e035c3afc0690dba1b7c6c58d630c3a0b845d740d781ae1b7403d827d0dbe097c0f280691ab6357a06bc6dd01ae1c8e05e8e9881af01a406b8d768ca717ac24f432f8dbe2ea45d98be31d95035e19786530e1a47b403480d723e2045c213471180d21b7c8f88a468e1b01a46b14653865e11b429d86e10dca0d1c326c0690dbe358c8f882e1175114be2048a42884f1b9434786830dc20b241a18dac882b114c051432f831201c40348d5f1af6358c02f84530e21052e0348d5f1a9e362c8f88d830552052a188c4eb0acd08f623580c0834f2e4c042414b8dea2e5206bc68f0d060b4403486df1abe353c6b591f1065d01a603480d7082a069a034c1a701ae01a436f827f066a0ad419886e50dc2052c329834a8297069c06b80690dbe09fc19a82c1156208f4952852b1051035e0d380690dba1b7c06b807d0a5e36bc0a58031084e02fc238833525c60a9418840d7834e01a436e86df0a5e01e40a5802f24ea14bc0348daf034e193407a80d70ca74a640a3d28f1525035e11e80d7028e1c3430e92e68c9b069c0348daf0dbe0a0c19a92e3054a3a14188c6df00f201a40a580cb24fa05346d7823d062222dc0c78e1a8623371c0c28de2847b069c188823d082b0ebc392423d862201f403486dd0dbe14bc0a58031084e02fc228823c881b070c1a54311834e0c4403486df04fe0cd415a833100ca016c37286e1081a01e493e814b01960d2c0e380c108a21934051807300ea1052326c1a700d21b7c13f8335054a016c3a088150eaa040c0d380690dbe09fc19a82b501ae3742206c1a7062201a436f827f066a0ad406b8df286230c440d380d7028e103432480f4881b0c44228931b034d0c4606b8147034e14bc11e827b050603d4700861d081908f636f807900d2052c065802f24fa05346d781a700b61b7419a92e304be0a9445e807301461cf43a08825102a1da43aa81ab0206371a0d3c0d700d2016c36e86df034e37d49a080791b5e052c01880cb06223a5491384271d2602fc228847308ce11c411e8e291d3601cc0c7875f01450c4606b81a7268237d436f807900d2052c0658023005e051c03a822d1c962ac4736861d1c520a041888237031e3a6c295c479250108de02d823701450c46228845b041a3a4a11bc05b0e8220543aa864d0205069e06b8069034e0c4455883af046e1b74913807d080e035c03486df0a5636ac6fd814b0062109c233866b1d6914ae36e807d00d2016c36f86530a56052c01880cb01b6109c228846708e21c8c3af80a300e601bc6e78e771b2e4a644a4475f80b61d0440a87550cd6377475c8ece8e47016c73d8dc31dae01cc01d87988a57035c034805b1b8a382c704846301461d0440a87b30a564aa41a6835b1bee0f041d084c50a76380a329c0d700b636bc7058e0908c6) (ReplayFast.packedGroup 6 0x15c01a51d38b06473e35b86969dcf02b405586609dc70c1c31f808d04e502762d4863b0c7a027276bc1d7047d3b4e0cd80e1021d3b3e0c092bd020d3b3617a8bae9d971884764c30d04760be2179c33105e6374a328c31d05220be2290c5210ca21bda763c30f248d3b0604a817a9d7b158c2b284eb09312cde2ff85f7166d3ae60e6834a9d6b15ac2c74eb18b761f8c3f34ea989da158a753c7010de53a8e32386f89d3f0b6436b4e9d8b1a0e663f587f8871f0e3c00f83989d37031404d4e9980a210f41ad83909d2f1a4c2d444ff8a3e13fa74ac24d05fd188e32386229d2715ec315434583960d12748c57f00693a2613d83309d0b20643604e838d361d0273dc57f0afa00d273cc07500e6188a4abc3030de506e60e481b9018124ee4ab8503127539d6126862c9ce304840ba4e6f849a0be2173c28905cd39b603a80731cd139ae40d87f89cd315b431242e9851e0c3c1744e6584f60bd49974e6180ea117c3f24e5b80ee030c0604e5780360812729d2350612030403b81768f8305fc06a84fd0f81393e1ac83e92435392e02880989c8b4b94953835b089d390e029820a847b0664063823c9c7b010402e8e330a5638de94a87309c6705640404e2f8d36082a714c5810c55389e3a28349062938962188e1f808a069a70dc03f0782385e1d18e15884601aa709c63f089938462c086609c1f13ac2b04db5810236d40d64e0d831a0aa40814da58b3e0e5a39ec045086602122e8c6351b490b3e1fc82ce8b9f162439e43658062037406f83b70b9e174434b436386ca0d8c34b4e0b8ab21252703c35f0721380e23483b09c030fb490d4dff87d60ec26fbc4570fc937d603181a1018137ce2cf86169bd300e41e984331bcf01ac46680829bc718dc3184ddda52a4a126edc57b0b45374e1988333060a374a6ecc53d0a65375617080d70ef2375400782429bab0b840c481389ba70a449114dd1864203026d6c1a51b59373633186611b9316043184dc78a92121a6e2c34f0741370e06c810e9b7306b40418db5a5be1daa6d6c283241136ae23a83b49b4b15ec3184da18e9a1cd26cdc35908ea486a692c72b0e9a4aec692806a9b3311a490d4d6f8b3e35ba6cac26b04d21bca6c8c5ad0c29362e1ac921a9b0f13140844d838a9612726bfc4b301ed35ee91582049aef0a0c3314d73869e0e8a138c63904dd09b613886f104d935be1ac83eb072935ae3e384869acf013c06182691ac705bc04b4d5f8c6e1bca6abc59f072919e63ec86789aa714f42784d4f818a110c04d4d4b86b20e526a3c63904e5349607b84cf02090d7e1af835d0d2d343e027826b088e026a684c2830665310e0638496859f1b4430a42c7858e1a24167477f8efe342418a423780ca08da3e0c0750f812f96038928a9357007c90141a780de069a4a4c6a5263d22ee033921482a7116c0a9482d80e622ea413c5151291209622e92be903b01bc4d548158d32482a409c5e12449204636f92288a570604295480d88aa389215bc06f056d202e03491f09003014c10247ff87ba48723fec69923fd01ae02d806a827301c409c408580de021211fc073047d04ee038813a827b01c409e43a580c20e921d1c061074502060378080882301d420843a180c20e821d4c06107510e9e03083a6842b017c10a410980ba0422082c05d0209041e02e810682070174081440f80ea103a209c0750825020e0378082810f01bc043424380e6090a120c07304811fee40e88108fe720743f947d7903a1f5a3c7c81d0f1d1fae40e87ea8e1f2054387474d902a1d323f2c8251c0d1c1e41287068f7720943fe47a5904a1eea3c4c7a50f111f663f287d88feb202c3fd47ef90161fd23dcc80b0f711fb640587ec8e2b20b438a47e3905a1fba3d1c7a30fc51f363d187cc8f5b1e8c3d647e18fc220023efc7ff0fbd1f6e3ff87da8edf1ffc3b7470b904e1c2a3d4c8270f5119e640986788e2b203433c40158e2a0052387c70f00291c2e38580148e0f1c1c00a4be385c2062418a4bd381aa2f3602e929a8e7f05fc39f467d88d219f25d9c07b245d2ebe03d923096bb1a6490246db8d321b6a594c0c723f9107e03e841e813b01dc04e409b80ee026a2d2c69b0b490876032821c884301f4210442580fa1092316c6dd0c590896032822484430194110421f80ca087a111c0650445097e03d825e84af01ec12b425980f60962549c07b23c50bee36f82fa8da71a6436946318dba18c21d8c0670761043e031810e813301dc04c409780ee025a2d1c69b0b4516ae34d85aa8b4f1a6c2d345a98d3616a2317c6dd0c5d18ce36e86328c571b7431546d58d321b5236cc6990db11b5e34c86d685fb1b7c17e42f98dbe0be24a7c079239d051603c8144828701e40a1414980f205221d9c06707650ed603383b48e1301a438448bd86c2483a441c0691b0520d60348d7e905301a46bd47c580d235ca3d9c0691add1e860348d5e8f3301a46ab476380d2353a3aec0691a951d560348d468e8701a46c347418c761bca39fc071019e053c09c473d8b0e00d2399c44309311c4631f826e8c9b1c0c18391dc876f019c1db452f833214ea20ac8350ec50d263f087a086830d243758340881717fc8ea41ef8f461f1206bc8250eb9028e06b806903de35dc6b58075032649f40b0814d253236bc0348d4f1a8e352c02e818d0082))))) (q (q (q (ReplayFast.packedGroup 6 0x22b699c82309153128492246d780ce1b5c1e383d320d91b5e0338f1307763c42271c3c707a645a2179c6b505aa2592178c06705e246f41ef8fba85e30f1c1e28fd484633e94178893900ca005c0128fcf22aa08a4118918b223a471c16b8f6904150bc6033806500c60bc4380924305b23e9489986d722f6429435988ac85e3138c35a80b7016a019403182d7025a0b1c166920106620bc417944e3927211f403384e31152100c3049354915b130445648a989c624e40338017004a22a410588d107860f741138f649153019c7b487ff1152084c48986b326693da63028f69090a4d22271c93900ce01942718f7d21163e948a4508b88fa019c48484030c16005c012820b00ca018c11988dd0982422a70dc34f1c353df60328fa51ef9138e49c847d0d76019c0328063002e00949ab84030c16082c87d84e31e4a130446e44e3a1f6115499e806500c608cc84584c109c61f6c95c50fb80ce01947ba823321f54d5e49c8905267b019c03283c307ba3dd249ccfa5127143f60328f79046643f2484c9091216133c4a34909899a1364484494da67a4d5c302894ca6af4d2426988aca67b3da44a6c22d12993da6302860b2679253600b80250416089c7b4894d26ab228c10988eca6a73ad499dd2850539253605c80a70c12127249cc939267601948aa894d045a4c8a99dc939129a4cec991806300ca08b484f53518f520dea9a4c8af0426257a99dc94d098224e4991806500ce08b48a4532380ce018c7e78f3509823eea4a6c94d05b223724a6c9391f4a018c0338065231645ec852913309824c8c35986b5115b253410988aca647462c033917b00c6429426086d70e0223727d2c0b9016a14e2708c0631e6a0aa47d2493992721b4405c80b509de14e4991493992720b649a449399c2202d405c853909de4d4449c88ed11a20e7c99d4e11817202dc03380650d66176c70885dc927302d405c853926a22594359933b26720e7c49c533989de4ce29a8c06722f5255e36f8956a69f192c37b4ec186163b029a6c301068d4d26473850911b14d1e1138f62a68b01947b89341846643e299ec8a90426244a99dc9470a1224aa99cc90b0a12241299bc06700ca17c41cf914a9273257c2848938a66b019c03293318af2176a882c0671f1e08a4882532f80ce08b47c7532b802e00941055323a30e4c8605c80a709394ae639687b5078e4ae298fc18306294c6e148931986060bea98bc34f077a0e82989c7ab0f7d0ec623b83b0a55b173493347658cae16042ea4739887a04e61ad841e801f07b410e400385c21d9409c8003001e1ce23b2c765255a1e0439b882d000a0202987c097261b0c14379413d89fa04f2983c07300e23e2c17a8f42a60b030c0b18096a6030da434b52ff814e02941ad805500694bf603a861d03ba49b20e7c1cf0922159297dc30b02ee05ec06d9252a5f306e42b246518602194297ac06325cf073409352e38dbe0c04379521f8e06487a970c37725b715b42c652cf86ea17e42c652cd8be64b343f6858f0ce219d435f924b05414b363c3881f054219cc35f52cb8dba03d4141865ca57f1a7c35e52998af24a6295ec57b048e18b295bc6e90832112a74ec6470ada3a7430f52b58c8a4abe2b8861ea5570c2c31f809504e54a961c1838b0069372603e807b1b9145ce8b98f9b078245fa951cf7122520f04895529f8c7a09ca94ed121225a187489b529b8fd6201a4bac5ed12e9259638086d4928325942848940a533181c2d15297890219ba948c02b04394a3e27686d6a51712342b35001a3a21be2411c07d00f6174403b802d003218dc411487b8c861be2424c86f10f61444424487ba10a142443d4823889a112c24683948f130a7c3c488230d813ffe34d863d0de53fe67ff900105c23fe2942c7ed0f0d4a0e143829ea4f301dc03c8178a10b0c2403b80792109430e18791d49ff301dc03c8ff9200143066e6862ea08b4ccc3c48823217d400e2b6858e9fff01ec7ff900302a2055482250039ffe01dc03d8fe3029e400a85fc5ff0d7d42160e58176a07f17dc2c7503780ee01ec1364ffd803200ac1024ff99ffa0aa481b908502b23fe281ec0af0052043a7fec07700f242fc81e81591ff93ffe03b807b00f23ffc8608159207d40162b69004a08f0064015820aa00b17cc2c7500180ee01e480290008e371a9438d5005a4f2411c0aa9004a0034004861471b855e1b0438d8822a503127422548cd807201ac46682b6a4fb01dc03c81c502ed41063fd8830a00341040ac9000a4f3053c0a88fe6a4ef09e40f5821ea4eb014404d41f183e207cc34b527180e61d12933c1e3043d499674d830b013137fe1ac8dfea4c703548fc525d80ea11743f25259833a0bd40a152558d4e1be2923c197018148d623b83b4a463079412b522fa646205a915c5f30b2624868ef86be8b2315b42c848ffa45623fc1bb8920a4570de41b9890c9cd739ac31052298e3e207a70ace15074148963198637083d487606380c31fdd485601c920f885e020a905c4fd081d1ce604087390f09398630e8410826b061c06a81388013117c30e842f01061cc43bc87a50822104c00480131cc204d4121520988a647e26bfc0491afd481603d827b0181480e31b862ca3ff09fc10e474b87ae12cc035874b01ed47f60739252a3f301748fc51f180ae478e2cf820aa3bb) (ReplayFast.packedGroup 6 0x445c26183cb079a019478d822d22ad43fe116909c9e373c6c48b911709860f2c0328025268e4d9c11990fea68f08b488b4801a50a164a2a8c3b926dd130e78d84c3122e445c2a8806710024dcc1ee934722ed4dce033934722f1200688b891700ce20049b8c06526d308b48a3535d8ede06c2400d11707c20f5c2618f1b122e154403483b900ce4d748d08ebf20561bcc0338065229608a44009118a05702e4053902aa6cb08b48a5535da22e0f5c9ae806700ca4d7e1169138a6bb3c6c88b802526ce43ea8a4c023002e03fa87dc22d21f515460329149078e0f2c11691550aa245428a4c06700ca08b48a4855120dd4d669178210a68f04742b3533d80ce3e3c7ca83c31f254c8e79f92d18606050a8c3c0671f7a0ef47d851818d6e0b6a8bdc0671afa35c41de8d6c9003008c00b802510020c2c07f51179e36130c48b9117017202d429d516fa5d24a0a88dc027002e1a6c1ca51179f2e4c8c86991158e062372869c11d0ac540ae2208498922f130c78d902b122e152c0908f96922f3c6c81590d3222e245c09083bb1f1a0ee40328f711f32355c9a3493588aa016449a8f8500e61f9439891150c2e02e40538027002e18ec31e809b08423be47d4842f010924d605b8025126a096488ac6350c2d24d631e8616922f40ac88a8f1a91ff23fc48b83751269445e1e2911582423e4a869d02b1e36019c0908f8ea057130c78d90d32055442605c80a708721262869c3c107a60db403391090a96434a884c06702424d62815c4c31e360ee403380652056152c0909109210245dc2eed12f079a46246ab85dca1030ee40338065078e4202884c4e322d543c60138017072a18ec1c8502ba056048408f90f0a057019c81590d3824245ea815c3b9078e44242ab902b024245ba852c4990c76185a815c06900c601640138017072a0e4434d863b085210dc22186f302424d5486990a5230240ac0c392d0a21304848c344c3a48a130a882c1ff113541761dc84f08bbb08a488444c3a0ba17741188963077202e4053893109ba44142618fad07764da2261c5dd0462258c49884dd220a018c799905d0772019c1b6932110261b0c40c87cf096e130c4a351058bba08c44b1893109ba41741dc80b9014e0f1c1e6910526be02e405380651aae446a882c3c1078e0ee405c80a7093a469a82ec5dd0462258c1dc80b9014e019c82e893109ba49147dc919f07a64d92841c30b10f141c61dc8616a0bb177478d905d08fa08c44b18067004a24c426e908320e241ba841c3b900ce01940908f8f210344ac1ef917d1aae441282ecf1b0172029c1dc849d20b941fe40c9079a4924a0a82ec06700ca00948bb91451f6e048482e50719f724176828936704524172837c06700ca451c99e9144a0bb445c1ee9114a0a341441ee83df237141468d983e123693c6e78d80671e26414483a83df20f61b5c0329057077241366ab8229209941660138017072141460338f1b20f2018c82e904f87724c8278dc3b90172029c78d83c7079a0f2c827908120fe360c841504f9e360ee4828932107820f1c83790592656413a82cc06504524162828c3b91e360f041e3806520a241c482c935d20dd41c6031905d8a96154c093505180ca41748388d57045241429b7c0b9014e1262968c45b06af054496843558b6e4b2496183a900220d5c1aa92f705560a9c35e932f8e2a205a7becf1907863c5a78dcf1b00c63c1c78785dd1efa3c240918f190786130478b8553128d3df678d80630352049c92280630352049c2a58f170dae0ee47be8d571e173c2c03282271e1917761dc80b9014e14f424285dd265e127478b536b8f6a4b0c90b92c900160412997c53d04624cbc9b5536d877e3eaa9b5c4850bba0ee405c80a726d612747c9536b8242177405c80a7077212149b4c49d1f914d8e2bc85a4a6c3089c7bf535b8c2e18542bc85a88bbb17749b0812126b5446e24e911b22a14d869b183cb07824d842ee8485077202e40538065004a12748a891a726ce446e114911aa6cf167c721536384624cbc24283b90172029c0339364a6c317749ad8485077202e4053806726c24d8c1f0812126cb12748d9536384624cbc033812123714d861e583cd0bba4d6c24283b90172029c090935f893a470a2eec485077202e4053935f0bba0f3424e907e8d0b492415145dd890a0ee405c80a700ce4d822ecc5dd0d0a17629afc485077202e4053806726be4d8624e9074a6bf12141dc83c1264241bc032905926bb355c114904ea6b712141dc80b9014e4d6c24e9066a6b74d7408f8485077202e4053935b04624cba9aec063248a04b29adc49d23094d668bb9357878245aa6abc027002e355a9a2c22d26894d56011801702d203fa995c59f26554b46037803925a124e60ac8938a67319dc33984c6a66f1a7c37b4ecf85523b3a997c4df09a6254295cc63f012a113a922c3b9238f08c427851bd86a6103a836c979103136866d08eef02aa3ce26d0c159029e3bb249cc0831b4203da456c06f00ea20fc77b843d1f210bc642191f8846324e411882f10da222b4033806520da422e997912aa0db0ee40328027002e0f1c1dd8f711f1a0e542cf93469fab138c7c74fa580ce3e3c1e28f989efb019c78e83c51e253da603380631e6e0f14796496580ce3d741e28f529227257c9a4933685e324e44568fa505e1)) (q (ReplayFast.packedGroup 6 0x12f426984d70462258a08fc3b90172029c261849d06ae047c03386d71f1e3e341dd8f928daf047c1ab86d6928b019c7a88f5707763d4a456c067115a3e9c7db83d11f7922b68218fb107763f3236bc8ad0dad24761dd8f788ebb3bfc1dd8ef889870d5c08f875d098624744a2855902423c22785c5151e1524762618357023e1d740338f8f1f1a3d341dd85591f25130e7868357023e1d7426183b900ce061448e832f1aca3c3c7c78f8d08c20eec1a78f931e263c5477b8f0702e2452278ac05900de1d1a789c0671f1e018c79484c508c202e405b87b7075216b42db86631f3524761ab875d00ce24740908f129e0f155c78386f29e2302e4053806700b2126421484391f6a11740d34f078172029c2228498923b130c28a81a90eba047c1ab8f171e2a0ee403188ad1e223c1c1df84c51e3a2474785504b80b21d1a306c4610352145405c80b70f6e0ea42d685b70c1a198c7eb504980c63cac1dd8f30a0870f149b648ff877223fa78bc11f06ae1d7482184c310163c543798557128b048436bc6d71e2d202e28a80b9016a018c01380230ec64aa492b84c510162512821c1211a913c2e3748f0b0ac940ee361894ba45219ba48ec6990da21bfc7d8874312560ddc1b9894b0e822472306c0b9014e1ba42b284990c7618327bec3b900c61d8c6a68f2b07760efc7988f370aae1b447be4f1580c640ec78a81211e0d40ee1df81211e213c562628461030a3c54821903b0dde1b943788059002e009436881211dd20814037921f0eae0b6c90b82a5020d410e00b802504d2081278ac6f107723c5481dc1211e393c361ab875d00ca3dc40908f0c9f4b01946ae87a11ef90d5e3ae806700ca0d5c116912b0242415a7becf0b0de53c56368935a9e1702e405390a49d9f207c36143578782047c1ab80650e3308b489443578eba047c1e08065024208b482a411f8772009c00b8391023e1d74090835687cb018c0c2818f1e410d5e261835700ca3b3c78583e50e320f34116905e8e33063c230806500b23c5c7868f7d1e3a10dc2d98f150e3220921f2c4c306ae1d7408f8ecf1e1613141b684cb0bc21b447d283e50f72207c36189509f4b1d747d2811ea07308b47f04fa58da20ee430b859f00ca08b4119904a9e17018c7838065045a40e2767c357078e0f1478e8ecf0b3e3c2a7bec06f00ea3ba421e8f149d9f0d5c1e3811f078a3c743ae86d120e10d5e03383571d9e41d40338f1307be41ec1dc80671e26019482690569d9f047c456c1210eb908ae11586c286af047c3ae84c30772413c09080670f8a446c81585570de61564013801720920d5c1c845dd816a008c929830502890d5e0338f1300c640ec0c7853d016a01642148437088641cc7f5807508ba00e41ab90430bba49ec0a68db88bbb019c031903b00ca415c02c82dd05da41ac1548e26823f0ee488d875d098602e4053806700c6009c00b811f20560e4421484370886177483290a322ea40940c7845d093a019c7c7832f00b215642ab90ef0de64d541ab90ce8bbb047c1dc8027002e0e4421b902b065e446c3ae84c300c617747878f291f22131499085570de64d5479d84fd128917762618063079a22b485384c50bb922b61dc84c300ca018c6ab85dd098a4254114908c8bbb24ac281894486ab3c3c83283c720cd047e1dc80651efa047c2ee8f92823f130c7be84610772009c00b839108521d7428a806500c60f1c1e28fa51e1e3dc479488ad023e063c2628f4d0a8a416c2b286cd09960164767895106aa254a82dc063222e3ca27bec06722ee019c8408f8e9ed73dac7c783d722d13dae1e583bd1f191d762618065004a1d7499e8f7d20de41f478d905b1f923dec1dd8fad26ce089c7b5505ba0fa14541e184bb20b6251c08e9372a0fb019c28a80631f6e3ee47968541097a416c4a3506f9e3208b4837505b823a158278cc06507960f1c438c22d22a11d76261911507721d74438904f07820f341e5822d0a2a02e4053806500c6416c84e913d22ae3c64262907ca22b130c3ae8871209e14541dc80b9014e019c0328063222a451c82b909907ae0f8425e8f192272452c83ed07d09314456116875ca1a7493435f508b816e02d4381833290e31d74032887120ef08b4898487180ce01941e5908a8ebb130c03380630eba3e3c7ca84bb209e04b40e688dc8ebb413c2618515077202e4053806700c61d747dc8f33098a12644388d7d106a41da1aac3551db91d7626185150eba3c641dc90d3222a446c815917b09760f243a19077a0ee23728bdc3b9222a446c03380630f8a3cb47de86f3097a1bfc9a3511580ce461c1e483d51f4d434e28a8f19077202e4053806700c612648bd87c51ae23cb425e911521a545ee05383b90172126428a8f1909760ef483e917b222a1ecc869c6f310e318fc438507d804a40ac9b3844304ee21c278cc6eb21a51d7626185150772019c031875d1e263c3c6a48f071e3213141de8f112056237405c80a7093a41de38186f3067a158a7bec0671efa41f483b83dd20e941f61e583c720f93df60338f7d1e254dce2a18f56a67b019c99e9373079646161e39184a6e745e49b7c3dd22ed3c6e033891710263c6c1e18fcca68f17f44a849178796245a88bc4c5128d3c6e03388131fa1245e1e383cd2385130e48b911709860f2c1e080651e3608b489e4f1b922e) (q (ReplayFast.packedGroup 6 0x3eb43d186cf031a05947d146cf819a0164959806f00ea3c047e1843d20b105961dc81df0a523f241dd8fad1086061c7a281650d9d1e8e0ef85291f92193c08f80cd08aa1e8c0328f7b016a0a941548fa31a1219ac7e948438c9e077c2948fc9023e033422a87a3090a239a3eac2a9031a4aca3d1c0651ef6016419c8fa30552063495982d3107114a60ef811f077202e4053849d019a02d40538023002e14f42a98fcf031e118426282a70eb607143d1885b0a5205147a2815509fa3c047e1843b01311c66343869505a11b3e87881df1f92115403388131e3635f40328f7b106a047c066864f0de61b3c2aa8fcf031e1314421895112a619ac97b82a923a9193e0ef811f00c61c6479480cd0faa3e4c22a864f031e131403182f11e51193e327871903be1f547c983c5267a01940318f970a9e12141188963122622bc163830d1211244e118896300c63ca40328f71055224269ac896690430104037818117260c6a399c0b9014e1cca38cc1df0782019438c882126564d12422c437093120860ef83cd00ca1f6611691348fab193c1dc80b9014e386408f80ed00c604aa153c18f098a04120efc1df00ce0a9c032822d22550a9e15387d503be019c03288210fb20f849b2482d804e005c21b839090434cac87d42a782460a9a3eac1df0faa0a9a3ecc06726e11f56033806502464da4033806507ae4d7a3b0c76107a60f648da4761a33a0f7c8d044c387b23a82153c1df054e0194033822d21cd0a9e15381df00ce019426181df0772019c03283d307be43ec11691391aae452a38bc48510b9193e08f80ed00c60492261c22d22890d5e05a80a70046005c0b592d1012d0a9e153818100c6019c0c290b1023e03b4827833d8a96049a153c3b90172029c24e81df023e03b405380170f7a1db419e82a724ca0d5c04b826921f50d5e00b80251d82081487d42a7854e00ec03387c5077201940318357213239440668d251e0e451a1abc0670f8a03b41dc806304520d5c0338017004a38bc716433d83be047c01d876b25be0ee405c80a709860cf45ea8082867b019c032833c8987019c0328159067b08b480842a7829e053405a80a70046005c04c8443054e051419e43579e0e049a19ec0670f8a0ee46fc90d71e0e0f5c86c42a7814e053400b8097029e02d40338065004609a41818143218a08a486441df80ce047c7c781df054e3d4c19e853d00ce018c7968181019a041495d876d016a008c0d6814d029e051479f433d80ce047c7c781df054e3d4c1dc93211f6e019c0318f2d03020334082921700b2121423f88450ead0c6e0ac808285db01cc0ee870a8557010404142a780ce0a9c0918fb8854f019c1dc892b096613747d382a70556018c26580ed024d0aae87880671ae21f1415586f3067e480437f89508557019c0318f2d019a01947ba80b9016e02d401182ed020a1d4c3ac92d706921c5c1558f3f0286059416e82ef1f3e3e1c154831b03ba090c10a864f0c3216b43328fbe8557019c0318f2d019a04143a992df004e005c1c8842900e20aac77d8e9908863ed47db845324c50aae020815501050a9e1dc892b00ce12cc7d384d900c63cb406682a70556019c0768f531e1a05ea155c1c512110a9e1dc8027002e0e4403380631e5a3a6422180951f6a3edc03a845323f206040c38f53260a3cfa0efc11f00ce018c7968f8f01da0ee41ab84c31f6e077c7dc84bd099e0f3c7dd8fa70556159c153833d1f3e1d842ee8f3e8ec3019c0318f2d019a01947ba8e0d0ea61c743b092d7014e005c3ea8efb1ace025c1328f651f0e075441647d58082055407b476180ce018c79680cd029a05bc07b80411df50cf619e8067016e02d40b28f3f06621bc403380631e5a03346b887c5014e005c16e8303261e3bec0208155026a03dc1b7c74d0ec1059605a802302c90bb603380631e5a02d4011818d030e3e7c79f816582ca0bb40a142a780ce35c43e282a68557018c2aa8126854f43c437941df8996019c1ab8f8f09da048c0ef811f00ce3e3c1ab81231ea6018c79681810a7a03340328f7500b20aac0d6876d257614ac70682a5054d0aae0ad811e854f422c7cf41df823e019c7c783570a7a3d4c2618f0d1ae21f141dc80a7002e15943798515122643c42f08fa703be05340ac8efb013218fc04b41df823e012403380631e5a06041ab853d019a01947ba8059035a1db43a692bb01ee14ac250836f054e0aac26387d50fb2203c41081df0d86211c3874f0d80ce018c7968181019a01947ba80b7016a016478681ad0eda1dac95d92930a5638341528f9f066e0cac16e82ed0e7e3cfa786c06702b23bec05a80a700ce008c00b814d029e4c8c04b4db982b236e2784c017004a365410244c38986244e03386011f791b2e03181268987047c033806306ae130c7a980ed0d96049a36bc04112711b2e2f0811f00ce11f47c783b909961b441f187b9103e1b0c36582d311e91b2e033854b1f761b442ab80631e5a06040328f751ae21f1445f82a91f3e1b2c78386f31df6010478846cb816e02d419b832b06062212261c06700c63cb42a985591f7612f47dc4357877202e4053849d00ce3e3c0318f2d06ae3ee40918f530772009c00b8fb70986151436b86d10d960b5c4568395266a244a36bc06700c63cb41ab905d1f71130e03380631e5a0d5c9228fb886af) (ReplayFast.packedGroup 6 0x33417884c50c1a01d40388fc51e8215341ab86f28c1b0604066805910860cde0ad81ac85e30604178432b8da213c2176c11f03be193c0b281d9013a0aac09a83b9090a251c26291c6826b048c1dc8059004e005c19582ed1eae04d4214839085db0cac1dc812320b210a402080cd00ca0bb47a481811b72142449c42ed8772016409a8f5508b60d4c176818f1eb6152c8e342ed80b204d4020807f00de033401192b30d9e0aa496f82ed1e9e020c7a5814d24b2368209ac04100de03340c0813506350cae09180cd077202e405a832b0e663bf4777807508b6211c2628ee11e050cae0918f57077206047e0845b00ea033402c8847108613143de91c6855702741dc8027002e0e4404e843d077220b40ec81df00ca0aac0378eff1de60f147828d57044e3bc2155c09d087a10a41dc8165105a0764327812303be047c07680b500460aac7ab8eef08aa0cac0c38f390bba05ec0a2432b808201640d342ab813a10f421483b902ca20b40ec864f0246047c06681df016a0164011818105563bfc2428843035a05340a28da08557060408f80cd03be01640ac82ab026b4b7c367409d83b20594327811f03be027409a904f024620e419b80cd0a7a152c19580490aa20604214843b0c1a11846dc8f028c1b06040668db9107e3c0a195c18106563eba19bc0cd07724c842a58f5b031e0cae230883c826b077c0b281d9013a20e43278123023e03340328059026a0cac22d83371ee63d447ce81810f250cde066806500b20cdc7a487d51e9d0cde0c083bf019a0ee40328059066e3dfc36888431aa606c219bc181019a02e405380592566211c2628d831c210cae1dc80591eaa060442181b10a7a4c8209ac1df02ca076404e88390c9e048c08f80cd016e019402c802506563d547bb8fa903020d3c02486cf25264b7c38582ed03aa3e247b383371d9a095c7a082dd029e04d219bc2611c663bf2195c64f1076077c0b281d9013a20e4091811f019a02dc05a80a700b2005c22d83530c1a1bac377833710420d5c93284290f82012442b832b054a3c2442c87530a562f4c79c485980ca0164976870b0822186442c885b03ba075c7af485b80ca3dbc0ea8f6090b302dc012826504b1215e37786eb0de2029c00b8303261d1f0622d80cd017202d402c8f511e7a06040a788430f8206b46ec8fae90431bc441c8123019a0ee405c80a7089a125c2a588211f5e13147a88847830247e2410c6f1089a17744104841840a16a2410c0ed1b4205cc42c837310ad18360ef864f107605940ec809d1072047c1dc8841264220ec41c81230a96155c276860d0302063c7ad460d908e1bcc22d83b90aa210a442d83bf0c1a3d747858f5a8c1b01943068fa51efd18361a9845b00b220848258f03098a183242dc0591ea2208477c48478dda1a6c6b6844d11fd210622d80cd0772413c2a58f071b0220fe0c7883d898a47e241dc0b7016a4c2c05148398172009c03a88392552052a41cc8390eba01d41dc80b9014e20ec21d8d751e0e127241dc75d077202e40538497107e3c1c42083731ad920e63ae807500de0ee405c80a71a8a1d5477e9109106f12743d1c5570de51d76038806f00e602dc05a8023004a1d747768ef505de095c18581428ebb01c403a80a7002e0d5c932843b1e811b3e3a987a324d502760ef81d902ca193c0918945115a1b440c0811f019a0ee402c88710eba02741dd84850362210c03980011f0a24d45c5935a813b1b3c09189450302033405a8023013a3834154875925760d243b6931f03560b740a6814f02863d0a04ecfab00920d3c45686d1024625140c086cf208603341dc80591f4220f4169833b0c2e18542bc809d0356210c7d08071108e4c1c41c8837129220ea04ec8291af2029c00b814d012e365404e483d8302033402c883d108606c40d5853d112e216c7c582ed24d524263c2878124e1225e011814d029e49647a1487183be07640b2864f024625140c0811f019a0164037804102b2210c0d6853d090a3eac42d87e510421d241b980f690b702e405a84610a723f2a421c76d0ed24aec3f287a3873a0412367c065123a3dca0edc69b243d07660ec81df079a0f040b2864f0246019411690e921ca4cac11990dc83b308b40c086cb03be0f341e0811f0076059406683b900ca4c842a5855709da07640ed82a70e6644fa0edc53d00d2029c032801725761db40d6814d0132025c2228443228239346ca935a83b305942a5853d0302047c06681df00ca0764807913f02b2377415341d982ca152c29e81810996047c06681df0772019402c8027002e0e4421484370d9e1e8c6ab8db92026405c804845b06a6131415389510ea61d6c36192ed0e161edc40c840f03b6076441284f90d42203a3d1c0cd2032456c18d8e37054d1b3e037807520251b2e0ef83cd078e0f041dc8065045a454c87e8d57227514a6255869682cb077c032816507960f1c438811f01da018c093811f01da14a497a855303be059436581df0796019411691548d97131446e4529877202e4053849d03be3c640b2c1df00ca05941e184c10a523c6c7bc86cb128e137c0ef83c30c9e254416c82d712991b2e0ef8165023e130407692f511b914a608f816503be1304294904f038a216c260889701e224aa294c0ed0d95059608f80ed00c6049c0ef811f077214a47e483bb08aa)))) (q (q (ReplayFast.packedGroup 6 0xe662fa83989e270d9c0749213254d3a9e05580ad1d4d3c462ee86c09e1b19d43124f0ba54e119c2274f098c8e147c1ab4f078a3633da782c3071bb11fae3fc87eb25b52456023891491a3011c4684f03a6b616aa77fc02f0062097c05f92a69df702ec05e8ea69df304c41734ef5805e494a779c50118213bc614382a09d9b009c7664eef8d321bfc3794eed89aa332a775c1b501813b3605c92a686d30da49534ec788fa19ba04ec5710d420272758c47304fa3a9a754c36906b6168a0f9c1f303ca1692753c25f00664a9a750c5e91bf6322e645883098cb134426e8c649d2717f435e4e37870e4a62719c2cb1c2b066c07081449c23031c24e4e0da0da1b0a6f7c6050af237ba704c7f71bfb20143374dfb8d4e4d3a6fcc56d107137c648e82270b7537be35985d499d7192c61f46858c9633aa26fc4d509be314a2eec68510310e662b6839925c114de29b85dc863317ec18c4ded803e082a6eec75d0259376634c8ea687330e643124db98c8a33ba6d2c6470be60d5a6d0c1e50b51360e2ef85d70c12486a6b3c48d09d2157a6b1c3870b51355e3238edc9aa7015c2274d25a0fe472a647c38d040616a2645c81b04213226325925498cf0e342274bdf85a60b1a449c047112521560238854920b011c4824bb38bea4b82590c3f916412e4e0f5827904bd2c861f685d8958b0fbc2ef860e955f036c07f44d989b2136c2668c6695271a7c3528ac493bb136c2668b2092cb178c9a949538d563b1a4a8c0571b4907562f181d4929b01bc964436588ee0d9232dc47d0cb5077e31c81de928b0f34821413d831604f249cc1c51d5124d60208e3289ff129427f482580c2209240ec03910390bc622982f08557067c1554931833e051218dc041063524ae31c92bc923b178c75a4917834a3422489c0c524c914ae02e852a8ffb1bfc3fe487180e21b7403a8dfd244e37ec0398df1156237bc8e68e090d161a0c438490f8dbe052401886dd24f602f4953819d0145202e05a80670f8a02e4405853b110523fe31a8e928793067c1e448ad84f22a4a44bc07100e60b9a43bc27d018121c62db85df1275217623a8e4e90b70bd41a3485981da0a8a42bc1cb0ac9210e0f1821c907f13a44878379120d20ee14882c8907307fc81f482d805e006c1054821a58e00040068e149027030c6b147ff83c608823eac41f0ba11f062bd86350b491e4e912862c8f1f21dc035475d9b8604ba399c47304fa189c32f471783ba0852385c05301fd1b2e28186ca8d9f460c8c8861d22b91b2e288850f13b9197635686a30d52350232dc3c70ec1193e3278c8b0c8a323a327c64b0c8e3222306c6b70af2175229bc5371025177629b8fcd0ffe3f422a8caf118b203c44e94537922e41421f2c6010bfe32121e4c0e924a508260f2820887631a5c1af83938b0a00d21abc69f155e1bda178c3510856103a177c5c507610bb60f58bb2855711c429b42658c6e161c20d862a8453196c05f865c83bf093413741d98c961be4418878f0fe60ab433a85ba83ab15ac75a864b1d6105be0288096823f047c49884d51255047e26d84d1128d027699786be808f011c04e81df00c6019408f83cb21fd047e03180651e663c941de83c91e563cdc99581d4808f018c04e864f03be08a4023811f02463c8208fc3b90172029c24e83c700c6048c84440478452018c04e81df0772019402383c7264208b484d4047823e0274031816f1dd605640d48047045203b41dc80b9014e05ec38b849d1e6105be04e80630452077c08f904f03b23cc4242826502de056c42e42659ed2018c0328f250772009c00b83930b3e07561138f2282df02740318229209e3cc4242809510f1011e114809d03be0ee405c80a7008e0db41e0849d2091011e32782290246018c04e81df023e0ee405c80a700b20aac79082651e56011c79884970e6610a421b8eeb1e5e010422d85dd25a63c7a023c09d00c6019479281df023e11547b4848526563c8c02381d505da3bac1ab816f1e3e0c2c0a7885c85db121408f815921061c5a155c06300ca0f1c1e6904f03b242d484d932b055508a604e81df023e0bb417783cd0782152c2ac806500c60bc41f28185217642b484f932b045242421f2c06300ca0f92178c55900c6019417883e5845a421a178c3c10772019403182f107ca08b484b43e580c60194399822d1ff50bc601d853d1b7210a42a842ef85da152c2ac8063013a1d8c32781df023e0ee46a68f211e6a0f9417787a30c1a1d741788eea8c1b118403180a7002e1ccc93283571e5610a421d8f1f069e3cbc067814f09fa103c943813a85e3018c04e82ed03be15642a58f3507ca1184790811f0082056402c8dec85df0ee4378902b1ef905be13280a700c6016400b83570136025c78f843d02de033c7978f2106a605fc5ef4265816e018c012807300de01c47938eeb1e3e0994177825685db018c04e86cb1e62077c0ec8f690772018c6ab8f2300c601941138f24855708a484741d980c641241e083c7215505960b18098826b009c00b839121e2112a04ec1df023e193c0b281d9013a0aac09a806505da3ddc242807500ca048c3068f4885db047c0ef864f02ca076404e82ab026a0ee409182ed12ca355c1138f4685db0ee404e8027002e05941768391023e077c32781d9055604d423e90f1089614f422a883b2236) (ReplayFast.packedGroup 6 0x3cfa63eca810a062a5a37ec80510061fdc8e886f70dfa19c47654c67900a200c3fb91d10c463b247e24c578a12142c57d4b3d961a143c57f4b338c8e1aac37b4b1988e21082045c08b14e329cc284850b14e129ce540850f14e52bbe140821c9083075c387877d0f0920ee2bc85a68cef329c33b481182ea05e4061809a8f9f191c3374789803a00cc1c84677992e142c2808c948b931a6c2bc91ce89bf311c2858c56896f39ac35f447b8c76024463343b18d561be219fc63b003e02441c68f0a83b31aac0ec422b845612da19dc2870d4a0ab214fc50908f50a663508b3c852f14242818c2884b302bc807424f80ee01f405280b3250104d648285091e31022e408838709e2402412c8c7d011604d418e833b053d04d61c68387070a18ec18284d9049e0be417e8297053241440b39213014e3b3424e8134853f070c14f806302590a7e0e1829f00f202bc05880b31ca50a7e1c683850c760c141279051067e488a12cc53110220e1c26984f1071a0e1480483050b3e09643828aef163244748c5833b09b23a5c113915484b31784408838709a613c41c6838520120c1463e883b0116070c12c833b09b20ec4344869d05f20bec11d8167053d136603c802120b1134e42084d909be134a14fc29f0b2b14247b0429f811603b431d881106da0a7c225847d0b2a34dc68d8d350c8e3e8424f45958d8220643e78595096e19dc3c44595999233846698f0919c90a7e2038f611f860a7c40c86bd08f7140c68d433f9da604b212cc3410642370c096408b8c7620441c2838d060a49e4045824f107631f4804825906760be43498297040a169212cc3051665093e0f9825881170c1493c883b18fa14c4408838d070e0e1480485950b3e40fc19f833b02ea05ec74b813f01163a6422183b10d121ae42e185c905f211ec1278258876316541d88614a07f2044182883b18fa2cce1c384f116650ec679f9055004612ac1d84f3f805e12ac8254e9780ca0bb4682d05105f1093e01281f5049e03021d8c69b20960ec4909806500ce02dc33085de9083341479f88409b43140466d4b33838605d47698128907718ec63e8811070e0e341c283050522194459982ed10761adc12c861503e5096612c90549a0b332467184d718ad31f63829008966701e40158f8a908331f42678d049023402481f87050c7621047858077012236844088e3720120c140e18b330d72417482580631d9a112482f833b05f2081474b505f860a04b409283f902ce168c3498f8aa0bb18ec785881100ee0244825905489a7333c2698c5ca0b7497c2d44b9d8d3e1a943508b9c9b43368405b824f20a9204618286910d2a12ac2d48141102140fe31d903f108300cc00f857d108140fe804870509e218ec1828f0b00ee02440458b3320b6112424e80b9207d416e31d8f0b1666024403b9009060a3b34953903fa0aa414405f80bd005e368408782f924460cec0b3812a963715c4322862096332c64596851716452c6628d85191631096605b825895df2c6c59885fd15dd2cce169903e96372c9458d8b2f16663c24598505985f60bf403d9050a0af01e403d82fca0ab0c14828803502823e2a828c297053200d2827c07524113c2e785844c90e703dc43981aca09b0d6c210504b8d361b7c14b857f0d2d3a1e02e8e86a093191c99b494b92964afa41dc31d1075410e3238819102e1fdc8e8862309e64cda81fcf2f063a058c1a0502b8a3e4cda80cc64b0bd219ba80bc5db0bae404e23b921aa01f02ec0d292369c6f18ec71b50098d3618ec7a54c9799a6141464b45218c8e1aac10891d51032205c18987f723a2188c30f85210aee24227fdc51f0ded3f2e0fb92ea9f8b191c30f86710df13f0e55085091509346668c85090a02336268ccd1919c10ec636f8035052e0ec27dac69f1f693f061ad84249f7703b49664fb5842225e68f088190cea25e2339c67326753ebe02680969e0f14647834fa58a1614046544fa18a3e14646824f8ba4460bec13d8258996332c42828d169e4b1a7c7924f878d3e1a8c67f4f7d8d421a8c6884f798d260be27b9d1df0d793da6148832705f1335e66b850519353d9e66e8505194136866d082589ecb2dec2808b7c90770b4c41d4f6194fe14045404f5b894a29f24f6cf5b0a02141c4f64f5b99a614344f5492192424b6a7abc4a5199d27ee28889fa9eab140c2878ca89ea7140c2878afc9b4315fc6d04d198a06142468c49fb8a0614244fd4f4f843a176a7a5c6df261932be281850f195d3d262b681ff0b1d3a16143880f1d09340628f8d00994f140c2878509194d347628185091a393d1e06180969e8b19ec33f85d49e8708ec32842c98522194418e86b505aa0bb416447e38fc6205a2f2c56b0d421792786c2870d5e1c5214fd2490fee3c3414f4e918b5616941c68e909ddb3bb466f4f41a50a0a8a79fc4d109ba318a78bcf1723953cf6143906d0d813ce676486f89e6f17e49704f35850e0a72799c36726013cc626884db1a013cbe1808291063a0bea4efc9df1e5e276c28589ec9e5f14342898c9693bf143c284851113bd3cae02780989e532fec28989bc9e430a1c7904f2789a22c6a792c6a3184d3c8e941924b0d793c860fb829c9d6b07fc75a4f1f8dbe0a448e94f1d86c211bc2104f1b85fe0be40ce81449e33011c4854f17850e41b278ac09304e5)) (q (ReplayFast.packedGroup 6 0x18e431884732556391431c857b0c6211cc34d8ecf2556322c0fb86430bc2167c14c866325321b7431c830b1dde38341b38c2518122fdc62284810d5217721b3c6dd083e0d9c8e982851692302c2828c329c1b18e418586dd1dde2b8c5728c3117390a6631c857b0c6211cc36e830b1d9e009c9558eef0c8602ec32c829898632b6428f8ad68533185418585e103ee0a622eecf4318610a6620f803124a60a642ee8e0c9e87147c24f45dd9e7a07140ba80ed0bb93cf635f82111ef9383e3508d1085332b8c14c92291c1d3b1e07d817485331afc10882989c1f14ec0e28ec71c1d3b3e185826e9917009c36e863906163bbc2bd863108e608046458e458272168a706cc090a1e30626fecd671ba308bc11c8f709acf44d41168f98991711cc2bd869b0dba107c018836705361a5c2e186b8804f009c6d28676804f3694013863906161b747778c4e973b322c99b4027849a15ec31c862d1ace1a6c3188473083e0d9c1ad85a31c8a0c2c6e88e0d050a16a435d82db03ee009c03e840704e60224767824d06162e746fe4e0d86160bfc17c813f1a112e762f084cb0c862e7417e830d23aa140c7064b9d8bc2132c36188190fba04c409f8503018219645ce8e0d09fe2c2479e8b789c1b383458b4dfd89961784321824d061637f4060813f05fe0bf4142830d23aa3d0a6fec5e109961b0c40c924905060be41428dfd0a1e0a745854f439c1a2cb2767cecf05fa3b760b18167025d3b3e1418dad1aee06e42b0860709313916126830b0dba0a448e98d7705f137f67068afc9ba31aec6b386390d361c144ab4d679ace369612692aa9b3b0c7c6e84d678d3619dc666c6390dba487a633c30b011209ca435ccaf1ecd096625184cb04b221aa632c647093d096604587030396158c12c8fc2882f112c72284170eed21ae43584a3158229446328503153d319634f85f3095e2482532cc6509ba13445324c6594fa135c5314bb398ca316c26b8ccc96e32fac26b8c0c945f28bc26e84d118c128be66384d718a921ae435925a887310e4379486b81161bfc49c81c504b24102400c80105391fee626850518e11f9e2b692ce8c4b08ec20386248b0715b430f452188e63672251cac10ff6022c38181cb09460c1416e87e70a42140c5b845218ada29fc4358a19145e14842c147e781161c0c0e583050fcd2dc654f85f30e42355a3fdc7fb15832a6c2818a849467140c2878b708ff729443fd8291050a128c5198503158128ce281856d146617cc3528a35095a2482560c56d158217cc35291cb12422064256880e8ff7128c18287fa971f140c59647fb8ff62a8e2818a5095171adc2eb47fb986630bc32385f31dba4afc18688191d9e0be237ec3791545128e251925b01161a24656867389e62942320c7e91bf913ce2818a548947128c3208c4e8947128c2794259860a04fc12c44f389e633c42818d2a89e71bf42798a9d0ce61fec2818cce8ff7147c28186a90ada2c5432386f7105e20c43fb87fb201e3d0c5c147e7863a0d1a279c4f319e91bf65438503186113ce2818d2e8947022c25181cb1eb604fc82044a38fce140c60b85030116306c2b68503060a191c54585f509e619bc2518a7d0d52147c37b882f10621fa440787d725b60eec99c44f38c8e1bf42798c669517191c2818beb0dfe10a429e814d09d212346b38da5033214ec238847908a247048e284f721b6121c0b187c9206a4b7c04347e7985e2a7c53f808b060a419c3238bef06ee2ecc2fa8b8f0fce08ec8e882f9061a1be43548a8aa0cf191c37f8d671b4a066429d847508f211c4228848d09d20ee4214853d238247148dd8353090e103c97687c89eaf1acc7ab50418dfe24e42768fc38a7612242b34f5b8116072c37f83050dbe3bbc0bb844509da159a7abc6ff09d23a7e30486d29b4b1bfc274928a995b1bfc2768e9e989f313c2818505193d313e66d850f19592a8e1bb8c4e954307142b34641860a022c36f86411ddd287624683108947128c7ad467389463d5a164c49109120302045c2c9011619cc4018cde8ce70b247e145218ada28d42f98da509f214822c1caa315110e4e339858e8633160c1c942c9a07e2a8481f8a1d05920c646724a1da07e2872800c5f319164122767c23b0fee403a68ecd1d0b1d0c6634f856d0631368626a84db14f9164699d859095472a7c2518a25146a28f2164c2c9154614241648ce39b42338a742cd310a12339a68ec7ed1d9d2e3e3f5900e954b07744844a978a062e3a51ac6a51d09165635e91df20050b2616485950116337c16485950116200e2818d16894b400440142c98b2a2a8482082c90ada16545528a97143a2a342528a3499cb347467250418b2a295a252c6a9094a147c820505f812205ea6cec07d1b3941762848ce88ff70a1c35887faa0ab04c40ba5041850e4104599504b83fe289281fc5010a1229fa807c56d0c413f0e045923a9ec314245284f3f8a12140466a4f19a676400a784c50916253b362b886af0c8a3b2e10985ba9d9307fc14389649d2f0d8c1db4e7188e24b92735c46725c9394e203836d08912c9659285090a022c2a592cb0d0a062c9236dc4ef05b21b6a69ad2a50b45334e280850919b9022e2ca808a9993142460b4cb7805e00cc25545a78716169a539c1231ce1022e0458a570e0240245394ca799ca143c65b4c978066) (q (ReplayFast.packedGroup 6 0x18f42d25077833e41da7b6d01126c23db2808c22d04664402002d145229a00148084f2d80b601740308f2ca28f016c3ab51438de205da8a0c0330056009400e83051a0944fe0f18e4290e703340c08872a27b0d44208931306f944ee0278e9a9e6f3cdc26e8f72a2730c3c14782e2a23b1a9485f511b88f2388a2d5c63b0b5544662f1864b0d4e127a88bc27d04bd445688a910d044e44d288ac235045e43e2884d109228616bc8a751098b6616c48d84d398bfe34e2882ca3703fe283a69cc5f70bda34e287fd291018143f601e806aa1f700e404050f181aa0412874c0d50275439e32c82510c5943961848176a1bb07c412b50db88e204e286cc4670931435e2e08696a18b243c12d50bb87ce1dd285ac35308b60e8a859c03900d542c605480bd09314136233904c85cb0a3c172473b8f5a1cea856c63d0b4542ae18586391ddd429637f8566a14715e430285a483d707ac13c821ca13f11bc1b083b69b8f0f0c6e3509d86b62c62463c635118d426e2328654a127017402f82b092f30a04111439392f219c41c9497992f21afa841c219040941c6238841e9f6b192c2f490c29cf31b7431b8dd89c4f191c32090028b1b12041ba866f253616323fac19108ae389a3bfc1bb0c430c941a045b985a6070c1a042df89d6311204ec6470d3e15c410891d5173a206440f81910fee1fbc38f8e79256a18842dc85bb20321174030835304261d1c0f081ef013a13e4216840e83c30b7c0f0877f0f09047e2b687ed0fea047c2c74e7d8c8e41c41a34e099c12187a3ecc05720cd104e37f84e90da509066e887d88013064c03c80c724d1001630e845f085e00240038005082208fc3c087c2801310bc30e845f0012021439887790f4a090409984129cdf059c0a24dff8b9a37fa6cdc03b019e053c09d908300d5361e23093169a3b1154260931697bf116c1a983a092cf0f9c6cd4963819e05fc09d4961830a06b24afc0e112611d2e01d874a92b7063c6c34947869e0ef4259837a925b189c73e490b818a119c21d809911cf007c20f48c78af618b23c7c1ff12c914ae295803b0f1d13262c08e748953033425484c891370c1417d405991360162457c6270841226e2848501125921e607892828c130a2417244c78942131a1b3c1ab25e201aa0fdc3c12351075632590b2823f403c0fb823b04dd016644d81d5008e242c02c811f0c0e256c0ff81fb12c617fc7da896680b307ec4b185ff03aa016432180b9016e1a2435b88af0cc2259c86191d5118e0c3443c8231860639ba08fc1fb12c617fc44d81d500ce01942ed93350ad2256c0ff811f1a3907ee023890b113607540338063002e009411881fb0c12256c10585f703fe424c88b911883f715e4033806506cd075602c80b9016e198a02cc8e7008e242c02c896303f6257c2f6823112ce011c48581fb12be192c033806303aa256c30590bd222e46fa0eac967008e242c0fd895f0d4e192c1578c89061a251c9a4910503a9251e032806305aa0b1a157c56b105e20c43f487f31be107ee03380650c12176202cc8e703f6257c4b386a1217e205c8e8881f0fde20643fb85ff00ca018c6fd8c8903220c3402c830f17be22ba02cc87900b2231c18082af12c239d41268f78855f192c35092b50ae2188422e8aa50b7507ee2ff80471216019c03280590bb2181c4ad896704221a7c40b91d10f16426c2ef89470d6e22bc0fd82af12c139d631c8e74855f22bc4b380b7016a019c43c86390c5a093419a88c7051e0c3c15686fb055e08b42628f9e83f717fc108881723a220643fb87e90d3e15b43238ea32092400c31090c3032214940fd8908a1371a7c023890b00ca019c2ec860712b617fc2b4858123c225843238233044e3e020eac6a703a927ee04a8e1290af1c0c42b49ed93f627b2647c63f191d3ac63138eb083bf0c0c0ef49398dfe24e282cc63d20b1260e36f8982a1331ad437f82d7251d3b1636e8ec501ea489c051509780ba4aca848c1831c4d423e02e936aa11b0f4c5c0c03f00d52dd65ba850f1701422e02a8390a11348bc95f50878c5a22b42ef4dd380ee01f422644d9860a01e403d80af0162374c26c507ba0f62ffc2878c0e923f140c287891ea1074a4c39450818612072c0bd507f834a0cc226fc4df0a12143c625507d8d6e176a212c425014541662bf82010b4907ce0f9825e9c1f00d40a090588cbb19747074b7196e2134426e8bec9ea73d4c585850515f541ee281850517f53bd603c807b24453bae77a8256994f3bac653506780fa419a83bc1a505f541d628490738a162fea467c6f3119e05da838c30d23a941be02b85a2a0db06749294e57805e395a835c80b02ee05ec03c898301b64c5402a80a320cf0d6c01a5041884a15f41ad85a89f4309ec12f4983806600bc9298983017a346e95480a2853315ec14c4cfd9f4233f428d8d1aa06b41dc7ca44fb8f2a203c27d82e49f8709fc10f4f7d85b604aa7b3c6b71e861a5a7b1c03b00d533967678f63045a43e2669ccd319c93d0e1498f429a9f01446a74f5b834604b214cc2990c593d0e14a80349dd714242858ca09d9f08cc1138f709c8b0b6c8c64e0d82f605e40da9252991702542254c45838a1582410c06110412fde5d2830f16a52d2606e80df0d2d17762ad870486cf181435985da83830704775429985324aac33b42998af6) (ReplayFast.packedGroup 6 0x425a09ec3b31fd63fdc23185cb1fb2061c038805d019600c40179259054a08740f5926b017e3f8c94982e10f264a9c7f6813d25650ece94783b30ba617343ef43b7843a40e21d9c031076e172c7ec80cb08a211d42378ff31fda063c03a91f908d23fbc2e58fd900ba114423a8ff3031e11bc7f680750fca1c9c01884bd07663fc41f48fe9211a3ba295ed2f724330a9411050d785024a3a2e5cf6d1fc23ba401780e301ca363c6c682391fea3f9415c82210b96435a084c10924322f7a959c53b1fe54a6e1f78d98a523171484f528f9eda3f8270bc03f069e118c1de85ad1c2d496692c8ee8a5171f34243528780d6001c1d1528587763712940c4611fd6119422e8ff71fda0d841775259a4b240e2938c5cd043d1f7e7b78ff6820f4864083452d8976361c29687df0f6949a61f688bca4cb13141d3526387f2386292ccee924b2496e1198fdea4b3492c7fa8ee90176078c95692671fd616b42e38ff708c6386c8f88fe8a49708e47745245854a08720d0c1a1021d3d3e22987e186a2104232ac5ad248a3fbc13c8fe300e60a047fb805d017e02ac93891230fca1f84961876924961954334861d1fea3fb42e68feb074e0ea41dc834f1e9e1262925c0bf01761bd47f985390a7a154c0d88fdca48b0a047fc51e788be4bf28eec7e50ed21d141a482a505724c7c5f18fd905ba3f6c84b81ab019644f28e5c18103063f641608fe6a34308cc7745187878e0f2c7f7854b1fe1457e16e913d829a050a892c1830fc9448e03992c8a193432408b8fe4a213046c7f250ff88da3b8275dd21d08aa114c22b84591fd63fb47f98ff71d76427a864cee9025e0ae481c508f86be4772826c66d1fe940f605580ad0cc53fe63358ff69f7f19ac7f74f77856a3f927b7c6691fe93db61168ee89ebf10dc8264f4f886e3fa275dc5c51fea066423a85390aa619b47f74eb7860a05ea6f0c3eb05dd36de185808902f5360e6c18fad078e469a6c1c3bb07823f22698ca29147e0c3c530465f8606197a64dc42b22791e7634d879c92fb05b44a049759dca3afc2db8e6292e71304667496f80ae0e5a4a0c04d01fd247e028869b123d24be02a80fe923f0d6c8c3479f8d3600743cf48818d32247c44084cd09aa2c52440c91f0d3222048d0491f8d361a6448f91a109a207fc698491f8d361a6426684d52395246e26084bb1bc123de6eb8eb71b6e3aec66748ef91de16c42d98ec291df399c2d78e509103134459848618d320b6c7454815a3f2423c36dc01107411b6627686d28cbf0bfc0ce82f889df07dc0ef42f39eda0bcc11c888085e708d47b642d794c614444bf40af878e0eec7d8402b8a22144c64d40058bfe0012010c91f125e141448d4005800a0bcc4a04005800a02cc01683b7016600b4002921b0bc21b6c01586b305e602cc05880af0042029403b80290bc213bc36986d90cbe0cc437582d7207a43fc2eb8579102a38340e885f710c1205603b8029003201e407f811d02ed00ae2f0802b09de197e35980b3016201f403d86d30dd23732015c0050bc200ac059802d0dd613bc40a402b8d6602cc058802d00f600ac03c88cb24461a4c10e8d8285e70014059802d05e6486c7ab83b685e7197c443876112ee23dc183807b0e0600141cd80b3016201dc00c802b12fa19843238ec505e609d471786f28ec318e46e446658c7e479a32fc005016600b41db462f8bc20f343b0400584720012179c63d12dd09b634d863d243d0016332862f04da25d484c85e105e602cc05891df0cbe0014127c63b049d001601580b1043e02cc052849b11de001445a8f80849f093c1c38dd291970a4477a400580f6232c03e910900ee01e42d885af000a4322465c8cb0b6216bc89148cba2be16cc89248b58b663efa424c07b00f20a4417f46658c5e09b42f0860d23be4912317c26d109223dc13688490bc2199431788ee8ccb02c401585790d663d3a317c0b104da477c05986650056089492585b30c5d212603b807b109218f4183827290c301dc03c8173116a21847fc88ca84db0064015820b04d922061178f5e8c5f02c40598663016200ac112807d1eee01ec7b78f810b5e25cc317863911013dbe7b7861d1f0149360a881ac90ff0c0417e426d80ee01ec13685f710fd25be2fb896ea4973efc2d88f74a48b02cc05886609d2318ec748429b806600c414d523b8c76168a79bcf7325b517e62fc8f36a46f17ec8a2522f9366141c28189b0936726cc2888bca9d3b113c225836d080e3a7242dc30310b609ca912c6df17b148262bd8031049a39d42e8920188e6107a8efc07b00fa17422c6c5f50b1947366c291cd1da1473e2398d76960b2c1458a51cd878e3afa582c3791609472e0ff8ce6a38f1a949748f34999f12c466751b18cea0a728a8c06b25e206ca667d15123622c2434d8ccb0d320e4c66751c5868e0b6a8e0c69b0d32185a8d8c69b199607fc58451a18d36337c0ff8b0c8847108c5ef50d98876031486c518b8396158a8c3c43d072d45ee2218e4aa2eb0f9c1f78eaaa2b736141f58d6ca2af1b9c0de81a50ac545562f98c58a2a7040409551518d361a642ff85f71a15251e02489469d77130425e8ebaa29f18e48a6c5810c59452e0ff8b9e9d971abc7654ea99d52108225bc5710c8a17a425b514981b624c20f6c6970bbe07b413f82bd043945160ff8392a203)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c1838a20855b1aa474988170f16474440f87b90bfa227444f830d1b3a1bec567828f0e360ab4262822d07c5266e6a18b03113a227c57081cd05a615945898fb9068a266a7dcc32506460b227bbc63f12ad3b2e2b58eca9edf11f42b281c51edb2c4c4cdc5111335350e2878b12902b20548d94d3f8c8e192c69f4d419a8219146a146418c8e190496d44a5894a19ba7a0c07324d9310e2ac8c429e3701541ca4ecd8bda3b32774c25503e93b8634c870125c53aee7a0891c9cdf18dc7a542c38c6a0b0a730c28f101d1cee39d808290f715a4338887b0c5932462fa85f31921385e0c081ac90030a2440049798b8e25e20a1c45f0285380e1b1921a9c032b9c1bc8ae89bff4b7496d4de18e064b8a6d5c647201d363e8fb8d7307f936361878bf89ae7119c20f4ce388ba482a645c053009e05e25f1c303049a48240138f1a97a7036c0a24b7381b6064c0a2404d809a02621abc5df0bb6190c2f08356939f18c413a84730e71256e67e8d36916f120c33745a78af2181c2d34845861605d2412c511139d2086233843b25c916f6246844e873f0e7c2de43458e060c241a248159b060f4c7dc47df8c7e12623dec6dd223603d22e5c0650b951e4e31e85a88eb3190c4634415a2724ca411f8415027519f61b6840713f5195607d8ec08c9b2dcc2878b7c8c4f069429c44518c720934318429f853e338a1dbc63f19150ece22b81910fc90aee1419246856710f47e0421781b639ba0c6c309068d050e1a88e608207014483340a78452198c23986308053106431b8e288017085c0058ebb0016085c06483b300523f62005c00b1eda3f847bb8ee914da496a005c00b1dd208cc11680a71fbe078c7f040a7842e02ac1db8ee880173f9c7b6800b1fc100362a786268017029c0388fdb00e63f8c00582a507663f640c682171dd2003492c82b3243a3f7408188b70eb205341a4814285673ba411c8ff508a249da053c2a507663f640c6821701563ba402d87e525921da496192bb0566029c7f4823904663fd47ef92ad24ce3fac2d6853285670ecc7ec818d042e3ba402d800d24b248747ee8bd321223f6c8af81aa814f3ba410b80a7014a00346c78d8d1fca0acc15d925b0b97078c84743b3a212003492c90c9021d0cf626a84db18190cae23385ca843f152c8fd4217a51e087c1408ff71f7e087c1408ff71ede085c33e8fea842f3ba410b832b0ffe496a195cee9042e087c1408ff704f23f8c13f8fe707663f741198fdf1fca048c19e4217843e0a047fb82791fc601cc13f8fe7017e085c3268fed0b963fa41a7832a8c9b3fdc7f1807306a60cae2d684631dd2016c1198fdf1fca47c47f483c11c2e0e8c7f892c302364b240c68fd8843f0194774805b24b2087c7f792a11fda01d43268feb08b60d4c11c82331fea3f7c7f29267141a210c15c85ad1fce3f640c692c925860e8c41283b907963fcc7f891870655193610f8fef00ca496423480c1005a00147fa85cd07de380a10fd04d043e11462e38ff8843f114410f46298932193424e45cb87ea21120a1c5cb028514ce22a83bb1ae511460f191a11fbd0ece03991cb054a019402d800d24b208e41198fe51fea3f7c8ee81e308a20ecc32a806b0a663fa402b86288cab1144032800d006e00fc7f48629a0ce37fc7f6845b1fd50ece39383b30f36172e16e931e8a670ee41e092811fd63fcc2e68daa8767003492c87270e5a1e6c3b78be3035644f47ed433d88c60cf47f18073251e3fc41e58a0d0ffe3f9c15c8fd90982063440a433da4ee4a3a161c57b0b5108de063846d24c508961ac8de0827b061492e402980523fcc2308feb08ba3fb41b084511c020404093402988a2496429c81010679003692c8029004600c41d98feb027a3f6c006845108c6118422d84551fee3fcc7f68fef083e0aac86b82c8801b4a3c0068ff307663fac2e58fd924b2089405f82c31fba08dc26085330a9e3fc211bc2370b963f64112827f1fce063432a42c3844a00347f982791fc601cc2e58fd900ba09fc7f3818d0fca1da405f9259058508de0068ff3044a09e47f180730b963f6402e827f1fce06343f28769017e496411b8fdd058706343de8532846f08942e58fd9017e00347f983b31fd608dc2608ff10a9e481a11bc2250b963f6413f8fe7031a09e47f18073019600bc95e42259dd2172c7ec8225019600bc1618237031a3f9c01787de8c4f11c490342c387663fac1e3800d1fe600c492c807500023fb40358471083e1cbc29984290f9a14f42434225801a3fcc1d98feb0b963f64011802924b23fbc11e846b1fba0604774822509823b847f8422587663fac2e58fd9019647e4410807507823fb48f48fe8801b00bc7b68fe10c4e09fc9228f6d1fc2189c13f85cb1fb2063c1d98feb098a04f47ed80e901ce032c0178d8f1b1a256c3ad87b725ee01cc03a800d1fc63fb41d482f50b5a2e4c112862905861a5a313cfe707663fac06585cb1fb21e4c0c784c525ee189c7fb86f512a91e4e7b68fe1054a172c7ec818f07663fac262802f0442195410e4627806201cc03a8fe31fda11cc31392a6827b4a3c09e9039005e48643c9503987663fac011802924b2114423184611fee3fcc140875f018104f6017813d04fe1f7e7bb821c827b3f9c9258ff50b82171c09e83b31fd63fdc23187938b963f6403881870196) (ReplayFast.packedGroup 6 0x202c449851110aa21a41848fff0d8104d600b813480cb089c6ae4063842617b40ec4017802e0162012c6390c59008e31d8af4802f019c01182d30046019c381880b00ca005c012806305420c1c379863d03a90a860328017004a0814672406380ca018c340867b0599008e1508023109a20e445888bf11161c840ff8fba9073019c184870310161a6c379863d10c9008e0a68023002e03fc390c06709d64bd2150c4eb054214540338eeb10710a8603384eb25ea07343818023002e03fc18482a1103220bc88e806712f61c8491f42a180ce13ac97a8017004603fc18480ed0e06202c924888d11420a1c15081ff110a3ffc4b6488d80ce4bd400b802301fe019c1848703039a17fc446872126b122360338703039a28744a1850f124d02de27680b69073019c011801701fe4bd23fec7e9249246c441c46c1a46e243232dc2871fdd176618580950c7e09da05cc30b0c7a3bba05bc063025a07147f2406791a2019c0328017004a02dc47a80b90c1607561058ce481731ff402c40b7816e23b4033806500c63fb46728819102e07dc92491d10172228c163830d191223e205ccf35111902de05b806700ca37f205bc017004a181c105806700ca339205ac6450cdd019e47c805911ba234427581d50cb623d405c80b700ce018c2ec88d3016a16b432586632376131485c40b58d3e23b436086430169234e46885e11fce1234469850f11b11b0603380630d8242dc26291b88d8323b4360881f0e3e234403380650c0e23a4337847d07fa0db4915822704663dea05ac065016a20467e9822d22b102d628a80b7016a019c03280630c8e1bd447885810bbe1adc199917b215117660ea865b11ea1a7c360881723a2019c0328dfb0dee23b432185d90bc2368232dc8d1017202dc033806500c63d5c27488ed0cc61a9c32588dd237642e48ac84c50b66196c8e441d591a202e405b806700c6237485588f51eae20444768663097612f40ea50ab91ba134446c4da18d76019c0328b9d1bf6412432188ed11e216048c085de9023237446880b9016e3d5c47686630bda192c354806700c6196c8df84c12179196e3058a2111d107ee34b82f721b902be0578fcd03f646d2057c65b015e3ef2324c0e9102111fe324847f0cdd2a36855866e8aff15fc0f185a49503368454684d11501466621782b68007054400143e58bee0f928c5c72501453dbe1ca83910c764d8a083c18f098a041c7b74e8780e23a1a8c3c30305f12e363518b8c9057114c21784871056021280fc07300de01d480f517ba2f6131425e9196a2f74664260919aa2ef018423192c4a2bf18fc2de514b8d96276a084c1870211451e0208155241d042626081088f7b1ef4051492f8e1624bc2d444b78d4212da89ec45108e639d2884c04f041508fe0ee823ea1ff18e42c4824b0c5943c6181824d1a8d22be23988aea1cf12f459d50d7815202f424e4d019a0234ca864c5190a2e31a2855c42b0c3d2e5e5cb86bca12f0c0417c506b8a26143c4e650559646134458b4d4188c6386a550c6e9154134fe69f8d40a03b01cc037901ca09b09344635039833e11c492b8031255105be225816f0891404604a863f1e15403e2818a009ff307fc2fb88009fef11cc09c4ff59c06177a7f9c7c1070e18527f8c19f24f53fbe35290d29fdb1a842f786be9fd7181c9b14fe9870e0b0a094c2db02513f9600b80231fc93f8e7f1876c9fcf019c20188d09adf015c6b74fe581fe04aa7f1d2bb16753f86916892e9fbf17cc1c94fdd851207fc78c4d358d260a5469a4fdb81c606820f8c6930d121a3c34a81f11726445c2eb4fd9861e48fa5c6c6a50d3e2e327eaccfd1a5d3efe0bf924c95c339bc5704d9b82fe366a7dcc1a521fd3dbe2309264815f0f140574f6d8bf6452a7a7c23920213d2e039914698d71b7c63542598b160962251c58b0945000e0c480029e2b116c8de4f0988563d3a775c7032315388e22a92849c1f16148734d878dba42aa496c4731259258e25d8d868eff053c4b1402d85a61dfa00cc02d0031197635d865c96e705845b94def8dba48926edc6351bb5360e0cd926088ef1b74341868b0452176c23b92271c46028a6a1c0c522f52b165628616995b0c147074c6b8dca41aa26cc05f23cd006600c84d88cbb1a7c32e41cf8e06073a28dcc6118ea146c6354775917a1dd422548778c5618c423b88769683030c72541658186059259fc05324812cee0c390f0965f0bd405480ab20da3bac06d8db6963f06749024815902a360c1e583c3077a3eaa40ac815163e0f5c1e78fb6963f46741ee8fa6902b20548cf4b139faa45da581c63b091a2bd61c38448844709fc1114ae181162b3e31f8f4a9587162c30748a98c7e0bdc78a905090871acc6f7933126c61f5e1408842855b0ab47848b2e893f15e499892890ba907d610c81f4855b3db437d8b3f055a2cec3598cad15c10d160e284ed21490b5616a8344855b2d040e286fb167e0ab428a8dfb10621f5c24f847d214a132c2748b13163e22a457a449f855a14545a086a70c9617b424f4a218c960abc6fd499b880e227e24684488df72d042ff86fa913b03b482a46fb855a14549ac830d15c21c0c37d81cb1ed91c6e32591d4855b0ab43818ae0855b2c7c570899b15862d046a18b031ede073c0e685650ac6287424484cb09da2bd459f82ad0df7)) (q (ReplayFast.packedGroup 6 0x3ca4288850f1375267e4cf851116a52786288850f13c11f7618087dc91e323c41374945818609ca08fc6bb023d18be31789451f4e0f447db4af1888631ac4ea4abb96f614145b74a6ba07e31f2533c3852475278e07282ca93b3013c029817a838307040bd49d78af24cc41ac901693ab1c0c8f243fb870e12345818ddb244e0fea24fc83b093e0fcc9b186e910761f042b389d50ac9127e9b186e910761f042b3856307ce127a4eac85d093d198610d8660939b06f409249cb828e028a488c6a319a10cf619e8c1d09a2304247ecb49025523c6795827291bb02b405e81d09157332c2818cf69153143c4f148a78a263262445cd011a2d2216028817a859b048c08c82cc864f0c9c19480c090ff09bc88482728feb14144f5475985220c747198f2e8df70e04224453f8a22140c4fe44ef85a6011a26fc21920f90c9619280c0823f0f9408f831394c6140c53342fd95d2140c57642e389fe04d208fc4df0eb2341440b91d1103e1c7c40c87f70fd214fc17182fd06020b743fa84ef062618fc08f866393ae144462d43138626313428989d689df18e427786fb10fe198c4ea8de10a1a31e237dc6390dbe272c381921f0df6198a189c69f0c8e400449090031b563a8c2c1866f08ae075c189842b11fa242243fc24d1dc618e418084c90ec2195c32c8dcd12da106c84b88a910fd1bee1268301099209c432191d5061a43c443f8347009e0592277c8190fd213bc48e4663849a0c04340867f05f244f473a831f0cc515461438fca89bf1d6468288190fd214fc17182fd0df6154426f88f118f6142462d455185c60bf43ac853f0df6154426f824d10d207dc1c98af68df70c040e587031cfa221491b86fa910b42141808639049a378463386810cfe0be489e896c90cb191c45b45518ec215423fac2dd114e22ac4e691d5173a1fd4337453f87ca14fa3eec96d1515154631c824d0992319c432453f8eb20b8c17e8a6b15e234145b282870d3e434c2a8881723a2207c38f869f0fba320c3238ea3166619bc186853f10aa31da3eec9110c72093463387dd19021324432c6570cb225b4060813f10fd1f7640b91d1103e1c7c6fd90190a2a11f442b888518d91d664458c8689ff0c3442a42fd90ca0bf442684ff0be6237227fc211103249244dc8ad110f22faa17ecbf10be62fc417288650d4a0b8c10888190fba2fbc5688a4d13b20c3427f82fd17e913fe10888190fd237e217ec305049a1d6417e8407026213fc5f649d98422205c8e891d519123a8c3218bf309922fd2432cbb916ca21945b08a2b15760e4c28781f70bb22d7a4e6c6430c96191c5b384c916d1146628d85190a3e318a4d6c30b12a702540bb488ba46e2be2442c51918ed215638181cb03190b8e17184f598e6140c62e42e391160b8c27a8c5f16c227348aa8ae9061e2524412c1570ea113d61718824882b1c0c75c42e3911605341718c5f18b22d848aa8ae9061e08444a483930ea2430c9ac8819031613d40fe80cf0c8e1e5420a42e390aa17cc445888512a60a3c34f82e30a0612c48698aec92a7215444588851eda2aea442cb6d19222be4352828f21a603b4284850f14de31fc4428c5091172edc5a18ac91786222c35582870a22434c52085090a1e26b40768bbb110a2ed246ec8dd18b1213662f851113b1047e323811e85c72d8c42682e3061e0b966c68c5e85c71a9435e88190f2a0b941718c5f18aa13d44a942e3851e1a9435e88190f2a0b8c11d881723a2363486186431016140c7da8ea318de31c42c092029b1b140c63a4d3590aa316209ac13526b132b64128cad139932466488c869a0b1afc10886a516d92d8e5b0850316c532b6288850718a9321632b865901812d3e5a78d8d17451d9632b876508de38a2625ce1505a12ee64d0850716c527464d685071771272e4e585130a1a312a4e5c9d10a16272a634c155103918ce2e786329893494c8724bc191da3cd2534ca690a02299a59fc30b012a3832434c30b10d1222e4458bc095ef2bdc2f28af28d231a4434a8ff4802f005c59f4877802e21da623c0171a692c7e00b8b1e9153005c4544319802e0c625dec0172541040e00b810296d7005c84747d9802e1f6215dc01705752bd600b8f6695d7005c73d4a8b802e34124e9c0171959070600b81c092f7005c833496d802e3672164c0170591250e00b8f42924f005c8284915802e3a42486c0172549241600b8e5a8373005c0dc423d802e08f247cc0171b59030600b80c091eb005c8ec4035802e00d2478d00311db07dc2ec48e988363c6a12ccf771cde096246ec51113a523662878be891a707dc80148d1802e02f485892f88013005c04a8ec1257227ec0048178917f08ec95548b1976e143c5da48a38b02421a450c3091cf1224e11d862c911b18fc78248258a062092445c5f31779204e0288812910b071476048698c7e025413a48658be62daa42ac50318d921365db8503177120e606284989017202c6248503188d202e282850f18a91d661268f7908a11c8663484d118bd1bf662e86fd1909173e00b85ce8d832bac2688ae88bdb08ec3ac42a18c721bca0ecc2b503d502de17a927a80cf086454540599d2617f49149296802f005c03382d900b202dc00b41d5850e03b486940478e060c2496a4017802e011c48a41358a2a3baa023c135002e241402380670e06) (q (ReplayFast.packedGroup 6 0x23661e5936e901320248b6484fa2364c942b0484b8a22403a271c4e307763e32420c0bf25dd20267ca83c122f1200e8c48f9307b245aa3f1c7e30d7d1f9e4fb850719b91f66523850314891e163c289970a0626523c2c5110a0e2c2a29fc99d0a222c5a079c0f3137913ce4e48511183512b63f487f725b6394c2c144a18a7e335428389ee8633474c146c31915e908ae2ec92ab25720edc0f2807b00ae0d6c3ec89d31dfd005600a8b5b002a267c1468803002a17fc256822b002a28a2115c1c51d820c2c07680fb01fa49f45758b8d0d7e205c8e884f30a062e1c26884a104560db43c981f71e222ae2279cb79170a412428f8b7a895b00545a8428d851a00545ac437194662aea146c0150bfe0a343f388190fd24414801428d901200542ff8785051a1a8c5bc851113490a3600a85ff100620243c2863f0ada1afc49091e11032205c1b6804b24921fdc6378511096a0ddc1b884ad131a212c99f89a1051a266c2794785971a1e12404c01514662dfa401c015152d1f9e35f86a314611efe53b850f15090756563850f0f7d005600a8a5d03aa00544e386a5055a0a1c2ff880921a51efe2848cb283ab005435285ff0f7e30e40e287e703aa3b023f3c015180e143c60b47bf802a33223d3c1f7238d016628880588f0b1afc40c87f70fd21b02387c36d22bd1b062b6892117da400a26dcafb09b62bfa2d5ca8909a22a522bbcce909a234322bacbb71e7e200a279ce6d108239a2253c6c109ba135c584447f9f223e6c30e8f82881f2c5c2878b06867b2e2458484d5161907f64cc8511161d04a62878a7480b3140c4e0401583fa01642ff80150a2203ce2838c0e802b1a9435f88192492207c3f78129067a2dc438f87f7137226fc428884f137a263c28784a1146a11fc2ba85770a064a0c07980ef002a1c3c3c087bf081e2724323862321861e1219ece37137504a609485ab10f22eaa147c647252d07f602c85ff0d4a1afc40c87e924920a3c0fe833d13c22b5219ecb7118a90a3e56e89c310f2304a0fec3b90d4a1afc40c8921051e07f425a8ad483fb1a9449086bf10321fa4801804b0fee39b42b688170f160a1c0fe9093101e2df44dd84ad01a6129c21487a6851f41e462b41299d9a271202cc5ff067a0a3c02c812916e21f9c27981c51d8241ea3f3c6a50d7a206492480ed2506140c56c412980b21a9435d81290d7e03b440c881f24921fbc941850f15a638dc2d5cecd15bd016635285ab0fce29440e28ec117f62dc45f58c1b0c8e01623f3c6a501da2b545b88f228b571a9435d85ab02510a3e3f385ff067a071414786bb02521a945b886bd10321fa446c8ec118a1236663992e111b10a3e076828e93c34b84568428f8d4a17fc35f8819249227849418a5315ba1344250856d09460a3c40749e18d4a49243fb928315ba2b5c5f884d117dd1f9e2ff833d13c21a9435d81290fce294c50e84d7023d287635289e10d7604a43f386bd10321fa462847e7838a3b045b88f730fce304a094c1c509d604a4769817502e61bac50e85630ace068c489801b021d278635285ab81da45bc56a45718c764d6c2d5433d867a1aec2b884f113c2304452b850f18021aec185809515b605e47698f7c95b703b46928ada93c3142419e85ff0d4a1af440c924920e62b5479a81f70bb229422b8c9e10bfe1a9419e86bd102e31dc6088c1d0942143c6008e37186e15c47868ada98ef27842ff86a5067a1af440f87ef20ea142471b8bab9d9a30524f0c9e1175531ce609850f18051f9e5fd87e717d52eae2ff86a5067a1af440c87f70fd2304460e8c350a1e12842b692db20063004730836d03ee2eac31284a293c30cf483a85ff13c21a9435e88190fee2fbc7b041d583aa0ab25bfcb7f18df48dc55e428f850e0a3a636c1ff1e69318e2cf92b898bf18548c64c5d87f2185a62cd2b912f60eda62bc98f0a222b5262ac6a50d7a20643f48f4898a329648018c4d83fe284a5f8cad30a1e2b52563cc9d0a1633824f3c5070a0a279a147c28f158d02d695a842d01692fbe2ca856d1e6e2fb60fb836d0c49234605d88d083e31a040f84a218d4e288248ac57d1229299e381923880cf161403340b7833a02da2bec57d14cd0afe15f8fda939f273c31646d98dfe1b62157c5f7055d210e3028842944317dc5104bbb830a37da296c4610a5917be22a8dc6813b17bc04e42998c720a62545d05715151896434862513f51a4631d85a48d0f1a1c34849e9803e024c02a8f0a895b15b449084ad0e291c8639084d709ba33424d3c9e90a0e331a4d1c9a30a22140c4d349a396f6141c4d14a979eca142454b4bb79e7e337a5becc0d0a2226fa5b6c1cb2102036c87246498dc61a5c5a4864893e713ac3e8c7030fa127c638181cd143922a64548b6d16f922a626d84d516f11fd636587f50a26141c64a402b93e200ac454499393e62654287899293e714442898afa93cb2edc4f9850f13c92ede288851319391fd636587f522952ed60e6812e9713136c7934b77833a3422445cf0711152dbe0a0803496db13445c44b699eaa32642828cd493c330d42848c12914f27844534b679e623bb25b2cfa51961229e45389ee93e300ac4f84b3d98ae2cf25b1cb770a1e2e125a8cb530a1e2d42599ccbb0a1e33a2326c64d0a1614245b74af795ee27dc28789e695ef14442898ca09377) (ReplayFast.packedGroup 6 0x26185800883eb16140fa499b8b0e266a4d0c6e10a62159c36e848d1cd6028c2459308838349e40e041fb84ba07ea4cec639139d264e0c38e86931f0a4c62340b7965e02da3c9c793132509ee13d802b16d1229e228913d083d1e4e0159237114d09ee91b827a866b1a945c2427b881e00ac35d8b37167a1e4c4c981cb0e060c1c73e82ad09de333431c8307008e21540ef826f04f6399419a8a7322ad25fe3238a8c925f2c041bc8b10910b192c94b4793805604a609492371432143c50b412982522a0a3c4d237132500ae015907a8c9b2f1428889ae893f1414649440d94a2143c52740eb860a0a440a080fb0216476c075433b81fa2212180c98f0acd0b1e07889b883ab0c24169840c80570cec163831d03aa18f401582d306120c041378b9319c90b1e19d85b90055075619d802b09de0c042ff8a8103a907b63288f2f24ee0b1a015c9df03da0cec01586b7039a127a0f6c6bb03da134c19d81ed09961c0c16981cd0ace158c235897e8c432dfc156435d969224ba163ce15058d00ae180802a83db0c0419d869b134215e44ce830903da18f413782770f26023c35b878907220d741ac8f1f1726445c2ef41ed933a0c2435d81ed1e061ba4326840c83db2684180899d067615e434d84ef011619340e183090d6e18841a0834b0dc228b493a80511dce0e441ae835903d928b69168c48933b277c19d899d134215e42d48fe1067619340e687bf067604941608ce483eb0a4c0fa41d58b720c340ea8d57194d268632686bb134213c42ff8c5e93df072c5b68c4893430cec27787f4933b1bc4451c2d308291efe0e682d306810c0633b864d0602132c31a86dd0d36275416187c10f7e181c7f08bb48f7f1aec30a83f513e5076e31a86dd03b50c0631a86dd0d36487c32682c30f820c041fb8b58860318d43df83010c9a1f0419d86bb0c2a1adc4ce88a30b8e33923dfc6350dba1a6c8f7464d85a60cea2f6c3f713dd0cee19d85ed0c9912de11d84b68f1728e473e8a3c893f181c24f45ed86761fd42f6801506121c0c0e585ff16c639f45ba45ed867619343fa86bb16f110262f691388677102435287f50d361efc31e89a1002a410485f88170f160cec4ea86768677028c1868d5b0675268635d87bf0cee18f436e869b243e26823dfca710fea2dec5c384090d4a17fc35f881924921e5400a81cb06124a0c0768175026228b43df850f16b62a225c3c7f516f6005404583090bfe2e1c2818a8916b62a125c3ca9b16b62a7a5bdc6bb0fea29c45bcc6350dba1a6c4ea89a088131fd43528b79002a2e1c59e863d055a0c242ff869b0e06072c4ea904116f6028c35f830d102e052c8e884091d462c1a5c3cb3d16f21fd42ff801503961c0c1568309142e143c5bfce7d162d2dee73e8b2c96f32de435d89a185b61f044d08ce496f31b7431a87f50d36275459e4b5b8e06073473e483b8c0e20ea5acd10b04663e524bfc7030ac64c241a0487992fe28ac43c8a1496ab11f491e4af798964c62521c6f302f607143824a2d945a29ec9948a429363144c4d84257918e23fc12b80bf027100ae0158af7013a2792294c63b0a512d46690850519712c4e96c823e961f0e142b84b0b8bee339a4cec99d0c2d2c26303899c95ff23d42b34aeb9fe60b0a56fc635044226842bf4adb891a35ca505c2c9089527d66788511141514a629485a88dfb27d437e4ac78dd615941fc856295773c0411690148a530d7c2944ab999ae140c2878caa948f15ac2dd47e78fce14445234a958cde12b623e84ac930b2614288850714fd29de2898bc4930b2604281898494eb0e1401a4a578b02480c45685d6948f140c501419d85f20ccc17c819d244527be1fa856693c3291c4f789e093f3140c28889f8948f464c7ce83cb232928a67ad8ddc93df0f5c1de8f9e91bb2374708489f9e9a27bc8764381870218dc20d889e8d0b28a43238684946328c46134a459e661b749724a3196aa0c3c5d34a299b7233ca4faca291462339a425c84b19b6141c4fa4a3580b203ca519cbf71835270e4e18cf094630dcc1bb8cb894530dd41bb8c9e943b1b746af49f78b9a138a4f7c3c121dd27867d183c1232d27262e3862c93870de466049bf9a7e463a45cc8b91a45269612b899e9337106c6f1495b87560d7c20043d599fa256c7ea85171a290e561ca83d487b7185c1ed45378836174223fc47f25390f860bf818104b636bc3b143db87ca1d0a1cac53707290f66235849887ab266c1ec83e107aa0f6c7d5499b87b2266c1eb83cf1f99266e7d883dd23510f664cd83d907a20f4c7e843d99f920f648e14633a16218ca46cc8d9134926ee45e923511fd26860f58979118d20264d08f708b67146444145b19ed620222d7c5af0b6216cc8bf45afa25616bc89b48b5916a3dd42d78f808c6712642368bbd016618ca4d2d179230a3e524d0d12b078e44ba4cfc0a70c59267645e85c511fd09f613e8256933746bc8d383df1f5926668ff8346916b16c445a447f845a11fa4cacbb31a2633c42678c8c8a6f0d6429b462f86c6484c701451b85064c4228cc5190a36432463f400b807600e400540af8c5e02ba1a1cf851f6618747d44147828e0d0a4c7c46b0ac5263641487b307761f12401c803131a0f7c1e88f8c931b3e641e99170894b191c25244e39626138c9ab8f9291b323647c983c31f1d)))) (q (q (ReplayFast.packedGroup 6 0x13624b6c68b0d061b743a1896d08ee1dec2eb864e92db087414086690ef5253e35d8b0f00550926013824504920cfc1648c588cb307dc2b845378af6323c34d8303049a39d422885371516249c8e78e9512da197c32c894f07011b5635986d4966307dc13d4b2f8d6e15e42be923b071a405c8418f6e8d231a440154b1598c2140c6294b1195f24ccc5e14b0d8406080401a400b801601aa561c06100ea116c964437d87761cd43d592c3069e14cc1be85ad15852c066268a58872b1b7c465839491730b8c00a488b80ee01f422543d587aa0b8c45c888b1a192bee31d8d62833b0c0c2bd904d049a323c4cd8a8b124e0a0c0ce49138e063a0a135c04f122644ec13591f295e3171491a4adb88a610ac93f46db8f4a0bc2230d2950f5e131423086db054d2a5e65b92109173222c45c4a95a1e643dc1e08f58883f3ccc20f4a93a04a3bdc1e09022951b3cec86883c7219d29c68128ef7078e409a525c05b00c23e3a51cd0651e1e0f0483149bf845214c41ea89be946344ac2309132942f017c50b497780f61b3c4bb4a1b9d1209ca36ac6050da9286618680a2942f07747a04a1180622cfa32ac57d0caa282682c8035040624524a2c94511e1278e4f1869693bb1454632416f8ebe05ba4e9c51119cd273e36e863513a922162f58884933f15ec4cf46538c96194a4e4c581115a2722467c63b119d24be504892f167127361c2838d128526263258d3c925f03c46744759863a07b60f686b70eb1245e54380f1131123a60ff8a14916f19dc5928cd31a3218fc04a81ff14323a7233ec6410cfa3822454c1ff143d21860ff82ac905f07fc50d48238dd21bc41a5478186ee2bea37dc6470df217d46ff46bd883627ea318c2910461165645e87750899158659889dd16290de6662837919e9128e69b850b19890a5e14b878082df4a340b7439585220c621c4cc8524050e0636e8a168667067c29d42a18dba0a82049c0930712457a188c6471529043608689cc84cb0714188411f88361bea048c2e3002a18dc4d186dd0d76162c35e811f099609941858091091a185c2f9886123ea1652048c5d90c6e024404a830b038a3114416820b02ee43fc0f3819f24a6245c11840918122354a132c2e30d7a09942468b71023d099635e82e3002a047c132838114c909964d182e3002a1af408f84cb188a208c0e285670dd612242c58207066617cc4d184cb188a145451c86bf102e474413243338c62274c4939077006a0ccc13f89ce84cb0b8c13284d1151228cc927426594624d64613411f85c6268c08f82650d76162c16d84a30bfe4632132c9a3023e025418586bd05c6005431b86dd0d76162c0e284eb0ce2128c41785f31d161e8a08fc2e311521af435d858b023e123430b85f31c89047e45486bd1346071417180150d76162c2b386eb091209941c0811f0c2e0e52132c9a305c6005435e88a9038a159c41185610dd6122435d858b05b617cc8c6860f0b0222dc3188264916f0cb4698916491531af417186bb0b1613ac30b85f305b6081c88682331f31216e125886884cb274c48b8264905f18dc225844f11d205ea35ec5f30d791e2e20d80348d7b268c535882f0f161af435f44a3812a10a430b84a3077240a44668f94905f268c5358a97164a23b478b478b8d4a22a23c0cef3181d1af640c9249067a2f04454467182460484760448f891e4942319c5df07e2175a171c5f305c512b63238ea3094a12b4417463182823b1a310c637083211b422445f988822bc226dd21b1b3211d442b42e39346070c1714017945a005a171c9a309b60b8c2c585959d824aac2ec81e51c85128e1fb83f925710996132920304aa00d2179c20705e5122607e905e85c729ac4d181cb0e06136c35d858b05c6025431f90e50912067c42d92fa8913072c760870310ae3bac246861707b619940908e8a85c7136c4d1858b0912132c533848d023e13741718a888913268c0e5870306121224361881924921e542ca84a30c624ccc44e878b061e412a2cac4891346136c35d8703061228742c5820713e2185c0ff8e3e8913268c0e5870309b60c242c58a9309120ab431085f90f01122654986bd103e1c7c4d184890a2a215418685948c6329245088a4a8b2b4d645c78b168913268c38184db0c6e48cc0e5830910ae073c23e848d091219bc3218855240618ac58f90d902ed136e13d81f709b616545c691e08b2b19c433a92ea89b709ec0fb8a930d7e20643f4859323c215b4156881f0e3e15a42f285950996162c4a489a3061224bc31881c309b6162c1bc8b0d116e190c87f89d9041518c631c8a2d105a0c240e58a6713b2082c0f28e0f18ce18c456d86328b2b09ec0fb83930b2928b60198dec8b2b2cf413d8a2d04f6162c4d181cb0612276410581e503d200cc0fb894915261654156863921fe28f69008630913b4cfc44e860890f707dc186887b0b1d274e51e89d291a3067c4684949840e09ea3c0c9f1023d08fe3c0823e826704cc4a4419d849a067251ec255151528e634f86a51479268e2f99237134614fa508c21110321fa46fc8a108993190c264496d849a08c489e8ee312d9268e10888192492268c63687848cb3093426486590339154635285510f2528b60fb8392943311f47134a178b022bd24efc64b13bd0ac61439283056203b48a949df8bce3b2a4e7c5891dd1) (ReplayFast.packedGroup 6 0x36f437940fb8ada025474e847d0cf9021e0a1829f052e27b433b8a6b010e03ec2ba414394d627b433b82971142021c2ba85f7116d04de0bc823b1df103ee91b8b2481eb206c88e408d8d661b4a02ec68b0c7a01742be85a3070e023422188290cda1d0a046c68b0d061b743a189cb080e489c21b92a70e1220a423983c50baa193c3bd405d8dba1b7c05b84290c7a01745c9808d0402167c1308fa1222e384c2278407244e11f438492c10f6643143aa877b08c6011469681a6811b017405b890f10e21b94347868b0d061a3431e832d070e0e1486282770dbe1b745c987a100be01ec21482b3011a110c051814b1052114c335877b05de23e43e2888306a6338c0c5930280bb1b9438886e50c7a09cc2cf80b70852017407d920d23da028c3d990c50e1a052c44193270e4a0d4467180f50f421f0c30e823e81f7017404680b70c7a167c6e98449084e05f436e92272582101c862870d10521c243d0877b08aa077423982bb026e0b840c4890880bb051c05b863d00ba023407d81430dba167c2249227080e109c0be92c1218a1c3409b88290e121e841708455154905f61d7877a8287167c2248143084e03d20a3c3e10f31050e36e82830a4103ee90680a3218a1c343cc814b264e05fc3bd87250c3a117c50b87a080bb18f42cf8dd3016e243c43886dd085202ec05480bd02fa03ec0188d1b254e06946fa8449264e1ecc38687631106052c3bd814300ba36a498140fb8c7a167c6e98201016e1b9458680fb028e06d40cb8347034a15944f641b582fa02f405480bb0d161a34906836b0146052c386839b24e206946fa93270f223b1410692fd0f41065e2cf8147121e21c4224840706c227b405d86df085214f42b281a320fe1c2409b8f2d131a20a43cc8455224a35aa0a3c34d0dba10a40cb8199032a028c1b08821028e06f434180a306c21a3c36e81b5059600540018e370c1626fa0dac123102a0ff42d941478332065c0518407037e1c24862870d026e220c4c6882905c22f945e740fb8dca4a7a05bc69b0616025405b8ec112a6036c0da80fb159e199446789830176097c95540fba55603ec37080b71d820c2c4a980db036a01e434d85d9161a0e144fd8f3305ee3bec8fe40fb8bb24aac05b8ec10616254c06d81b500f22c341c289fb01f63bec92940fb816e3b04185895301b601e4586857d0d8a4aac043813f04921c1205bc147016e03ec0dac1b50af6323c8ef8b0d10b600d20dac3850d7902de0a3802714220c2c0a381b50d36287404380b70e0906d60a391df0d360c2c50e86dd010e025431e91f505324adc12381b8816f0c2c04a8179028e477c36e869b143a15ec05b80e101d2039c34b86c90681051e04a830b0c7a051c95c844b11160e140da81790bb22c340a08eff255506d631e814725720e1444580fb016d051e0a3829b028e07141278a09028e07cc0da8087012a0c2c31e869b01f605e4070814101d2039c13b8a1b202247a405185990e821a5c0e383418d8e04aa0f9c1470682071e0e2824f012a0c2c31e811d02f2176458681c7028240441c38e11017e07cc9554341828e0d040e2824f012a0c2c50480fb02f20384808812b070e13c21a0c147053717640e3c59f2021051e0e28087012a0c2c34d80310afa0e144fd8467038e1d040a38704838f1b7c706811d065d051e3058e1118c6176205bcb0d0bb1021e0e1830b012a18f404382d91e0a1c040a340878bb20edc760830b12a6036c58682030402071c32a859f13f63c4c95c84670b2e1a6c31e80871c6e123c760830b12a6036c95586e3163e16e435c869705ee0a6a043c9fb06c20c2c4a98f131d82036c95c8467012a053421486150b5a4aac49686e313aa18a486b82ab1d4e02dc1ca8341021e07ac33884d31e5a2aec408806f010e1cc4389851908ca27848928a948e2746dc7e78d4123591b8e36f8efb24ad195632a83b780fa02940599085076e27ec1c3849c838f477c32a857b191e477c18581c71d82254c06d86e310d20b0c1258a748dc7477c2cf86bd1619071e0e381b70bb24aac2cf824713f62ef495c46558386195229bc0270a6d136626c8d268d531a6c4e744d98a0633b223bc6a90c8e3fea19cc437071d0cb634d85a90dc61a5a18ec86125c223a2167ce371d510aa62cf838e8503171c140926684b7245c511423793b208120f6c31d05a616e40f6421d955207fc5114003865e0aa400f86dd0dbe00c4019821d059e08a423b851b222e1c8c2e2813701461c3492b87c512f6096c3d9898d077a436441a8755046e000c3cc42cf843a1e843bd805f05521b7436f8033059e028c0a5832d1f420ce422f870d0f32077430e83e11e810b3e3bd868b0d061b7400f80310066101c913897b0e12177c4c687b30cd20ef43a182cf10690876154801f0dba00c401991ff043a04dc05180bb017e0a04203922712f6495c972877b0e1226343d9825b0852018423190d90312387c3aa42a98dca1b8436f834d006200cc4b682a9156208844bc91ff043a173438685ad0ef604dc05d87c500e619ac5a79257105245dc4cc825b23da397a154c32f0dca1b8436e86df006200cc3d084d90a36445c39181370e1a495c5a7825b068e0b8408b8b4305521d8a26cc7a1065e1a2c34186dd0dbe00c4019877b0c9e177c1cd83610e12028c1968fa120da0ce40d0870d0e26)) (q (ReplayFast.packedGroup 6 0x13dc89642a9810e01140a682e10f6a1cdc154808322560bde21482ef886247dc89642e1829a021c29e92170ede2cec70b90c702c2438a154c34f077a011429e8d1d12c60e8489791330142154c6da90e285370cf42b0429381b22502127c42f201904163d7929507420044082417d810a01dc7d7804d085210f4896807508a6121c3e587c90e564bb403590fd000e43e42088261253a23e40be9126848300e4859872925be020c90a84290481054604284290866013480640e39ee2110c8068437225a038c1e6913508b60d4c0a88d91075105467b88039085201543d892df010605340a88aaf218d0926846872f0f9a2b6c106c8bd225907ee846842b06a24d4439441b587961304071c4232165030e2608b14815342ec89540a58cce44da00bd047002d0216054900d1ee2038c899808521c60294897815d2242030c1308ce482bb06142a2845726ba3d2a061cf7100b6038c899808521c60614052912f0a8a115c06186930d121a540558e4703f6431c0388be68153038c899808521c60614052815d225d02160da8735015202ac0568905201a3dc401c80a5225e1cf48cc8085225244b409cc429027106d605480ab015a241414d900c82bb15140d880e322660614052912f00de115c3b4820d0fca018489540e3818606d412490e30206038c8948f71007e0d9c149900d0492438c12790c7029e414c06180dd02ba2502127c15d018602a412742938492057487180c301520544863824f81ce05120aec14d01c644a4061824921c6040c0da8f71007e0d9a071c0e31ee1040e0c18181224e0afc84a40e38492038c096824921c62174895815d00a2030c6728dfd03ce478a071c05b0492438c06181b5014a44bc05482bf01c6043c8938293049e414c097803b10ba01ac895872708aa0574081912d00ea4492127c0c30152038c0878293057e449c12490e3014a44bc08a92ff226244b403a8453014a05f48974249855244a405680ab015224148068f71014a44bc1278248855302a405580ad120a4034052912f08660aa20bec05b030644940be40c38ebe030a15bd21b03e70fac0f942a99ee209260da88cc837b114c896415da01a3dc4052912f08aa06d412487cb02ba44a40de8487049f10a42178241a1b644b20dec0a50a8e44ba0aec15d1bd1030e052912f015a391c72491330186150489881bd225609041f88af1076a1a1c2df4241814a08fe89781f38cda44d20dec0a5225e44cc24180a9015602b4052912f0a8a438c482900d1ee200e402d85412262115c0da82b70e6a4b0c1208ce5034e147471183a7225216b42cf83f70c21030e89980c3201a06f40f9912c837b3dc40de80a5225e115c0da823f090e1f2496f82b6847f3dc4052912f036a02b42148433049e44a4890835b08421864154823f0ef90aa61ad8ed721f22544120429f8222425214dc2491ee1093e2148433115e0d6c8944249836a08fe39590b2818708fc8959133014a44bc12480c302a719ac89b40c3a26644b406190e3030a3dc4052912f049e054a14bc13d0e4d092606190e3030a0184052912f08ae06d412487270e5e1cac3d787cd22460a5c243866b22420d3421488af226d092606190e3030a0184052912f08ae06d40568e470492121c336866b085244d489b829f2242448c14d92c3052d0a7e45787330b86291214dcf71036a001c0354297814a44bc33591371ee22034127c5ad207909260618248847f02948979133041a40340618f71049219ac336823f226e44d4896822515b644a2124cf7121c6029489781b50003016c3e587c70e562eec000806a847f0294897866b0cda44dc9489134841b3dc401c81b5014a44bc12090b30e524b7c042866b086644dc112912883e73dc401c80a5225e06d441541dd80b63dc20dac0a5225e02b41dc81b522620f3c1e191291b1644aa0dac0a5225e02b40da81f3226a0f440ee41f3836a0ee457881bd837a44da0eece4f225106f6052866b225d06d640480a5818a031c80690e31ee201bc01c805b014a44dc0ee823300d643e41dc81b5048207cc89592a3037a167c96f8339225a116c93541f3814a44dc7b880c5201a0774120803900d60ee457841b5830a06d4899913107ae0f2c89489672255077639492df018e438c062900d03ba24d482941dd8e524b7c7b880c5201a00e406390e3015202040a6815117a6431a0e3c3ef1bf906d60c2818322663ee4893419788c2045484a40a5814a44c40cb80c721c60614062900d1ee211940529131036a44a402d894d0e5608e489a83f9037e4a8c45e8e25225906fe8598f70814b06d48948f7100b60314806803900de031c87183d700d61c9c052913308ca06143f240a5818a403406390e3036a44a47b8803907ae01ac39492df014a431c0a88080814b1ca496f87271ee2016c062900d00de031c87180a50fca060484a895f029a43ea052c0a901560294231845f225644b48fb82c9244106d67b8805b018a403401c806f018e438c7238e49217644ac23181b522620f2c0358727224a1f94893817f0302431c84a8ce501c2031c05480a50eba0afc1628a9716d506d685d912b08c63dc402d80c5201a01bc1f981b524d64b7c67281bd807209040428429055106d606390e3030a065e899854b2441062e2bf8aee82fb1da42a481b0828f115424387cb25861cac94341439b7e) (q (ReplayFast.packedGroup 6 0x13602680a1212a0364003912901c644c47b883d701f9013602a912b08d2013490d8045135501360428045010e1234026900d0e5a1dbc05090950a7a04448718fbf1c2a431a050c0552256391c72480c30062037406f80a1225e37f423483ef117502867b880c300aa44ac00391291c8e3924050845906ca44da061c0072252038c89880c307ae3dc2061c1010186038c09640c3800e44a40228087018644cc2a9912f02a23dc40ae897d2019030e06190c701c644c487392170e5a3dc407ec045216603564a0900c81872dcc0718101025901560228055201a030c14990948187035404380e32262001c89483bd0736130458a848d07f9015606a80e32262001c89483bd010e030c897848d01fa015206ac085008a013480680c3225e0e6c0719131010e14f407e909509820354518855321c605a48a490c682d33f8c7df40fd81c644c40039129077a01147b890b30e4e1ebc4b1913312be03f206ac04501c644c40039129077a021c29e84c11b8a1ed490b87db16761394863879301b61c2a061c007225211540508f7080ab030c84a4007800e44ac07191311ee20f2c07180d5225e3dc40228d43201a001c8958055226242cc393929501fe036406d9095218e130459d40d5800e44ac0719131008a02141e180d50f961cac0b4912d02da06fc806416d887a013206ac007225605c407191310786115423e8055008a021c29e8f7101aa05b4243900d225a10a4859908b072e1cb420187db0b3e1e4c27284bb20e244ca0b8c0e322620f0c22a835b225a05a43e58f7102db021c29e80d5049e121a0b4c0e322620f0c02280870a7a4b0c3958bdf0976130489990951ee2044485990e302fa4032003cf71000e42ec8974007800e40341ac815d085e44b423782b682bb038c89883dd1199001e0719131008a02147d7804d1a8610f4214912f225a114c7b883dd01aa1f2c3e4872b25da43f403590f9000e09842088dfd044a11fa06ac0451a8644bc042804d01c644c4043853d07ba035208ac3eb1ba244d2071c0e3022a04ec0ae912900aa0d646a5908b0c7616520aec0871ee214f40ae912f0ab2152c8719133030a05a489681b1030a016c92e876882d3038c09d88bc82bb04ec0718f710142114c10641159ee204549a0414789d622f208ac087010a01140268faf0c7e3dc47238e4904c209a40b48d9522421e8c899855b225e057487140e3810a021c0228f710a7a3924895813b01c644bc4048455014244a408a8429028e121c2d687cb0e5637f485990fd201a43e47d784470b3e09a4777861282d315346ca4115814244a402280870a7a0214725908b201a0d6c859912d0e5e10bc94540e3827644ac04380450ab2152c871913302d244a408a84ed212a13140718fe082d3021c2a591331ee244ac1e0803f00d6065c393413b89d6021a050c045010e14f40a8908d062e49fa022c0870a7a0534022900d02da059c87190c702fe0284894813b225e06b40b0c76d0e5642347b8413b814244a4022900d02da438c0b390c702fe05c4043814d0a7a02147238e491ee200fc0d6876d0e5601ac1dc83d7254644c42348499088a1e8a050c045201a05b48718167218e05fc0a68087014242ec7b8853d035a1dbc9a08d4f0886391c724826104d644845188f4a81430114806816d21c6059c863817f00e20534043853d225e0284895806108aa06ba050cf71008a40340b690e302ce431c0bf80870a7a05340d6876d0e5605c40428e49014243f487c8d0f1dde37f41f58df281ab10a421e81bd090d028689783df226a35bc9a04045810e053429e807f008a44a47b880a121c603548978161077204ec40486e906b21dd48454161a166090439691330ede258206ac0d5218e05a47b880452252021c7238e4902c244c41f987a308820e3c2cd85a1222905860a690bb22560f2c40e40d58142438c7b88039008a44a403f8087029a14f404281311f7e05dc3b6876b0dd61cac95d92df2166020c1dc8429027603541ec856281ab021c2a5908b226604541ac909522560354153413b8ace159442e880881430114894814d010e0584863829f030e02842a98559226644c48738753252643a427e91e9225902867b8805b00de44bc05091350276035c22a8453225644b41f588bc827744bc7b887310e4e4854859912d077222f440440d7830e1f92050c03907be379c214842f225a3fdc0524045810e028489880d7212a01141b6814d0a7a02147b88de9225e15648718e170eda1dac39592df216649cc04192a3226a10a4234934a81af028408a91308143035c84a80a11ee203f686380870a7a0f5c859872d0ede3efc08890e28143035c84a80d9029a02140cd8169014244ac1de80fd085210cc218912f225a2ef49298e6b04a63da46e140fd808a379c7b840a182c2438c03c80d7212a0364022814d010e14f40428e471c92028421480830e6e1dbc0d68185030644cc89384751da60afc162832701fa3a5c1b183c9051902860b090e300f201140a680870a7a021417780830e621cdc3d2876f035a02840c281832266449c23a91f7163e23e4896929d0fc1035e022814d010e14f415484c1097a44ac89980d702c2438c70b876b25be0bdc04140d788ea01140a680870a7a035c21480830e6e1dbc70b852f21c5035e86380d5030e01140a6843501061cc406b813b23ee) (ReplayFast.packedGroup 6 0x150c0d740a5a17644ac000912d009a3dc402d83b90026001422e818500ea06bc935853d25da3c54214849481430f34054407f9ee2001c829805b000244b4002845d030a01d427e926f0efd01367b88001225a0014003905300b600ec14b806a808b00ec03592f10359004e0039053029a05646a1900c8017002c7b8400d88621b5a005c05b07ae4ac45c04005800a06a40224005a266002c006880922660014042821e801b44cc002800720a602140068f71007601ac39492df002611ac2a584970852110c06f4013800e414c8998f71007601ac3938001225a002c895845b00c201d4009909503021f92009d133001a004c806805100ee001458a800b22560004896845b06a6001c8298f71007601ac39387af07461ab403084cb00ea02147238e49009a05fc0818183218e449c0708ed311f20b1489b835f0b6a00d40e9870701a2034c33c84a8809b0004896845b00c201d43f24013800e414c0ac815c801b003429840058a620014006d129000244b429e854b225e01547b8400587720004896800b22560d4c22d806100ea001c829808507ee3dc489a803b00d6001439387af074616bc47c9125224d002e042800b014214c2005c4750a9636ca000c00720a6004c00690e3000240340ac815d24d20004806800d21c6001c829815902ba002c8948049002603f42148f712546379a000c04d087644bc00690e3014a44cc2a28457085201fc00040a5814a44ac0fc80e2814b0034871804d087644bc0039053014a431c038817f029e11540308547035d02960528333009a10ec897800b22520eec22a800d21c610a489985450003121c0008f70814b013421d912f001644a41dd8455001a438c214800720a611c489980a5030a15140d68487029a053c3e390c708c2385484a404d801a438c0039053010a013489780d5017a11c489980a5030a15140d6814d029e0264863801b028903666cd8f7081ab3dc4026912f001a438c2a3804d225e002c894908d0e5a1dbc06c80d50a75036600690e3009a44bc0039053226606142a28337014b002c0b0912880ff002c89483b9077622f4895404d801a438c07e8012801b004c042800d201a0134233843b025900360378013000e414c08c9095019a0034899818f009a01fc8958a31107901fe9348012809b004c08c9095001a44cc0039053019a002c894912f009a44ac45e83f11bf901361dd845500830a9c262875b0f6e3712005c013000e414c020900d02a244ac026815d02b2438c7b8880900161c9c08c909508c20034899404d8026119c1f9814680831ce40098e9907ee0fcc897913508e60292009c0d9000e414c020900d2262004c214843b087a44bc8948f71211a1ca43d4894722560134298401388e2239c03f9129000e414c00990c7019e01048069131010a02640a6874b1ee101fe23880130082403400380851c8e49d484e8e4b0616211415081990aaa14e2017c5530935004e020900d00fa02140b6913308e2067c0608013029a24c493d802f003600c40738099012e1ddc118843f048a0c0c47c892b10fd004e03f912f22620104806816d226611c439c9129079e001c82984b30092067c042807d0182044484a80cd1afe1d243a787790f5e1eb468e912b23ee489c214837b002604e47f8816321c6152443941398c320b741298243224104460b691330082403476e895e80ff392472380850082403403f80d982da44ca03fc43b033e41c4410890b0062007c2c3816b24a6026c31c8e7523e64c72020d131000e414c03f80410272438c0ac816d02ba44cc06c90c723d244a425980dd212a21cc29e82aa81bb04444af40d98272438c003905302b2057489880cf01ba1d346bf80d881bb1db406e4139880e04e489991ed02e105de594913282e3001c829815f02b905b6203813881c711d41b092a70c3247dc214800720a622f41dc853b01aa067c0cc81a50ed61da43b890c721c6449c94992df0f9a053c39f80e31baa0b7489791211d62121c22c9136827344c4896800720a63dc401d805b02da44bc1ee854108ae01ac393872d0e5e1ebc3dd87db0f9a121c2148171027244a4259896309c244ac78e8249213e186420285ad0b8a44dc84d8527014224cc3f241718a8244b4003905308de44ac25d84b109c104e6898816d225e15047b883dd08ae001c829803b00d61cbc3e68139090d05b68988f71010a119c0b6849b085210ec21b900d22520f5c466416d9ee202140b6832b1bf905b629e9131000e414c01d912907ae12cc03587270e5a1ebc3ed896309ce44ac1b0929b0bfe44d20b4c42300d505766fe8f7102ba339440e8d6f1011057689791291bd23dc2008c01101ed05461f488bc828f10dc07e8c4321c504be0c791f8825b156424d41119d6e360a07ecf71000e414c07e872d0ede04440a6815912164032088c467010a126c29e854b035a061489940fd800e414c01d8467010a01ac1dc849881c7001c82984290876037e18d900c81bb05fc0d540d9a3d244a2050c0a1225e0d6406c901302a503660f9912e81ab001c82981a30332067c84a90e3218e053c70b40c387e208fa050c04d225214f48978f7100aa051c8964055a11a0c5c56d404da25244bc29e8f71211a092439784050f9a2b6c896909f0b8a054a022c12f000f011400391290142425406c804d225e05447b8815d01a9))))) (q (q (q (ReplayFast.packedGroup 6 0x40f4478415da00a0ab20adc5ff0d0a2e7467741598afa28b20aac1411336173c31b8a8b16ee18b20a9c6b31d3d054618582a081c717fc1088647103e14348ea8b9d0a261c7c071866e82930c3c1d8402f861600ba0a3c979031505162f9866e827b161426f40298cae00a209cc69b0a5104de3788648825f0a0c427412d89da42645148562822b0b6402341118dba000c212410585222f8a02ec6e100b9040e1828ef516de3e2a07dc3091bb103e607c8d3501f62ee207eceef010d03ee05b8a2a81f32d7c2878b6081ef17fc10840e7a132021a071c19108ae2cd2020c6d10d6618d43b2804081c30e0c94c40df844e00c206cc57d1411035e6c28ebf07823aaa06ac3070541034e13e8256811b181404640d19eae021a067c1ed05c5030e0f58a6d04dd02f683785a481530a4457b40a594e22a340aa83548143497c5a687d481330c849a64097a0962aaa042c6470c7e03ea03fc5811125016e35d8aeb005501567f4802a80a317fc490404d89224942024c647129501062bc85a31c9e210a01dc30b012a04dc43440318d421f8c2dd402f811e09ca007cb0114b2003c52f83931425004e29e8086801f297c2f98a58801717dc50340078312448a002caf5001d0006002800b000204548944001802644c400283b9000e414c7b8803b0016000489684b303f6071c8974013800a002c1f680c2800b00148718041225e004c018817680270104897802f002644a47b8800521c602141eb8e19226100c600390531ee23d8c000912d0092002c017921b0062004c8948351000a438c39387a519c6431c0c98145038a1462024c041225e002c042807e80830004896801322523dc41e9908d00aa1c9c29e87a50a620bc48649132805f004c8948f7100160004896846908ea44bc89983d3211a015458a87270a2e1b6a009c00b06b2404c00590bb02a644ba005c00521c6002c8958f7100260f2c08c91308027001c8298013000244b48958bdf0f6e006e3978f6280270014871800b032a44ac0249131097644cc028802f22560124898800b000a438c02080511ee20f2c0039053007602140ca81d1097644cc25c84bf000244b41a9845b00c201d47248013009a44a403584d5099a1c9c39487af25be1c7485a805b021e3b4c00d80cb218e1c1c07c91470ae60a2c8068715101e2d047a387830f1a22341588b8280b744ac024913100160014871804100a23dc41e58001225a001c829803b00d61c9c3d790b50b5a1ca496f87a508b6013426a84bb2266004c8948085032a07441a9810b2486016c8068b410852104430c89be80b70014871800b032a0004896800720a6451c0a290c680a344ac0249131097644cc020800521c60004896845b0a7a154c89783c31ee2013600290e3000244b400390530076015403591290e5e1f342438429085e2d048064049800a438c08c800a80830014871800b023244ac89884bb2266001487181c50a61003617a8fa0801744ac000912d000e414c7b8803b001605a4005800720a642540668001225a44ac22d807507722024006812f226500360028b2921c5002e7b8800b212a44ac00290e3098a13048999131001a0ee45948808801b0014871854f0332001c829803b000244b4895835308b601ac39387af0f4a42d40068410805f47ac8974013800a438c0cc8001225a116c84687271c361e94784800d8c8a4c7489b400b800e414c84a80cd000244b4895845b000a438c0428429001644bc006912925460104899846b005d003684a800b225e10a4895800d201a3dc4000912d002606d48984013800a004c871400da12a002c8978429000244b4895845b000a438c00390531a86058c86381871ee200ec006913100270fcc705400d8796130403581050e4d002e2148001225a0014871842f08564034894805102ca431c23e800720a60004896912b08b6018403a8f71101200ec03580d70e4d00160ee8005001644bc2a28001225a11740c28075000e414c0ad81ae801700140c28001225a001c829801322520124005800d07720fb47b8912b00d61cac561400d802644a40028001225a001c829800d201a10c418d873103ba04f2006c013001a44ac951805a801b0034026800a80b7001c8298013225201240028185000244b4561872b00d63dc2026c0851c8e39246cc801f006211a402688370dd605ac0a48957012d013622287df1d3500360068001225a004c8948351000a001c82990c709fa1dfc3b381ef19c60dcc06c400d800e414c009912900920014000912d001a431c067814f09fa013407b400d8142003484a853d000244b4002845d030a01d47b8805b035e053470a400d801602842ab853d000e414c009912900920004896800508ba061403a80851c8e0334439800d23f2053480684c522563664018801f029202647bb809681430004896801322520d4400390530092001422e818500ea021424a849d085211a4895806125921eac951837a801744c4000912d00ea004c894800508ba0614005407f88d22f52026c36f0efd004e0028013212a01340039053019a0004896845d00ea211a026c4c50151004e02683b900260004896800508ba061403a8e471ee2016c03f90c7014244d405e91312176029489583531c2a360c0d78ac30a7a145c96183a90b5a18543668ae1092902f602d8001225a001422e818500ea) (ReplayFast.packedGroup 6 0x101c4c38fc51315020e31d86df118e23fc01482eb086e10f419386f311b2177406440118b16171c2e6821923821adc14886df1cae3ff44db85cb040a28e48b98037009e2a4c041811901160044463408b8b9a2a4c2e684e3147216c416e82a50116227c092893505821cc48b1879b263d022e35b81ed0522022a08cc5cd0b8e45cc27185b10d6e07b414882dd054a118c1e081ab0232231c16090a11c7a227c045c55901160582008c01101073e347c7834f096a10d40af873b06fd00460d59169096a10d40af80830e6a1d343d5801106fd06ae14882dd054a118c1e0811905820bd485089930355046600685b114960a9416591610232424444f41bf83da297a0dec1ed149906d650a8b11173e29020d7c8c70c2d06b635b907d0cc217520d5d0cf219a0f0479d41a9a29a13620cfc0b50c1d067670083750f01066e36a86e92145065e0cb8cd483331afc40c9249266626ca0cbc51113f906360c68a00832738dc627418d8a22336a0c5c193031a34ba0b1c163032634bc35a818b18ea182c0cac413010d064e5968a9f246e348c66e819310d5062e0c68d2f0c06062c69191451659062e0c68d2f0c06062c36188192492065c0ca81f71e6a2cb20cac18d1a5e06540154197832e280c2888cdc832f06346978197005602dc54f4197831a34bc301818b0d8620649248b2d03ee4ccc5ee8b9503da30ca0caca9f19ba064e05b85111405058e0b18d22831f0c14777418d816a30ca0c5ccdd099e33fa0b1ccdd02c634bc91b8b2c82c72cb40b181ff0316021c25a8f571d7634a20b1cc7506ee17d40b181f7153e1f9c2ec8cae82c71a64400816283171a647fc816397ba021c3f3886b0dfe096207acf7f1f7a16dc7eb40bf84c6082205ccafb005501d66098c1b14423052039c1cb0e06439446889ee80e30254840406f8bce3ad2036c0ed0075011631b84190c4218aa006c045001a42fc022869f0d462552006c06d00de206405c8075008a0b8c40b91d10f2a0034459896b12e21a9403888c9049a03d4039830d21e2062c04a895d0a16248a039c6f9191202fa038c07100e60ba207ac85f0a2224da05fc643229e24ea012c24d0a6e0092006c0b9001a09b40434075860e011417187f700ea01cc3118971017e1c0c4b4850b125202dc2868862817f00347ff40b990da140c43a406f80da07b440c806f0f2a225c4618795112e140c462406f912a140c44c400d8dba00340c7406d90ce01b4022807500e602fc40c88170fee474447d862311e601bc318830d0816322405c406f817e20643ca806e817f01142ff86bf0d46237a036c867114a011400a806d02c623ac07a879700de067405f4163808a024405fc8d50a0a2392022c045032e214428888da8173132449d4045831a0114043409f8dbe1a5c17d8f3301d212aa037c8c1112e223a022c699029a027c038807500e614f437f819b1b0e0c2c00686651dde01bc13380b92196059c0b1906121d602fc0cc83b9008a3e2205ccd87001a1a6437f86651ce239ac2af84e921b20d12037c6990dfe361c00686650172064c80f8f1d203a1bfc03780731ce23f04735901b2042157c1dd84e9107e24020c9c06f00ea064c1858d87001a3bbc131900b00de01d41198efc817f1bfc6c3800d017d064e6c3800d0d321bfc3328e711cd6157c05fc4e90325003603a806f00e61b7c438800d1b2e06546cf400d90e2260c36f8095265a067c006825f014602fc972419f90e236bc03a80731b9e39cc41390391ced066e0cb886683331bfc0b190a5060220e20cbc0b50319065677f86e28327361c34c80b90cca064c483893d126e246473683750bea1faa0c9c07500e6143c4808923073224920c7c90f10e1063649f850312b1062e6668681046106262c581878d76003a059c323064902c603d807d016202cc860417d82fa082a0c2c6ab094905fe5d0827682fb00cc31c8589049605aa0b8c07d0f1505ae51e862c82d3015c1fe415b83c6442205ac2d9016904b6187806281ef275404340eb8446063205ac701010e0734096405199a2143c65240218996021c0b585ff00a203dc7c38a2f02fa1afc0e28819103e49243fb871f02b600842468aa105be105c04a80b51156134466a40b5870e2c0c238877706d2416a010ca2f099600845b4802b1ea61a6c0fb9333053a0a8c14284b1192a2f2c05a86df060a03ac55c89d906321adc303895b0955056e2ff801513e22da401583710f4e3d4a07bc17f0a0617fc07b81710d461afc40b91d108ee21aa07bc05102fe05a4043816b0a0617fc24682df0a2a056c07b89110d7d056e0bf8503010e206440b87f723a2056c824857682b72c0c71b840702b61a14957417f8a0a140c04386bb132a32744f88c1680a305ac04386bb00a226540be85030a0a2a1464e863f012a123420b82de82fb33ec2688cd880a317fc02884af0a063e1c490405180a205de91b8f5282e3127c66340518ada05ac2ff817102ee1a8c35f805123c220641b681f70fee18920bbc08519a105c653e85ff0d461afc40b91d10b5611dc53f416b82d605b64fc89a682d7021c26884d702da144c2838cad02d632520b6c9eb0a0a32b44ed816b93e228d20b4c087099617fc390869f02d2005438187d1039a11f44ee856282d31c84323840b061a1efc5b8416593e200520b0c2cd11ba27da012c57b004a)) (q (ReplayFast.packedGroup 6 0x21c7ab8413182a1a24031830d1466032c41986f70a3e303a065c7ef1d9a305c1188a508083032460c8c1b0c9601040a98c148083032460c80b91836191c3258c17182a010436a40c98172005402a81f716a617fc8e38ad48173304c05c8c191172306c0648c150b02268c0488ad514a20c2c7b68ba5049a229c5168270819317cc5a986a50d7e207c3f789de817302e40688c148173304c5a98ec915a902a69998ad4813f1e3c6098beb0be216b460c86151fda2064924829d03ee1a443e08569182e191406f40678ede019a02cc0bd169900460028011010e261435b80590dbe1a6c2bc82910d2e0c1464b81c523b608dc09c4011800a01640f6840c800b1adc2bc805910921a6c14883030c7a032c36f85ff0172001405b8087122603243f3809f061a00440b6409f90920c0c36f82910d2e027c98c9187015203a45c585cb0899032605b8291109202e436f869b0d2e17fc09c80e926360c340b687e7002342248ea851f002214444e040118c8e3362002c00500b207b4008802b1716016434d81f70c7a014440c92490fea1b7c18186bb10b2290a002c6b70af20164148869b0dbe03240158201000a18f434b83030d76194417f91870cbe3da4074862f04e6365410b8705061a1adc08191d710d5040e15a82c1020502e636f869b0171032e02c82910dbe00142bc869b0d6e00848ef8a65017344f42288537083d016602888190022016405c80cb0c7615e4924933303ee16a4043810b016e2a8c02888190022016405c80cb0c7615e4924933303ee16a404381090217492499f80ed0f2a0c244899081039610f450c889c821302e402c80b714a9032e05c8059016e1f6205cc0b90022014440c9249005607dc9998bc50a062f1a05cc01100a22064924802b03ee4ccc28785051795016600880511032492402c802b03ee4ccc326808b8a1e26c202cc011011600140fb80590172253c06540e380ba09b2065c63b0af207dc2d489cd071a1a6c043922f0196260402e921f1379032e28386b700a220643ca9249267e055c30482e7061a08ec0fa803502164d0c60740b983ee40dc437405980b202e402e89848173021c136898481170044028881924924ccc9174005800a38dc169907a8023021c7a980cb01c6181c253830d0d361adc2ff863b0022022c05c80b7243e04241568d570a7d04262bc8b0923ae2b9205cc0cb061a038c30384a7002215e435b85ff02122c248eb8a24811717fc36e82ad1aae02e2008c0cb056a0cbc06582b5043618ec0718607094e1aec18685790d6e17fc0458011139204261568d571449022e15a82c10c761a6c05b921f0116040e08681090255038e06585790d361adc2ff869101c6129c081863b165e056405b805d243e405c045821b05820ad48c6810d02130494198855b12ad040e06580e3094e0c342ff8103055a355c20741038af21a6c35b86dd0c6a376c05e89d7057a381a071c0cb061a15e435b85ff1c6e001415a85d70c86475420740cb9ea638dc253863b0af21a6c35b8051102e47442ff8785016e2cbc05c80cb055a1aa45848c31173a0d5c32189c911fe0a44182809e8197412442a8a550a3e294a05cc0b9162d01462ff90bf0d46084459185ff042242fc35180cb0bfe1b0c1088721217e1a843518d111c6e0142065d2371a1903261018c8f005502e62818162814b072c18489d502ea260c11b408b8d360d72006c00d01c5020e00692c880f300341d94077801a1d1a033c00d0ead00660068744800f11e431340058c0e1adc0ca80050bfe064a002c6071c6e15e434d86b71d1a0064033813d000a066c41d8feb0b4e44041c18887121a250c5a4813704b641a2002c60700ce0014003846d00ee15e40d640078af2181c033907d00ee45f409e80050806001c1ff407780ce181c06487c080cf00142e986071bf9001600c86071c6e15e435b85d70c1a019c10d80771e3a00141f683e716ba42b417686cf156501de71b8082800b181c8c483ab0af2175c71b8f1d00ee0fa400240778c0e460c71b8579215a168c8b882ed0dd210ac36786d5198100162bc86070bae3a3434d8b5d080a0e2c4bb8005121a039447e40198032022c32185790172181c09e907d22fa02948c680c9000e0ffc23e903a800f181c7cc83f30b424624003918308e60b3a003c4550c0e01841dc85ad216a1ec43da92c325be485c03b8291131e07c415e807922ba459c00390d480ef181c74685c90196243403b91992059032e15280cb01ca03a48538bcd21a90326303857920fa3e6410d813d1d1a38dc1dc869b0d6e18d48ef8ddb017a0384002890d01d22d240b590d520d22e2c634902c814b181c2bc907d043645f409e8e8d1c6e0ee434d86b7054a132c01084010806477c1c1838b000a243406580e501d235cc85390d50212460a045c6070032174c6b340198af2181c71b83b90b161adc8c885d70c1a0eb41d580191f32462422c808b231a0fa48568ddb22e20bb4210803f0d9e326c8c1408b8042020e8fb88fe80330fb41f3918d1bb60082008c617037a00440f6808300322612041c617037e00ac2b8838d0b82253c36f82910d6e470434b85c7037a173410c85e1006a03a44f18b4906520c34015838d0c7607b410d82190522020c01081031f161b0c3758819102e1fdc8e880870592022c0b788130ac9022e1648a0b014a) (q (ReplayFast.packedGroup 6 0x3872062c0cd021e3792061c0d7077203ec37786e70dda043406184010242050c062811b1bc9031e43f8206818b0314152852b02463872062c0c5045a1ffc73140c58cfe19ec7a287d70bb5030e06b83b90d361a641fc860f018604042d6869b040e411c07d86ef0dda031409380c703c621fc0f58279054a08f447b81070221031e0808127018e19fc33d86810d32177c23682bb05a20b6c97381bb0a7223dc06481119db225cc6dd40c58d3620b410390470cfe19ec34086ef0dce1a64376913f1c861c2c08e85df02fe0794955846d018a126c75e88f905a24712061c69b01f6030c89f8113045a372a061c6990d3603ec10386ef0dce1bb40888da702320b6c08b8347045a030c6d84119857208b46d8411181f6035c1fc810f1bbe375c0938ccf23da246a087c69b105a045c08782b9022208b47264111857204441168e5c822312cc084410f8dde1b9c34c82db03420d1a086c0d7077203ec34d86991ae235b46c2834f07f220b43078d7d0b5a04146a681131a9212cc66784bb1b02068c087810985a60102082c69b105a081c37786ed0982333c1d28d490f6a390c385921702fe2cec0b38d5081af00348e080d70d3611a4516921a81f703ec73f80fd80ae1a6c37786ed040e28b47178397088605fa07dc69b0d32359411c8e8b0c2e183c1f785ad1d0203ec116800081f70a046a08e8e81f3252410e403f807e00f471540d781ae03e42618d7081f30efc1e68d6c81eb1a6c34c829b110207fc5b38d0a81b3053c702400b8d361a6400540c98d361a641ea40b98c8a2622031c2471a8d003600680b5010e036400680c900c626e405c8ba280c7003403186b3010e1bfc27686d300c60bf406489b9001a021c37f86990bc2181469a8fdd17ea054452640c9801a144403a406380c62fca012c0b106060092031c06305c902e636f818e80c70bf405c812d01b200340318a411dc22932031c0b901b2003406489d1054a03640068ec900c634d41868b4f016e044478240b9817228ac52682d701b2003407d864b0b5a00349658a6905aa293205cc64b0b5a03640068699017203d418581510de608a43bd40f5810e2ee484c800c817302e400640d9862618fc40540798112023c3188291064e3a5489e81410b9d003627a80d90bfe003469a805110321fa43fb807902ba2be4156869f25b62ba40ce851113221b0418e407989ea03d4006c00d09ea021c03c8bf900a2206492480f903ee00ac05b8a6e81f31c0c588900910d501e600684f501b2021c07c85ff042220649248079005607dc14e867501fa1c0c18481cb1cfa1fea07ec5ff0422207c38f88190fee2fd432387cf0c3e10b45f44079801a13d406c8087016e29342ff87030612072c73e8c710a06316a006c4f501b2021c42686630bfe084440f871f0a7a191c2058b9d0f9e115c006885300f21f1c8358486801b0034288890281f3224415680f91322003457c40f9855a17fc56887030612072c73e8af881b313d406c8d35246e0bf207ad2371a69036627a80f501b207dc008805a81b313d406c80f500a2206492485ff037a06d206cc0f501f213d48ef857b00a22064924801100b618540fb90ad266603649168537016e274206cd1df01b2041445840f989ea03d457c801109ea014440b91d115e62c54325902b15d903d627a858b01f217fc88e80f515a229348e3865b03ee00ac2ec82c7008103d640b91d110321e5492484f50c6a03d48e381f704f63c0c07e8a6310f2040e354808681fb15ec40c8795060e077c05b884d133a08ec89c89d081eb285457c80f5159210240a440f5a3be009c29b89910a262b9a079c7f910623ce46d540598c6a15ec35d805b0c2a0162073cbaf115a1c6203dc07b00fa378a033c0670361037e416827a81a30b8c25040cb916a03d2064c6df01a102a658987168027308405a8b1d0026341c0ff84d90026341c17180511032492405440139522004c6818cf901c6141465140a9a66607b45e8405d924215b44bf4041808201d460c8a5100ba30540548005182502a656a8075246e306202ec05d0c96306a02ec04100ba039c60c401988ae006202ecc1b0082102c186805d052229441189187096e305a02ecba51836017404e8c1680bb017460985ff15aa2e7c0fb85ad00b501d6073804080bb306c2c585ad0152017403a40a98d4e192c157925480bb192c2f1805d0cde0324402405d88ae064402086a70c96178c15288d700320d2418a805d0f0e02a452387f101931fa40378ad48153089c054405d8d4e192c2f1856b0fda1fbc6f840318c96178c2b58031044e1792020c04117d6032460a809f18321a6402e8c130ad6021c37f80cb1836192c2c68bfb1eee294202ec0c9182a2d4c109805d17f6032460a804117d6306c44288070fe62d4c357864b0bd60e7c606405d94a218ec04f8c1900ba032c068c30301f9032e0648c1518362d4c0968ba4813f2d4c56a82870082032460a86bb013d03260658c1301923064048907a8197032460c8b5300822fac2fe801514a22b548e381f70056077c2ec8ba5146626f40998c0e8193021c60d86ff0192304c34c80cb182e29446c380f281972d4c355804117d617d42b686470b1a2fec528863f1eee28cc25640c9810e181435986d88083032460c804101731bfc04340418192306405c860b18362d4c60686b10082) (ReplayFast.packedGroup 6 0x1fe032807f0142030402888190fd217fc417900315350306003806500fe162c02186dd129218dc07b40a181420314060800701850316003806500fe014440c87e9031637e47b68bd90187333404340a180ca033c03f408382d6034c128923080ff010c03f810300fe01940c585ff0106010c18480870e06072c73e8a9a810701940c58043016e00ac0fb80830bfe03045cf80a0818301940c585ff0422205c8e8869f00860ab475184ff010d0286032818b0bfe18f40218087000e0c2438181cb13aa39f46f740838206010a03fc00700ca062c021830900fe1c0c0e58a99199a17fc73e8d1e80ff2a6403f8bd71a2e01940c5869f217e17fc40f88170e3e474405081ed01062e42050c0650d3e010c68f88651d461f3c654830d08fa08aa041cb2700ca062c34f90bf1032492479081de80ff2c9c54c8065031617fc032804304221d445cf881901da07dc3ca803b16c9015e10888190f2a430c02b913880cb019462740778af618d42e8816b06b6107400f80a1058501ae1828291064e0be444d8253027e0302032c0651a42010c05b8a9c80cb01942fb8007100a062c021806b153a0c2c31f808513f6176495c8d2b08361064954847d087219bc321807721fe091c004805302e2036c4d6855d010d01ae1b6806b17b63fe4595407d800e1adc1c08b4901d205e203bc6430c9606a2035ca9d0316010c04a808521e234aa032c06b1655010e51a8043130900b60f686b70bfe18dc6e48a570c862e7428a81cf005a3212025c0071eed010e025804305a61d62021c0870086038c03289970a262bf2032c0651096021c071879303ee062c34f85ff0331010e0cb8007010e1c0c032884b00a2207c38f88190fd2062c2ff80d5008618fc188921f055a27fc5ec890f104a14d2035c1ff0ff901960439099009702d4025818c80af190c03f404b930a015c04380e30095015e4d1819680971b2c64a851313d5010e3c988d313c900fe2f4871a803707ac8a6400b8f9a01da003c04b007e16b400580070d361bbc34c86ed0086081c139801b1af235746b28d6100be08bc6c2861700ae01ac1b68d790736115429983fd2586046c09191231a9a06046aa40578772361434d8a2d1ada456c1fb891f12de35c46be8d7508520d4c85a8105258635343e581170bde355200dc6ed0dde1a6c103887f003a09cc516882d0d3208e41168e591cc6185c1dc8e630b5a006c726908d0e4e1ebc2998e510b8a19ac733401b8d3635bc48f896f1ca2395404a8deb01fe1edc00d8db08097012c0f28e2f00ae2e2c005800700ca08b472c8d931c9a10cc1e988cc80cb001c0258b8b03ca38bc02b8037007e002c34c8d791aba35146b6822f00c901ae6b8866b0b8a3622032c66b0e7a10cc6c28d8906fa17146b8404b8016010e02180fd1ab1010e1198064807f002c34d86990c1e34e40648d8480171a6c34c800b0c1e34e493b8d85018a1a6c37786ed03c6031a005c03f0016001c2e685d31da219ac772403f8016001c01f8d851af2171c3358d88807f002c003803f1d663afc2e3866b1d8500fe00580070086171c8e6800d07fe00fc06240438b5a001c34d8043009619ac75785330f624b7c39e82331b46056c720404b9daa35047524043807e010c1198e34808719ac1198e40801708e4005403f80ae1e72005c0070cda35e2003c00b0472001a005c007001608d46ac40078106001c1fc80cc800f001c041848b010d001e005800701f638e2003c0d70016001c11980fc800f002c041804301ae012c06180c507ea00fc1dc80070e4e01aa003c27f07ea1ebc11983b91c5a38ac1a790b512c60e8c7188e3b08c601f411e80071c81030e06b80830016030a025c0d70106002c02580c387de0312025c083009610040058e3f0b5a010c07a848d0f3e3f0c6bb80c2809716b402540d780163564032808300163564021869b0dde1a6437680d7091a35940ec82b504de03e416d40d78016356407a8d7c8107002c34d86990106185c06240838d361a6430b8d848087010c0418d8507f24702041c2330086002c34d869918ba38fa021c0d70b5a002c06c80430772020c6ac8e3f1c5a0fd401f8e2b069e01ac39387af0746118c72085c701fb08b4710408380860ee406c80d70b5a03ec1198d851ad235c41fa80611ada0d3c1138d5d0b8e362423183a32586020c6c081910dea03d429e852c8107020c0c191ed1aa903ee1198d7c80870364005869b0d32003407d80430c2e3b6a021c00d0d3608cc6b48d7100c20ef46b6838f086e110c2148d751a8a116c02181a7030606446aa8b291b0103ee6ac8e2d079638e206cc00b01b21a6c34c83ef0c2d03660628d8481af012c066cd85001603161198e3e80971a6c34c860e807f00fc6b6804b1ab1002e07e800a818723bc4ba400b819a031407680c30bc2035c07d869b0dde1a6437681e30f3a081c0ad8b3710fe09e42ff8b0b01e2002c4ec81c1024611a420040cd818608bc11c8d5c818b030c34d86991a72035c06180c5019a03641178d5c800f1b9c14181a515fe001a06cc2390185033634d85d3227e19a46e040c58bc204ec20040c381ae1a6c37786e70dda030c1f78d85018a050c89f80c9845a398a062c0d7018603ec1f783ed1db6333c8ba84b301da361423480c50e9603246f28127097a3b7c2a992068193042408b8ed301b2)))) (q (q (ReplayFast.packedGroup 6 0x81c319910b13e22a0201cc05110321fa448e82a5042900de0bb8b68806b0dcc0064033810e000e18481150066000c03880350dfa228c0214035800600cc038838f0e0604540e5853d029a0f9430b90f503661dac96f80352066020401c8fb0806b3ab40618fb10466444a001c033001a421431e826d016e032403988550112023c01a800310820e4424c84db131900d6169832e8067072c2758eeb006a045401985ff0bee0292019c4eb1dd6072c0198035934209b2019c03309d63bac28a89f308fa27c4277848b0926072c08a805d210a0c2401e80371172037c13d8a2d13b22c6401a81e903ce078c0348d1b0f7a1a0c186812f01722b142eb93591a7501a618481cb13b2145402e90850e06031406180bf0fba450c42a83c9061a02bc9ac869d00422f845cb8b38807b07dc13d80a503fe2c1201bc0a506f2389c4e140338e0627c427789f303960ee402e853d0612053407a81b30eda4b0c0658069103a45441368037007a03ac2f68397006628b44cc8f4e81d70ee4079819f07de16b4075910f018640ba075d0b51cd6444406190308197053429e80f503661db496184ef13e627c40e583b90e06017406587b301e609b40cf83ef0b5a3e9c85a8e6b1f51032e1dc81cb0e063d7c2f683e71f7a3f1c85a85ad01d608a406540f58e06072c07a8f510bda3d7207ac70313e20ee40e58309029a01a440e826d01ea401c061823321bd03d619d85ed072e28b411990e081e743d47d8881d22a240cc01e80c3222503be0e28703069502960528c3d15523a140388b50814b274c50340918a0a0062037c5ff1739019636f804b810e18fc0624013810e029460f8ad700de2ff452980650dfe012c009406596fa30940528c1f0bf62b5c4708041184e3c941088a531032205c3f492490f2a1fdc28791d117fa02443608c2300da01945d3406da6664cfc0fb806c814b294c0378bfd016e2df2037c50f0081004e0ff8c27174e3db49998c250f0e1fb47fc8041010e0ddc037800d1eae004a003c0070149035600380d481b3001c0a84017800e005a06bc0071485034e0038a1c81a3001c4ea40cf800e2b82066c0071c0503260038de0818f001c33240c5800e487a061c0071b29030600386f2815f001c34b40a1815e025c03f8087000e07dc050881924924ccc78b8b451bc2027a057c09700860034378863b0c6a16842ce80151006105424a40838c6a15ec04140a3961226ea04bc0af0086025c0438007002a00ac31d8de113aa072c34686830d161a3c00c832d18d617e428182b310ae299c05187bd10ba146c342918b0bbd02be02180190a06025c04386a9013d028610883350d7d025e4c28043005600642818019010e141c07189bc811b140c0204043808601d603f80408087034403a808d00861aec00683e50c2e0f6c1718a37000e0b8c04b8211102e1f4c34f81c30612196c54180ed01de13740bd808713aa111c4118445087e299c42b80af096a046c28a839b234a46a485790f5098e060482740979736025c8e3408d80ea252203fc503003101d6043807500e217fc0e58703060e010c03f82111032492405080c11cfa001c0768ccd05c602345cc40c1800e1b7c03881cb0e060c1c0bd8d9504f5028603a85ff00fe01c40e58703014203b46db8855061a21049ac851509321592050c0750bfe01fc1088819249201c402182e30ea22d2c046cb311de101c600381cb199a1c0c183863f00e2199404a89ad13d2260c105827680ff0b8c00c850319d101d602182e30bfe01d45cd82870d4a24bc86940758086017403a8507003101d62ff82e31352281414382111032205c8e885510f2a1a7c381804b136a00648618fd9061e44e430d84fa80bb001c666404385c62ce400686030086070c043800706121c0c73e82ad054228744a4404385c607f201dc17f0069006e31a81470035006603f801900ea00ec5ab805d001a010c0508c290dfe13b449c83450316023428a847d0d56194c61640a1803201fc0504075800e0174006807f1856006403a8377018200ec5ab818b0d56010c240848517fe30a437f825917520c3c37d8c2f02a22952060c07f185601fc00c805d001a010c03a83770a1230a449c83450ebe11ac24c8ad900fe062c02e800d0bea190461780431ff22ea46d28a5480ff02d400c405d803202d4043801900ba182c27483fb20f501760c58019008601fc0438f57016a017461640a18a1201d203fc019016a30aa032c3050c720934318807910f609d202ec345127211f428a91188077021c84c801980fe0284617818b018200ec0328043016e00ac0fb807f01420054028881723a2207c38f881924920a942ff869f20923a8c3e7805d2666064447183150692006202ec07f15b100ee03f8c2b00ca062c34f803b00a2207c38f88190fee17fc06180c500ba2bf2062c03b01420ab2061c06503161a7c01d80c10142014440c87f70fd217fc02186c1055900ee03f80a100ca0054028881b00860304185818b0d3e00ec6158c2f1752191c14880f2807701940c5869f00fe010c06080a100a2207c38f88190fee1e5492485ff26664cfc0fb80ed185630bc01d805d17fd028603f80a11856010c060806500a2206492480b7004e00ac0fb807f15b24ccc5d440c180fe2952050c07f0b16003c05081f7008617640ff8f52814301fc56c8fdf00c9) (ReplayFast.packedGroup 6 0x16430a899f118e02f41418a8a802b00144c28639000e01a401280150f2607dc3c280170bfe3cf440c92492666022c4d74017800e197400289850c7201a401280150f0a1e4c0fb90bf1032492499982a301e229da00ac069130a021c071807480173cd49998a26800f006c04380070016010c00a86bb13e2003a00ac005002e012c00a4017802e006e0038036802f002c003800500861b7435d8069018e1c141858095002200a43b08639012606e402e8ec1135a036c01d400b800e00dc002800b00361b7414882950d2a1adc0038023012a0c2c2ec80171c19008e00380688037001c00280870c6e1b7435d800f01a22612005c007003604a401180050c6e006c2c086b70dba02bc028881723a2001c00486bb010e017401686431556002c99b402d8b02480c65b84ab01ca03a401680e68017008c043853d000e00241dc801b1556102c0c8842900a2207c38f85ff001221f4547866f0a4a002a016cf2f001d008e04380050036001c00486bb001e185c0168aaa8037001404380150dba004401487610d6e001c35d801b0c2e033409e8069061617640dc84890415006e36e80090c72160435b80af00ba024c25584a10ec2160436e830b012a01f200ac005010e18e400386dd0012031463940118b0201ec05580bb048e0e22003c011000d004e92f894e800f021c00280070e06035400280070d522612003c015000e003426e809e800f1aec16d8005003640d40028635000e006c00a800d0c061aec16d8dfd0b3e1b0c40f87b90142000405180128043143c569401380be14f4271847d0a96156411683e31f2e3d340098ae5073a149c03340158d76181c0438021002a0b6c2ff84eb2319005600a808703b6001200ac005003618d40038e370c0e038494c80870106001431a80c90029008600285810c6a181c05e80e11c6e001c8ef8021124e2f8c5a6816a8043001431a802120aa17fc011803f09a2015c55f403f80ae2af2011cacb09a22b32010c0050c6a001c0fb8021171a42fc40c92490046134479a8b4680473cd45a24021800a18d40038b8d03ee411200ac6bb05b637f2003cfeb012d0016043803f000e0594030803f0c76001c1c38dd300da123c246802300920014530885510ae11c40594007807e0184036833f00da012401f80610c7600840038015012e0344184820501de20d44c18a72800f0124002806f1112001a037c04900c200fc31d86bb0022185403680051cae1a4434580d114c1001e35d8061000a01240088051144a00fc30a8819249218ec036891503ee0a8c076800714c101b60028049131614445444049807e001403080b701c613ca01fc005003200fc02480150006279a024c061005607dc00280110122014440c87f72492330c5838cbf26662c6c5e4823b0ca2302a01fc019000a141453d4005807e07343818005009200642ff8211102e474440f871f0a0e261c8248b550f9d0126030803f01c600144f28061000a18f401f80e30bfe084418380190e0639f44a2823b208500fe0308005002a0044020851100d900160308071007e01240068003002a17fc0378211103e1c7c04e828f000a3012037c0150bfe084440f871f180e22140028c3e809300fc0308003002a01bc23e8021002217fc0248211103e1c7c675866e80df0184038803f0006005400280730bfe084440b91d100de412475086850a1e32f201fc08100e2018401585ff0422205c8e8808914ba011c42a830d141a04d4927840b007e14543218aad1642215a044c0610bfe084440b91d10d3e0274751830d10aa00540088a5a810301c42ff8211102e474440f871f0d3e00345608ea3051e13fc527407180e2018405b863b0bfe084440c86bb0ce61c0c18481cb019239f452482ad173e042c32c407180c2006471b848d00e201ce28a82de80e301bc281868480db271c04e89c480c30184034c009094101860308069010e17fc18481cb00061c0c73e8009154d01a6030800900da000c0348d3280db0024555406980124172030c6bb001e01840048adc80c301a402888190f2a4924036806100e21aec034863f0dbe025418580d680e303b447682a280d300245998051102e474440f871f001217fc61d8c0310ca1f3c824828f186a11f428a82df001901860048bac80630c146458d7a8017002c243400980fe00c4004808700060102004c789246e002202ec48d023d0026004806118ad002602e805110321fa42ff80310c7e162c18580950bb207dc2c9836d00c600240298bbe80971b74025406180ba1b74025803080bb17fc02888190fd20ab496d836d02ba07dc3fb80310ada189440f871f0c7e0c4429f403d8612034a018c18905c6014440b91d110321fdc3f485ff054a00c42b6900320961a7c32390011b563a8c2c1819103c21c5427c80188063062417182d3006100e60688086806300e4825803111523b3c0c482e3007221840f688ad0b16252431b904b00a2205c8e8881f0e3e17fc8a689c90c86174c8ae8019028a4cdc8be81d70a46115c0308f408073162c0c482e31292081c02888190fd217fc35d858f221a15a430781ed0072000445685c724060ab455a8f6d149100e60c482e30b161aec2ff8207221a183c35b861700a220643f4858f0ade15a42c9891d103e1c7c152820f015200e4881877325da00f4321892d028a3c24883403d9292)) (q (ReplayFast.packedGroup 5 0x72c1a34005810e215c043800d000900260038003001607b400480870e0600e423e801d061a0c7c00788f50076061200ec0870e06072c18283468007007400c80030119007600c8025003e00042fb801d1b4a02140034025805e033c0328704803f006405b85050a060092002d309005611ac381830904ca299c0238a7302420014840400d815a4c22002d08511f2152c0018703008a034402181d51cca00b4002843f1ce100160018043210a23e40168007000a00c431d809b24ea007c26d8015004600d4006834280630f9430b803e805b000c38186a9007a06bc1f2803124ea00b2022c6dd04ba40e43de870d029618740034043840e013c31d809a801b46ac00691a2807f00c488f402d805a444a00ec5010a0a0072006c3c7001900ee300800c807306dc04c401b8056021c001801a802f17d40064007800e005a000c001014900de00084d88063000410e402f8002128a016c0010df900ae000884a804f00045d840258002327a011c00114f100860008c08803b000465a401b80022b8a00bc001188100560008a868027000452f400f80022ada005c001110d00260008a3a800f00044fa803300022aca002c0011566191c55b40018002001c00a8005010e1aa40204001810e001c0008015016e0014354802100a220649248015000e000405b802b03ee0014354829904c20c2c31c86dd0d76216406b4007802600540008005000e003c005801900121414601400b861602542ec800b105a082c0298e0c801f00540198000801718e42c490ff0496018c0534001802a001436e86bb0002003c09486370071000600a8005020617fc35d8017000e3cf440c9249000a016c0fb8adf00260b6c000800b143e084c5074017802e04a40028637002e005436e86bb0072003a00bc013000a001c02d8017002a18d40fb85ff169a231c4cf82830b7228fc5308b9f1425005e00380050c6a15ec0098015003a269400b83230b71005e00a80050c6a1aec003805b0af602f430a804f00a6021c00b84eb038a049c0b980dd158d005e00a80050c6a1aec003805b009e014c36e80d6802700540028013002e015404386350dba0c1406080270af6477c92f8e57006204fc00d807704aa094c5a68237121a23d40e4855b02d2363c43b401b804e00c4354857b0c6a477c1828387008a013424685bd00d611ec5c58154802f001c00a801700461aec307801b05e5008e0f582210446450200dc005049a18e400a81df255600bc0be4017802a0c1400288cb0046005a009c015060a001400980431196006c011c07921e1006e0098043002f07b40c34013802a0c1400380050d7618d42bd80270026) (q (ReplayFast.packedGroup 2 0x6c05b80d90512000438285d903ee4ccc4b28783006e4bcc0148011037226b409888bf05cd001e00180070026006c185863f016e02541448001010e00240fb827680133c642c8870f002d000e0018026800b143c01040038006004c00180870dbe034400286370046143c00a4005810e0c1400480050e06) (ReplayFast.packedGroup 1 0x642818041016a00ac00180330001000e03f8014800300ac02080050026001c31b80b10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34664 : (runProg 6 (evenMask 217) (s34664,get4 s34664 0) p34664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h64 h68 h76 h84 h90 h106 h107 h109 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z6923,(R u1 Z4 1)⟩,⟨Z897,(R Z5034 u109 109),Z897,Z897⟩,⟨(R Z1868 u68 68),(R Z5601 u32 32),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6280,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4236 u22 22),Z7168,(R (R Z268 u8 8) u22 22)⟩,⟨(R u71 Z1174 71),(R (R Z5270 u22 22) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2042 56),Z5693,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2953 121),(R Z6542 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4471,Z7499,Z493⟩,⟨(R u126 Z1530 126),(R Z5368 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5796 u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 Z3303 126),(R Z6727 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4927 u22 22) u106 106),(R Z7756 u28 28),(R u7 Z710 7)⟩,⟨Z1739,(R Z5469 u106 106),Z1739,Z1739⟩,⟨(R u121 Z2544 121),(R Z6018 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z6817 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3863,Z6977,(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z5204 u22 22) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R (R Z5620 u32 32) u107 107),Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),Z6350,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4306 u90 90),(R Z7249 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5294 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2086 57),(R (R Z5716 u106 106) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6602,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4530,(R Z7568 u28 28),(R u76 Z588 76)⟩,⟨Z1582,(R (R Z5388 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2415,(R Z5826 u109 109),Z2415,Z2415⟩,⟨Z3337,(R Z6749 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),Z4954,Z7801,(R u71 Z748 71)⟩,⟨Z1787,(R Z5505 u127 127),Z1787,Z1787⟩,⟨Z2605,Z6092,Z2605,Z2605⟩,⟨Z3611,(R Z6851 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3935 u106 106),Z7059,(R u1 Z40 1)⟩,⟨(R (R Z1047 u22 22) u23 23),(R Z5223 u22 22),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨Z1962,(R Z5648 u32 32),Z1962,Z1962⟩,⟨(R Z2821 u120 120),Z6398,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4371 u32 32),Z7295,(R u71 Z333 71)⟩,⟨Z1384,(R (R Z5319 u90 90) u109 109),Z1384,Z1384⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6648,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z631,(R Z4584 u106 106),Z7610,Z631⟩,⟨(R Z1653 u88 88),(R (R Z5414 u90 90) u127 127),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2459,(R Z5868 u127 127),Z2459,Z2459⟩,⟨Z3385,(R Z6773 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4983 u32 32) u109 109),Z7839,(R u76 Z795 76)⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨Z2643,Z6166,Z2643,Z2643⟩,⟨Z3666,(R Z6869 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,Z7112,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R (R Z5246 u22 22) u32 32) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5672 u107 107) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6440,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4436 u32 32) u107 107),Z7409,(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5348 u32 32) u90 90),Z1461,Z1461⟩,⟨(R Z2264 u12 12),(R Z5770 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3195 126),Z6704,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z679,Z4658,(R Z7733 u28 28),Z679⟩,⟨(R u65 Z1698 65),(R Z5444 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u110 110),(R Z5982 u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3445,(R Z6794 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z828 1),Z5006,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1838,(R Z5576 u127 127),Z1838,Z1838⟩,⟨Z2666,Z6222,Z2666,Z2666⟩,⟨Z3756,Z6888,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,Z6946,(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z5046 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R Z5606 u32 32),Z1879,Z1879⟩,⟨Z2700,Z6292,Z2700,Z2700⟩⟩,⟨⟨Z287,(R (R Z4252 u22 22) u127 127),Z7197,Z287⟩,⟨(R u57 Z1242 57),(R (R (R Z5276 u22 22) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5698,Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z6560 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4478 u107 107),(R Z7526 u28 28),Z519⟩,⟨(R u126 Z1542 126),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5803 u107 107),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3318,(R Z6733 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z4935 u22 22),(R Z7761 u28 28),(R u7 Z719 7)⟩,⟨Z1751,(R Z5474 u107 107),Z1751,Z1751⟩,⟨(R u121 Z2551 121),(R Z6026 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,(R Z6823 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z6997 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),(R (R Z5209 u22 22) u32 32),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1924,(R (R Z5625 u32 32) u109 109),Z1924,Z1924⟩,⟨Z2764,Z6368,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4322,Z7261,(R u71 Z320 71)⟩,⟨Z1358,(R Z5301 u22 22),Z1358,Z1358⟩,⟨(R u57 Z2099 57),(R Z5726 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3030 57),Z6620,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4551 u127 127),(R Z7589 u28 28),(R u76 Z595 76)⟩,⟨Z1591,(R (R Z5393 u90 90) u109 109),Z1591,Z1591⟩,⟨Z2423,(R (R Z5831 u109 109) u127 127),Z2423,Z2423⟩,⟨Z3352,(R (R Z6754 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨Z758,Z4960,Z7810,Z758⟩,⟨Z1791,(R (R Z5513 u32 32) u109 109),Z1791,Z1791⟩,⟨Z2611,Z6104,Z2611,Z2611⟩,⟨Z3633,(R Z6857 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4056 u22 22),Z7075,(R u1 Z44 1)⟩,⟨Z1054,(R Z5231 u22 22),Z1054,Z1054⟩,⟨(R Z1971 u110 110),(R Z5655 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2828 56),(R Z6412 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4399,Z7325,(R (R Z386 u68 68) u88 88)⟩,⟨Z1389,(R Z5328 u90 90),Z1389,Z1389⟩,⟨Z2212,(R (R Z5754 u106 106) u107 107),Z2212,Z2212⟩,⟨Z3104,Z6660,Z3104,Z3104⟩⟩,⟨⟨(R Z650 u109 109),(R Z4595 u107 107),Z7615,(R Z650 u109 109)⟩,⟨(R Z1657 u88 88),(R Z5423 u109 109),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2472,(R Z5958 u68 68),Z2472,Z2472⟩,⟨Z3412,(R Z6780 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z799,(R (R Z4990 u32 32) u127 127),Z7851,Z799⟩,⟨Z1826,(R Z5541 u127 127),Z1826,Z1826⟩,⟨Z2647,Z6180,Z2647,Z2647⟩,⟨Z3690,(R Z6874 u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4206 u22 22),(R Z7135 u28 28),(R u20 Z157 20)⟩,⟨Z1119,(R Z5251 u22 22),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R (R Z5679 u107 107) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6448,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4446 u32 32),Z7421,(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R (R Z5353 u90 90) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2285,(R (R Z5778 u106 106) u127 127),Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R Z6713 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z684,(R Z4671 u127 127),(R Z7741 u28 28),Z684⟩,⟨(R u65 Z1704 65),Z5450,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z5994 u68 68),Z2507,Z2507⟩,⟨Z3469,(R Z6801 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5012 u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R Z5587 u32 32),Z1846,Z1846⟩,⟨(R u56 Z2671 56),Z6232,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3776,Z6893,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,Z6964,(R u1 Z16 1)⟩,⟨(R u20 Z919 20),(R (R Z5194 u22 22) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1894,(R (R Z5610 u32 32) u106 106),Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u120 120),Z6316,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z291,(R Z4265 u90 90),Z7212,Z291⟩,⟨(R u121 Z1274 121),(R (R Z5280 u22 22) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R Z5707 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R Z6568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4492,Z7540,(R u76 Z573 76)⟩,⟨Z1569,(R (R Z5377 u90 90) u106 106),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5810 u107 107) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3322,(R Z6740 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R Z4940 u90 90),(R Z7768 u28 28),(R u7 Z725 7)⟩,⟨(R Z1760 u106 106),(R Z5482 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6044,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,(R (R Z6842 u28 28) u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7010,(R u65 Z32 65)⟩,⟨(R u20 Z980 20),(R (R Z5213 u22 22) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1931,(R (R Z5630 u32 32) u109 109),Z1931,Z1931⟩,⟨Z2770,Z6378,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z325 71),Z4346,Z7275,(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R (R Z5306 u22 22) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2149 46),Z5732,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3034 57),Z6632,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R Z4562 u106 106),(R Z7593 u28 28),Z599⟩,⟨(R Z1603 u127 127),(R Z5401 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5841,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3372,(R Z6759 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R Z4969 u106 106),Z7822,(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨Z1814,(R Z5519 u32 32),Z1814,Z1814⟩,⟨Z2620,Z6118,Z2620,Z2620⟩,⟨Z3644,(R Z6861 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4071 u32 32),Z7092,(R u65 Z68 65)⟩,⟨Z1062,(R (R (R Z5237 u22 22) u32 32) u106 106),Z1062,Z1062⟩,⟨Z1977,(R Z5662 u127 127),Z1977,Z1977⟩,⟨Z2839,Z6422,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z395 1),(R Z4422 u32 32),(R Z7357 u28 28),(R u1 Z395 1)⟩,⟨Z1393,(R (R Z5340 u32 32) u90 90),Z1393,Z1393⟩,⟨Z2245,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2245,Z2245⟩,⟨Z3117,Z6682,Z3117,Z3117⟩⟩,⟨⟨Z654,(R Z4614 u107 107),Z7623,Z654⟩,⟨(R u1 Z1666 1),(R Z5432 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z5966 u68 68),Z2488,Z2488⟩,⟨Z3422,(R Z6785 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z808,Z4995,Z808,Z808⟩,⟨Z1830,(R Z5554 u107 107),Z1830,Z1830⟩,⟨Z2656,(R Z6196 u28 28),Z2656,Z2656⟩,⟨Z3713,(R Z6879 u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4218 u22 22) u107 107),Z7149,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u88 88),(R (R Z5258 u22 22) u106 106),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2018 71),(R Z5683 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6468,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z4454 u32 32),(R Z7450 u28 28),Z459⟩,⟨Z1484,(R Z5357 u90 90),Z1484,Z1484⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5784 u106 106),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),(R Z6717 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,(R Z4691 u127 127),(R Z7746 u28 28),Z695⟩,⟨Z1720,(R Z5456 u109 109),Z1720,Z1720⟩,⟨(R u57 Z2518 57),(R Z6002 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3475,(R (R Z6808 u28 28) u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z854 65),(R Z5016 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1852,(R Z5592 u32 32),Z1852,Z1852⟩,⟨(R u20 Z2676 20),Z6248,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3786,Z6897,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z6969,(R u65 Z20 65)⟩,⟨Z958,(R (R (R Z5198 u22 22) u90 90) u106 106),Z958,Z958⟩,⟨Z1900,(R (R Z5615 u32 32) u106 106),Z1900,Z1900⟩,⟨Z2719,Z6332,Z2719,Z2719⟩⟩,⟨⟨Z295,(R (R Z4283 u90 90) u109 109),Z7220,Z295⟩,⟨(R u121 Z1280 121),(R (R Z5286 u22 22) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),(R Z5711 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6588,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4515 u106 106),Z7550,(R u76 Z579 76)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2404,(R Z5819 u109 109),Z2404,Z2404⟩,⟨Z3328,(R Z6744 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),(R Z4946 u90 90),Z7779,(R u71 Z740 71)⟩,⟨(R Z1764 u106 106),Z5495,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2596,Z6068,Z2596,Z2596⟩,⟨Z3596,(R (R Z6846 u28 28) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,Z7040,(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z5218 u22 22),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z1953,(R Z5634 u32 32),Z1953,Z1953⟩,⟨(R u126 Z2807 126),Z6386,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4354,Z7289,(R u71 Z329 71)⟩,⟨Z1375,(R (R Z5314 u32 32) u90 90),Z1375,Z1375⟩,⟨Z2191,Z5741,Z2191,Z2191⟩,⟨(R (R Z3069 u107 107) u127 127),Z6640,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z620,(R Z4570 u106 106),Z7605,Z620⟩,⟨Z1638,(R (R Z5407 u90 90) u127 127),Z1638,Z1638⟩,⟨(R (R Z2452 u107 107) u127 127),Z5855,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3378,(R Z6764 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z788,(R Z4979 u32 32),Z7828,Z788⟩,⟨Z1818,(R Z5524 u109 109),Z1818,Z1818⟩,⟨Z2634,Z6148,Z2634,Z2634⟩,⟨Z3656,(R Z6865 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,(R Z4082 u106 106),Z7102,Z88⟩,⟨Z1072,(R (R Z5241 u22 22) u32 32),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R Z5666 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,Z6430,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4430 u32 32) u106 106),Z7379,(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5344 u32 32) u90 90) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2253,(R (R Z5764 u106 106) u109 109),Z2253,Z2253⟩,⟨Z3121,Z6690,Z3121,Z3121⟩⟩,⟨⟨Z663,(R Z4643 u109 109),Z7629,Z663⟩,⟨(R u65 Z1689 65),(R Z5437 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z5974 u68 68),Z2498,Z2498⟩,⟨Z3428,(R Z6789 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z819 1),(R Z5001 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1834,(R Z5562 u109 109),Z1834,Z1834⟩,⟨Z2662,Z6208,Z2662,Z2662⟩,⟨Z3722,Z6884,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4226 u22 22),Z7155,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5266 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5688,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6488,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4466 u32 32) u127 127),(R Z7491 u28 28),(R Z464 u12 12)⟩,⟨Z1495,(R (R Z5362 u90 90) u127 127),Z1495,Z1495⟩,⟨Z2306,(R (R Z5791 u107 107) u109 109),Z2306,Z2306⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6723 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4718 u127 127),(R Z7750 u28 28),(R Z703 u110 110)⟩,⟨Z1729,(R (R Z5464 u106 106) u107 107),Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z6010 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z6813 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5021 u107 107) u109 109),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1861,(R (R Z5597 u32 32) u127 127),Z1861,Z1861⟩,⟨Z2680,Z6266,Z2680,Z2680⟩,⟨Z3805,Z6901,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z6934,(R u1 Z5 1)⟩,⟨Z909,(R (R Z5035 u109 109) u127 127),Z909,Z909⟩,⟨(R Z1869 u68 68),(R Z5602 u32 32),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u20 Z2686 20),Z6284,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4240 u22 22),Z7170,(R Z269 u8 8)⟩,⟨(R u71 Z1175 71),(R (R Z5271 u22 22) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2044 56),Z5694,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2954 121),(R Z6544 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4473 u106 106),(R Z7502 u28 28),(R Z514 u12 12)⟩,⟨(R u126 Z1535 126),(R Z5369 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5797 u107 107),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3306 126),(R Z6728 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4928 u22 22) u107 107),(R Z7757 u28 28),(R u7 Z713 7)⟩,⟨Z1741,(R Z5471 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2547 121),(R Z6020 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R (R Z6819 u28 28) u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R Z6993 u28 28),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z5206 u22 22) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1921 u109 109),(R (R Z5621 u32 32) u107 107),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6352,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4318 u32 32),(R Z7250 u28 28),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5296 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z5720 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6604,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4531,Z7571,(R u76 Z591 76)⟩,⟨Z1584,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1584,Z1584⟩,⟨Z2417,(R (R Z5827 u109 109) u127 127),Z2417,Z2417⟩,⟨Z3339,(R Z6750 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),(R Z4956 u106 106),Z7802,(R u71 Z749 71)⟩,⟨Z1788,(R Z5509 u32 32),Z1788,Z1788⟩,⟨Z2607,Z6098,Z2607,Z2607⟩,⟨Z3613,(R Z6852 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3939 u107 107),Z7061,(R u1 Z41 1)⟩,⟨(R Z1049 u23 23),(R Z5224 u22 22),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1963,(R (R Z5649 u32 32) u127 127),Z1963,Z1963⟩,⟨Z2825,Z6400,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4383 u106 106),Z7298,(R u71 Z362 71)⟩,⟨Z1385,(R Z5323 u90 90),Z1385,Z1385⟩,⟨Z2204,(R Z5749 u127 127),Z2204,Z2204⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6650,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z646,(R (R Z4586 u106 106) u127 127),Z7612,Z646⟩,⟨(R Z1654 u88 88),Z5419,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2461,(R Z5871 u127 127),Z2461,Z2461⟩,⟨Z3386,(R Z6774 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z796 76),(R Z4985 u32 32),Z7844,(R u76 Z796 76)⟩,⟨Z1823,(R Z5531 u127 127),Z1823,Z1823⟩,⟨Z2644,Z6168,Z2644,Z2644⟩,⟨Z3668,(R Z6870 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4119 u127 127),(R Z7129 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R Z5248 u22 22) u106 106),Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z5673 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6442,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4437 u32 32) u109 109),(R Z7413 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5350 u32 32) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2266 u12 12),(R Z5772 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3197 126),Z6708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z680,Z4666,(R Z7734 u28 28),Z680⟩,⟨(R u65 Z1700 65),(R Z5446 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u110 110),(R Z5984 u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3446,(R (R Z6796 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),Z5007,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1843,Z5577,Z1843,Z1843⟩,⟨(R u56 Z2667 56),Z6224,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3757,Z6889,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z6953,(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5052,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5607 u32 32) u127 127),Z1885,Z1885⟩,⟨Z2706,Z6296,Z2706,Z2706⟩⟩,⟨⟨Z288,(R Z4254 u90 90),Z7202,Z288⟩,⟨(R u57 Z1244 57),(R (R (R Z5277 u22 22) u107 107) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2061,(R Z5701 u127 127),Z2061,Z2061⟩,⟨(R u121 Z2958 121),(R Z6562 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4486,(R Z7527 u28 28),(R u76 Z522 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5805 u107 107),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3319,(R Z6734 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4936 u22 22) u127 127),(R Z7763 u28 28),(R u7 Z720 7)⟩,⟨Z1754,(R Z5477 u107 107),Z1754,Z1754⟩,⟨Z2560,(R Z6028 u68 68),Z2560,Z2560⟩,⟨Z3572,(R Z6824 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z6998 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z974 20),(R Z5210 u22 22),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1925,(R (R Z5626 u32 32) u109 109),Z1925,Z1925⟩,⟨Z2766,Z6370,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z321 71),Z4323,Z7267,(R u71 Z321 71)⟩,⟨Z1361,(R (R Z5302 u22 22) u127 127),Z1361,Z1361⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5727 u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u57 Z3031 57),Z6622,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4554 u106 106) u107 107),(R Z7590 u28 28),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1600,(R (R Z5395 u90 90) u109 109),Z1600,Z1600⟩,⟨Z2425,(R Z5833 u109 109),Z2425,Z2425⟩,⟨Z3353,(R Z6756 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),Z4962,Z7811,(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨Z1794,(R Z5514 u32 32),Z1794,Z1794⟩,⟨Z2612,Z6108,Z2612,Z2612⟩,⟨Z3635,(R Z6858 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4061,Z7082,(R u1 Z45 1)⟩,⟨Z1056,(R (R Z5234 u22 22) u127 127),Z1056,Z1056⟩,⟨(R Z1974 u110 110),Z5656,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2830 56),Z6416,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z387,Z4400,Z7337,Z387⟩,⟨Z1390,(R (R Z5330 u90 90) u106 106),Z1390,Z1390⟩,⟨Z2242,(R (R Z5755 u106 106) u107 107),Z2242,Z2242⟩,⟨Z3107,Z6664,Z3107,Z3107⟩⟩,⟨⟨(R Z651 u109 109),(R Z4598 u107 107),Z7616,(R Z651 u109 109)⟩,⟨(R Z1658 u88 88),Z5425,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2485,(R Z5960 u68 68),Z2485,Z2485⟩,⟨Z3413,(R Z6781 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z800,Z4991,Z800,Z800⟩,⟨Z1827,(R (R Z5543 u106 106) u109 109),Z1827,Z1827⟩,⟨Z2648,Z6182,Z2648,Z2648⟩,⟨Z3691,(R Z6875 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4213 u22 22) u106 106),Z7138,(R (R Z163 u8 8) u12 12)⟩,⟨Z1121,(R Z5252 u22 22),Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z5680 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z6456 u28 28),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨Z436,(R Z4447 u32 32),Z7428,Z436⟩,⟨Z1475,(R (R Z5354 u90 90) u107 107),Z1475,Z1475⟩,⟨(R u76 Z2286 76),(R Z5779 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3203 126),(R Z6714 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z686,Z4679,(R Z7743 u28 28),Z686⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z5996 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R Z6802 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5013 u106 106) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R (R Z5588 u32 32) u106 106),Z1847,Z1847⟩,⟨(R u56 Z2672 56),Z6236,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3778,Z6894,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,Z6965,(R u1 Z17 1)⟩,⟨(R u20 Z926 20),(R (R (R Z5195 u22 22) u32 32) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1895,(R (R Z5611 u32 32) u106 106),Z1895,Z1895⟩,⟨(R Z2716 u84 84),Z6320,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z292,(R Z4266 u90 90),Z7213,Z292⟩,⟨(R u121 Z1276 121),(R (R Z5283 u22 22) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R (R Z5708 u106 106) u107 107),Z2074,Z2074⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4494,Z7544,(R u76 Z575 76)⟩,⟨Z1572,(R (R Z5378 u90 90) u106 106),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5812 u107 107),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3324,(R Z6741 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z733 71),(R Z4941 u90 90),Z7769,(R u71 Z733 71)⟩,⟨Z1761,(R Z5484 u109 109),Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),Z6050,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3589,(R (R Z6843 u28 28) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z7014,(R u65 Z33 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5214 u22 22) u109 109),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z1937,(R (R (R Z5631 u32 32) u109 109) u127 127),Z1937,Z1937⟩,⟨Z2771,Z6380,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z326 71),Z4347,Z7277,(R u71 Z326 71)⟩,⟨Z1369,(R Z5308 u22 22),Z1369,Z1369⟩,⟨Z2151,Z5734,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R Z4563 u106 106),(R Z7594 u28 28),Z609⟩,⟨(R Z1604 u127 127),(R (R Z5402 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5842 u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3373,(R Z6760 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R Z4971 u109 109),Z7823,(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R Z1815 u107 107),(R (R Z5520 u32 32) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2623,Z6120,Z2623,Z2623⟩,⟨Z3645,(R Z6862 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R Z7097 u28 28),(R u65 Z69 65)⟩,⟨Z1064,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1064,Z1064⟩,⟨(R u7 Z1981 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6424,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z396 1),(R Z4426 u32 32),(R Z7359 u28 28),(R u1 Z396 1)⟩,⟨(R u76 Z1426 76),(R (R Z5341 u32 32) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2247,(R (R Z5761 u106 106) u109 109),Z2247,Z2247⟩,⟨Z3118,Z6684,Z3118,Z3118⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4618 u107 107) u127 127),Z7625,(R u46 Z656 46)⟩,⟨(R u1 Z1672 1),(R (R Z5433 u32 32) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z5968 u68 68),Z2489,Z2489⟩,⟨Z3424,(R Z6786 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z811,Z4996,Z811,Z811⟩,⟨Z1831,(R Z5555 u107 107),Z1831,Z1831⟩,⟨Z2658,Z6200,Z2658,Z2658⟩,⟨Z3716,(R Z6880 u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4221 u22 22) u109 109),Z7152,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u88 88),(R Z5261 u22 22),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2019 71),(R Z5685 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6472,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,(R Z4455 u32 32),Z7464,Z460⟩,⟨Z1485,(R Z5358 u90 90),Z1485,Z1485⟩,⟨(R u46 Z2297 46),(R (R Z5785 u106 106) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6718 u68 68),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4696,(R Z7747 u28 28),(R Z700 u110 110)⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R u57 Z2522 57),(R Z6004 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3500,(R Z6810 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R Z5017 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,(R Z5593 u32 32),Z1855,Z1855⟩,⟨(R u56 Z2677 56),(R Z6256 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3787,Z6898,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z6974,(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5200 u22 22) u90 90) u109 109),Z961,Z961⟩,⟨Z1903,(R (R (R Z5616 u32 32) u106 106) u127 127),Z1903,Z1903⟩,⟨Z2732,Z6340,Z2732,Z2732⟩⟩,⟨⟨Z296,(R Z4286 u90 90),Z7222,Z296⟩,⟨(R Z1282 u90 90),(R (R Z5288 u22 22) u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2080 u120 120),(R Z5712 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4516 u106 106),Z7557,(R u76 Z582 76)⟩,⟨(R Z1579 u23 23),(R (R Z5383 u90 90) u107 107),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2407,(R Z5821 u109 109),Z2407,Z2407⟩,⟨Z3331,(R Z6745 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),(R Z4948 u90 90),Z7791,(R u71 Z742 71)⟩,⟨Z1765,(R Z5498 u127 127),Z1765,Z1765⟩,⟨Z2598,Z6072,Z2598,Z2598⟩,⟨Z3606,(R (R Z6847 u28 28) u68 68),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3919,Z7046,(R u1 Z37 1)⟩,⟨Z1023,(R Z5220 u22 22),Z1023,Z1023⟩,⟨Z1954,(R Z5639 u32 32),Z1954,Z1954⟩,⟨(R u126 Z2815 126),Z6390,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4355,Z7290,(R u71 Z330 71)⟩,⟨Z1376,(R Z5315 u90 90),Z1376,Z1376⟩,⟨Z2194,(R Z5742 u127 127),Z2194,Z2194⟩,⟨Z3071,Z6642,Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4571 u106 106),Z7607,Z621⟩,⟨Z1639,(R Z5408 u90 90),Z1639,Z1639⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5856 u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3380,(R (R Z6769 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z790 76),(R Z4980 u32 32),Z7829,(R u76 Z790 76)⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨Z2635,Z6158,Z2635,Z2635⟩,⟨Z3661,(R Z6866 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u107 107),Z7103,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R (R Z5242 u22 22) u32 32),Z1073,Z1073⟩,⟨(R u7 Z1990 7),(R Z5668 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6432,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4431 u32 32) u106 106),Z7394,(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5345 u32 32) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2254,(R (R Z5766 u106 106) u109 109),Z2254,Z2254⟩,⟨Z3123,Z6694,Z3123,Z3123⟩⟩,⟨⟨(R u46 Z665 46),Z4650,Z7630,(R u46 Z665 46)⟩,⟨(R u65 Z1692 65),(R Z5439 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2499,(R Z5976 u68 68),Z2499,Z2499⟩,⟨Z3430,(R Z6790 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z821 1),(R Z5002 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1835,(R Z5564 u109 109),Z1835,Z1835⟩,⟨Z2663,Z6212,Z2663,Z2663⟩,⟨Z3729,Z6885,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4228 u22 22),Z7156,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5267 u22 22) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z5689,Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6492,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4467 u32 32) u127 127),Z7494,(R u76 Z467 76)⟩,⟨Z1496,(R (R Z5363 u90 90) u106 106),Z1496,Z1496⟩,⟨Z2308,(R (R Z5792 u107 107) u109 109),Z2308,Z2308⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6724 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4730 u127 127),(R Z7751 u28 28),(R Z704 u110 110)⟩,⟨Z1734,(R (R Z5465 u106 106) u109 109),Z1734,Z1734⟩,⟨(R u121 Z2538 121),(R Z6012 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z6814 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u20 Z868 20),(R Z5029 u109 109),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1865,(R (R Z5598 u32 32) u106 106),Z1865,Z1865⟩,⟨(R u20 Z2681 20),Z6268,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3806,Z6904,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z6937,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5043,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u68 68),(R Z5603 u32 32),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2694,Z6286,Z2694,Z2694⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4246 u22 22),Z7173,(R (R Z270 u8 8) u22 22)⟩,⟨Z1235,(R (R Z5273 u22 22) u106 106),Z1235,Z1235⟩,⟨(R u56 Z2047 56),Z5696,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4474 u106 106),(R Z7524 u28 28),(R Z515 u12 12)⟩,⟨(R u126 Z1536 126),(R Z5371 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5800 u107 107),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6729 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4929 u22 22) u109 109),(R Z7759 u28 28),(R u7 Z714 7)⟩,⟨Z1744,(R (R Z5472 u106 106) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R Z6022 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z6821 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R Z6994 u28 28),(R u65 Z26 65)⟩,⟨Z969,(R (R (R Z5207 u22 22) u90 90) u127 127),Z969,Z969⟩,⟨(R Z1922 u109 109),(R (R Z5623 u32 32) u107 107),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6356,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4319 u32 32),(R Z7254 u28 28),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5297 u22 22) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R (R Z5724 u107 107) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z6610,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4539,Z7577,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1585,(R (R Z5390 u90 90) u109 109),Z1585,Z1585⟩,⟨Z2418,(R Z5828 u109 109),Z2418,Z2418⟩,⟨Z3341,(R Z6751 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R Z4957 u107 107),Z7806,(R u71 Z751 71)⟩,⟨Z1789,(R (R Z5511 u32 32) u106 106),Z1789,Z1789⟩,⟨Z2608,Z6100,Z2608,Z2608⟩,⟨Z3620,(R Z6853 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,Z7070,(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5225 u22 22) u106 106),Z1051,Z1051⟩,⟨Z1966,(R (R Z5652 u32 32) u127 127),Z1966,Z1966⟩,⟨(R u56 Z2826 56),Z6404,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4391 u109 109),Z7313,(R u71 Z364 71)⟩,⟨Z1386,(R (R Z5326 u90 90) u127 127),Z1386,Z1386⟩,⟨Z2207,(R Z5752 u127 127),Z2207,Z2207⟩,⟨Z3102,Z6652,Z3102,Z3102⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4590 u107 107) u109 109),Z7613,(R Z647 u109 109)⟩,⟨Z1655,(R Z5421 u106 106),Z1655,Z1655⟩,⟨Z2463,(R Z5954 u68 68),Z2463,Z2463⟩,⟨Z3388,(R Z6775 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z797 76),(R Z4986 u32 32),Z7845,(R u76 Z797 76)⟩,⟨Z1824,(R Z5532 u106 106),Z1824,Z1824⟩,⟨Z2645,Z6172,Z2645,Z2645⟩,⟨Z3670,(R Z6871 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4194 u22 22),(R Z7130 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5249 u22 22) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z5676 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2877 u127 127),Z6444,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4439 u32 32) u109 109),Z7415,(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5351 u32 32) u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),(R (R Z5773 u106 106) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3199 126),Z6710,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z681,Z4668,(R Z7737 u28 28),Z681⟩,⟨(R u65 Z1701 65),Z5448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u110 110),(R (R Z5990 u28 28) u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3447,(R Z6799 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),Z5008,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1844,Z5582,Z1844,Z1844⟩,⟨Z2668,Z6226,Z2668,Z2668⟩,⟨Z3763,(R Z6891 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z6961 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5053 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,(R (R (R Z5608 u32 32) u106 106) u107 107),Z1888,Z1888⟩,⟨(R Z2713 u120 120),Z6300,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z289,(R (R Z4262 u32 32) u90 90),(R Z7205 u28 28),Z289⟩,⟨(R u57 Z1245 57),(R (R Z5278 u22 22) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R u121 Z2959 121),(R Z6564 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4490,(R Z7529 u28 28),(R u76 Z525 76)⟩,⟨Z1553,(R (R Z5375 u90 90) u106 106),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5806 u107 107) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3320,(R Z6735 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u90 90),(R Z7764 u28 28),(R u7 Z722 7)⟩,⟨Z1757,(R (R Z5480 u107 107) u127 127),Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),Z6030,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3574,(R (R Z6840 u28 28) u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R Z6999 u28 28),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z5211 u22 22),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u46 Z1926 46),(R (R Z5627 u32 32) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2767,Z6374,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z322 71),(R Z4334 u107 107),Z7269,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R Z5303 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2141 46),(R Z5730 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3032 57),Z6624,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4558 u106 106) u109 109),(R Z7591 u28 28),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1601 u127 127),(R (R (R Z5396 u90 90) u109 109) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2426,(R (R Z5834 u109 109) u127 127),Z2426,Z2426⟩,⟨Z3355,(R Z6757 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4967,Z7812,(R (R Z780 u8 8) u12 12)⟩,⟨Z1797,(R Z5515 u32 32),Z1797,Z1797⟩,⟨Z2613,Z6112,Z2613,Z2613⟩,⟨Z3641,(R Z6859 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,Z7088,(R u65 Z66 65)⟩,⟨Z1058,(R (R Z5235 u22 22) u32 32),Z1058,Z1058⟩,⟨(R Z1975 u110 110),Z5659,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u56 Z2833 56),Z6418,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4406,(R Z7354 u28 28),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5331 u90 90) u107 107),Z1391,Z1391⟩,⟨Z2243,(R (R Z5757 u106 106) u107 107),Z2243,Z2243⟩,⟨Z3114,Z6672,Z3114,Z3114⟩⟩,⟨⟨Z652,(R Z4602 u107 107),Z7617,Z652⟩,⟨Z1659,Z5427,Z1659,Z1659⟩,⟨Z2486,(R Z5962 u68 68),Z2486,Z2486⟩,⟨Z3415,(R (R Z6783 u28 28) u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z803 76),(R Z4992 u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1828,(R Z5547 u106 106),Z1828,Z1828⟩,⟨Z2649,Z6184,Z2649,Z2649⟩,⟨Z3696,(R Z6876 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4215 u22 22) u106 106),Z7145,Z194⟩,⟨(R Z1123 u88 88),(R Z5256 u22 22),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2013 71),(R Z5681 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6460,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨Z440,(R Z4450 u32 32),(R Z7445 u28 28),Z440⟩,⟨Z1476,(R (R Z5355 u90 90) u109 109),Z1476,Z1476⟩,⟨(R u76 Z2287 76),(R Z5781 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3204 126),(R Z6715 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z689,Z4686,(R Z7744 u28 28),Z689⟩,⟨Z1712,(R Z5453 u127 127),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z5998 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,(R Z6804 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z5014 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R (R Z5589 u32 32) u107 107),Z1849,Z1849⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6240,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3780,Z6895,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z6967,(R u1 Z18 1)⟩,⟨(R Z943 u23 23),(R (R Z5196 u22 22) u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1897,(R (R Z5612 u32 32) u106 106),Z1897,Z1897⟩,⟨(R (R Z2717 u84 84) u120 120),Z6324,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z293,(R (R Z4275 u90 90) u106 106),(R Z7217 u28 28),Z293⟩,⟨(R u121 Z1277 121),(R (R (R Z5284 u22 22) u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),(R (R Z5709 u106 106) u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2963 121),Z6580,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4506,Z7547,(R u76 Z576 76)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5380 u90 90) u106 106),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2401,(R (R Z5816 u107 107) u127 127),Z2401,Z2401⟩,⟨Z3325,(R Z6742 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4942 u90 90) u106 106),Z7772,(R u71 Z736 71)⟩,⟨(R Z1762 u106 106),(R (R Z5487 u109 109) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2589,Z6052,Z2589,Z2589⟩,⟨Z3591,(R (R Z6844 u28 28) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7033,(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z5215 u22 22),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u46 Z1942 46),(R Z5632 u32 32),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z2803 126),Z6382,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4348,Z7285,(R u71 Z327 71)⟩,⟨Z1372,(R (R Z5309 u22 22) u127 127),Z1372,Z1372⟩,⟨(R u46 Z2154 46),Z5736,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3048 121),Z6636,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R Z4566 u106 106),(R Z7595 u28 28),Z615⟩,⟨(R Z1605 u127 127),(R Z5404 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5848,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3375,(R Z6761 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z785 76),Z4973,Z7825,(R u76 Z785 76)⟩,⟨(R Z1816 u107 107),Z5521,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2625,Z6124,Z2625,Z2625⟩,⟨Z3647,(R Z6863 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,Z7099,(R u65 Z70 65)⟩,⟨Z1067,(R (R (R Z5239 u22 22) u32 32) u109 109),Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R (R Z5664 u106 106) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u23 23),Z6426,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4427 u32 32),(R Z7360 u28 28),(R u1 Z398 1)⟩,⟨Z1427,(R (R (R Z5342 u32 32) u90 90) u106 106),Z1427,Z1427⟩,⟨Z2248,(R (R Z5762 u106 106) u109 109),Z2248,Z2248⟩,⟨Z3119,Z6686,Z3119,Z3119⟩⟩,⟨⟨Z657,(R (R Z4619 u107 107) u127 127),Z7627,Z657⟩,⟨(R u1 Z1674 1),(R (R Z5434 u32 32) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2490,(R Z5970 u68 68),Z2490,Z2490⟩,⟨Z3425,(R Z6787 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),Z4997,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z5559 u109 109),Z1832,Z1832⟩,⟨Z2660,Z6204,Z2660,Z2660⟩,⟨Z3718,(R Z6881 u68 68),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4223 u22 22) u109 109),Z7153,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5262 u22 22),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R Z5686 u109 109) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6476,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4462 u32 32),Z7466,(R Z461 u12 12)⟩,⟨Z1487,(R Z5359 u90 90),Z1487,Z1487⟩,⟨(R u46 Z2299 46),(R (R Z5788 u106 106) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3231,(R Z6719 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R Z701 u110 110),Z4704,(R Z7748 u28 28),(R Z701 u110 110)⟩,⟨Z1724,Z5460,Z1724,Z1724⟩,⟨(R u57 Z2524 57),(R Z6006 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3503,(R Z6811 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z859,(R Z5019 u106 106),Z859,Z859⟩,⟨Z1856,(R Z5594 u32 32),Z1856,Z1856⟩,⟨(R u56 Z2678 56),Z6260,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3789,Z6899,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z6975,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5201 u22 22) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1909,(R (R Z5618 u32 32) u107 107),Z1909,Z1909⟩,⟨Z2735,Z6342,Z2735,Z2735⟩⟩,⟨⟨Z298,(R Z4298 u90 90),Z7223,Z298⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5290 u22 22) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R Z5713 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z584 76),(R Z4518 u107 107),Z7561,(R u76 Z584 76)⟩,⟨Z1580,(R (R Z5385 u90 90) u107 107),Z1580,Z1580⟩,⟨Z2408,(R (R Z5822 u109 109) u127 127),Z2408,Z2408⟩,⟨Z3333,(R Z6746 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4951 u90 90) u127 127),Z7798,(R u71 Z745 71)⟩,⟨Z1770,(R Z5502 u127 127),Z1770,Z1770⟩,⟨Z2599,Z6076,Z2599,Z2599⟩,⟨Z3609,(R Z6848 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3923 u32 32),Z7055,(R u1 Z38 1)⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R Z5221 u22 22) u127 127),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z1957,(R Z5641 u32 32),Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6392,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4356,Z7292,(R u71 Z331 71)⟩,⟨Z1378,(R (R Z5317 u90 90) u106 106),Z1378,Z1378⟩,⟨Z2196,Z5743,Z2196,Z2196⟩,⟨(R (R Z3092 u58 58) u64 64),Z6644,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4575 u106 106),Z7608,Z625⟩,⟨Z1644,(R (R Z5411 u90 90) u127 127),Z1644,Z1644⟩,⟨Z2454,(R Z5859 u127 127),Z2454,Z2454⟩,⟨Z3382,(R Z6771 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4981 u32 32) u106 106),Z7830,(R u76 Z791 76)⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨Z2638,Z6162,Z2638,Z2638⟩,⟨Z3663,(R Z6867 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,Z7104,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R (R Z5243 u22 22) u32 32),Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R Z5670 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6434,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4434 u32 32) u107 107),Z7398,(R u65 Z421 65)⟩,⟨Z1447,(R (R Z5346 u32 32) u90 90),Z1447,Z1447⟩,⟨Z2256,(R (R (R Z5767 u106 106) u109 109) u127 127),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6700,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u46 Z667 46),Z4651,(R Z7650 u28 28),(R u46 Z667 46)⟩,⟨(R u65 Z1694 65),(R (R Z5442 u32 32) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,(R Z5978 u68 68),Z2500,Z2500⟩,⟨Z3441,(R Z6791 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R Z5004 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R (R Z5565 u109 109) u127 127),Z1836,Z1836⟩,⟨Z2664,Z6216,Z2664,Z2664⟩,⟨Z3735,Z6886,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4229 u22 22),Z7163,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R u121 Z2950 121),(R Z6536 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4469,Z7496,(R u76 Z477 76)⟩,⟨Z1497,(R (R Z5365 u90 90) u109 109),Z1497,Z1497⟩,⟨Z2310,(R (R Z5794 u107 107) u109 109),Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6725 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R Z4732 u127 127),(R Z7752 u28 28),Z705⟩,⟨Z1735,(R Z5466 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6014 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z6815 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z873,(R Z5030 u109 109),Z873,Z873⟩,⟨(R Z1866 u68 68),(R (R Z5599 u32 32) u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2683 56),Z6272,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3818,Z6919,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,Z6938,(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5045,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z5604 u32 32),Z1871,Z1871⟩,⟨Z2695,Z6288,Z2695,Z2695⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z4248 u22 22),Z7189,(R (R Z271 u8 8) u22 22)⟩,⟨(R u57 Z1239 57),(R (R Z5275 u22 22) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u8 8),(R Z5697 u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2956 121),(R Z6552 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4475 u106 106),(R Z7525 u28 28),(R Z518 u12 12)⟩,⟨(R u126 Z1541 126),(R (R Z5372 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5802 u107 107),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3317,(R Z6731 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z4933 u22 22),(R Z7760 u28 28),(R u7 Z716 7)⟩,⟨Z1750,(R (R Z5473 u107 107) u109 109),Z1750,Z1750⟩,⟨(R u121 Z2550 121),(R Z6024 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,(R Z6822 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z6996 u28 28),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5208 u22 22),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z1923 u109 109),(R (R (R Z5624 u32 32) u107 107) u127 127),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2761,(R Z6364 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),Z4321,(R Z7255 u28 28),(R u71 Z319 71)⟩,⟨Z1355,(R Z5299 u22 22),Z1355,Z1355⟩,⟨(R u57 Z2097 57),(R Z5725 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),Z6616,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4550 u127 127),(R Z7588 u28 28),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1590,(R (R Z5391 u90 90) u109 109),Z1590,Z1590⟩,⟨Z2420,(R Z5830 u109 109),Z2420,Z2420⟩,⟨Z3351,(R Z6752 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z754,(R Z4958 u109 109),Z7808,Z754⟩,⟨Z1790,(R (R Z5512 u32 32) u107 107),Z1790,Z1790⟩,⟨Z2610,Z6102,Z2610,Z2610⟩,⟨Z3632,(R Z6856 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,Z7073,(R u1 Z43 1)⟩,⟨Z1053,(R (R Z5227 u22 22) u109 109),Z1053,Z1053⟩,⟨Z1969,(R Z5653 u106 106),Z1969,Z1969⟩,⟨(R u56 Z2827 56),(R Z6410 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4394,(R Z7322 u28 28),(R u71 Z369 71)⟩,⟨Z1388,(R (R Z5327 u32 32) u90 90),Z1388,Z1388⟩,⟨Z2210,(R (R (R Z5753 u106 106) u107 107) u109 109),Z2210,Z2210⟩,⟨Z3103,Z6656,Z3103,Z3103⟩⟩,⟨⟨(R Z649 u109 109),(R Z4594 u107 107),Z7614,(R Z649 u109 109)⟩,⟨(R Z1656 u88 88),(R Z5422 u107 107),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u46 Z2469 46),(R Z5956 u68 68),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3390,(R Z6779 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z798,(R Z4987 u32 32),Z7849,Z798⟩,⟨Z1825,(R Z5534 u109 109),Z1825,Z1825⟩,⟨Z2646,Z6176,Z2646,Z2646⟩,⟨Z3689,(R Z6872 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4203 u22 22) u32 32),(R Z7132 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R (R Z5250 u22 22) u109 109),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5678 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2884 56),Z6446,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4442 u32 32),Z7416,(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5352 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),(R Z5777 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3200 126),Z6712,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z683,(R Z4670 u127 127),(R Z7739 u28 28),Z683⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u110 110),(R (R Z5992 u28 28) u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3449,(R Z6800 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z845 65),(R Z5011 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5583 u127 127),Z1845,Z1845⟩,⟨(R u20 Z2670 20),Z6228,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3775,Z6892,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z6963,(R u1 Z15 1)⟩,⟨Z917,(R (R Z5193 u22 22) u90 90),Z917,Z917⟩,⟨Z1893,(R (R (R Z5609 u32 32) u106 106) u109 109),Z1893,Z1893⟩,⟨(R (R Z2714 u84 84) u120 120),Z6304,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4263 u32 32) u90 90),Z7210,Z290⟩,⟨(R u57 Z1248 57),(R (R Z5279 u22 22) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5704 u127 127),Z2069,Z2069⟩,⟨(R u121 Z2960 121),(R Z6566 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4491,Z7539,(R Z545 u107 107)⟩,⟨Z1566,(R (R Z5376 u90 90) u106 106),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5807 u107 107),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3321,(R (R Z6738 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4939 u32 32) u90 90),(R Z7767 u28 28),(R u7 Z723 7)⟩,⟨(R Z1759 u106 106),(R Z5481 u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6032,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3575,(R (R Z6841 u28 28) u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7009,(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5212 u22 22) u106 106),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z1928,(R (R Z5628 u32 32) u109 109),Z1928,Z1928⟩,⟨Z2769,Z6376,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z324 71),Z4342,Z7270,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R Z5305 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2147 46),(R (R Z5731 u109 109) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3033 57),Z6626,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4560 u106 106) u109 109),(R Z7592 u28 28),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1602 u127 127),(R Z5399 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2427,(R (R Z5837 u109 109) u127 127),Z2427,Z2427⟩,⟨Z3359,(R Z6758 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),Z4968,Z7813,(R (R Z782 u8 8) u32 32)⟩,⟨(R Z1813 u107 107),(R Z5517 u32 32),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2619,Z6116,Z2619,Z2619⟩,⟨Z3642,(R Z6860 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4069 u32 32),Z7090,(R u65 Z67 65)⟩,⟨Z1060,(R (R Z5236 u22 22) u32 32),Z1060,Z1060⟩,⟨(R Z1976 u110 110),Z5661,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2836,Z6420,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),Z4408,(R Z7355 u28 28),(R u1 Z392 1)⟩,⟨Z1392,(R Z5336 u90 90),Z1392,Z1392⟩,⟨Z2244,(R (R Z5759 u106 106) u107 107),Z2244,Z2244⟩,⟨Z3115,Z6680,Z3115,Z3115⟩⟩,⟨⟨Z653,(R Z4603 u107 107),Z7622,Z653⟩,⟨(R u1 Z1663 1),(R Z5431 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z5964 u68 68),Z2487,Z2487⟩,⟨Z3420,(R Z6784 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z804,(R Z4994 u109 109),Z804,Z804⟩,⟨Z1829,(R (R Z5551 u107 107) u109 109),Z1829,Z1829⟩,⟨Z2651,Z6188,Z2651,Z2651⟩,⟨Z3708,(R Z6878 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4216 u22 22) u106 106),Z7147,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u88 88),(R (R Z5257 u22 22) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2016 71),(R Z5682 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6464,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z450,(R Z4452 u32 32),(R Z7446 u28 28),Z450⟩,⟨Z1481,(R Z5356 u90 90),Z1481,Z1481⟩,⟨(R u76 Z2288 76),(R (R Z5782 u106 106) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3206 126),(R Z6716 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z692,Z4688,(R Z7745 u28 28),Z692⟩,⟨Z1714,(R Z5454 u106 106),Z1714,Z1714⟩,⟨(R u57 Z2516 57),(R Z6000 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3472,(R Z6806 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),(R Z5015 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1850,(R (R Z5590 u32 32) u109 109),Z1850,Z1850⟩,⟨(R u20 Z2675 20),Z6244,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3784,Z6896,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z6968,(R u65 Z19 65)⟩,⟨Z956,(R (R Z5197 u22 22) u90 90),Z956,Z956⟩,⟨Z1898,(R (R Z5613 u32 32) u106 106),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u120 120),Z6328,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z294,(R (R Z4278 u90 90) u107 107),Z7219,Z294⟩,⟨(R u121 Z1279 121),(R (R Z5285 u22 22) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z5710 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2964 121),Z6584,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4514 u106 106),Z7548,(R u76 Z578 76)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2402,(R Z5817 u109 109),Z2402,Z2402⟩,⟨Z3326,(R Z6743 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4944 u90 90) u109 109),Z7778,(R u71 Z739 71)⟩,⟨(R Z1763 u106 106),Z5490,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2590,Z6056,Z2590,Z2590⟩,⟨Z3593,(R (R Z6845 u28 28) u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,(R Z3911 u90 90),Z7037,Z35⟩,⟨(R u20 Z986 20),(R Z5216 u22 22),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1951,(R Z5633 u32 32),Z1951,Z1951⟩,⟨(R u126 Z2806 126),Z6384,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4353,Z7288,(R u71 Z328 71)⟩,⟨Z1373,(R (R Z5312 u22 22) u127 127),Z1373,Z1373⟩,⟨(R Z2160 u58 58),(R Z5737 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3059 121),Z6638,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,(R Z4567 u106 106),(R Z7596 u28 28),Z618⟩,⟨Z1633,(R Z5406 u90 90),Z1633,Z1633⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5852 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3376,(R Z6762 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z787,Z4975,Z7827,Z787⟩,⟨(R Z1817 u107 107),(R Z5522 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2632,Z6142,Z2632,Z2632⟩,⟨Z3651,(R Z6864 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,Z7100,(R u65 Z71 65)⟩,⟨Z1070,(R (R Z5240 u22 22) u32 32),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z5665 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,Z6428,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4429 u32 32) u106 106),Z7370,(R u1 Z401 1)⟩,⟨(R u76 Z1430 76),(R (R (R Z5343 u32 32) u90 90) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2250,(R (R Z5763 u106 106) u109 109),Z2250,Z2250⟩,⟨Z3120,Z6688,Z3120,Z3120⟩⟩,⟨⟨(R u46 Z659 46),(R Z4631 u109 109),Z7628,(R u46 Z659 46)⟩,⟨(R u1 Z1675 1),(R (R Z5435 u32 32) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2497,(R Z5972 u68 68),Z2497,Z2497⟩,⟨Z3427,(R Z6788 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),Z4998,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5560 u109 109),Z1833,Z1833⟩,⟨Z2661,Z6206,Z2661,Z2661⟩,⟨Z3719,(R Z6883 u68 68),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4224 u22 22) u109 109),Z7154,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u88 88),(R Z5264 u22 22),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2022 71),Z5687,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6484,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4464 u32 32),Z7470,(R Z462 u12 12)⟩,⟨Z1490,(R Z5361 u90 90),Z1490,Z1490⟩,⟨(R u46 Z2304 46),(R (R Z5790 u107 107) u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6721 u28 28) u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),Z4716,(R Z7749 u28 28),(R Z702 u110 110)⟩,⟨Z1726,(R Z5463 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2525 57),(R Z6008 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3505,(R Z6812 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z864,(R (R Z5020 u106 106) u127 127),Z864,Z864⟩,⟨Z1858,(R Z5596 u32 32),Z1858,Z1858⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6264,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3803,Z6900,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z6976,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5203 u22 22) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u109 109),(R (R Z5619 u32 32) u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6348,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4300 u90 90),Z7224,(R u7 Z308 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5291 u22 22) u109 109) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),(R Z5715 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3019 57),Z6600,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4524 u109 109),Z7566,(R u76 Z585 76)⟩,⟨Z1581,(R (R Z5386 u90 90) u107 107),Z1581,Z1581⟩,⟨Z2413,(R Z5824 u109 109),Z2413,Z2413⟩,⟨Z3335,(R Z6748 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),(R Z4953 u32 32),Z7799,(R u71 Z746 71)⟩,⟨Z1773,Z5504,Z1773,Z1773⟩,⟨Z2602,Z6080,Z2602,Z2602⟩,⟨Z3610,(R Z6849 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3931,Z7056,(R u1 Z39 1)⟩,⟨(R (R Z1046 u22 22) u23 23),(R (R Z5222 u22 22) u32 32),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z1960,(R Z5643 u32 32),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z6394,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,Z7294,(R u71 Z332 71)⟩,⟨Z1379,(R (R Z5318 u90 90) u107 107),Z1379,Z1379⟩,⟨Z2197,(R Z5746 u127 127),Z2197,Z2197⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6646,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z628,(R Z4583 u106 106),Z7609,Z628⟩,⟨Z1651,(R Z5413 u90 90),Z1651,Z1651⟩,⟨(R u46 Z2456 46),Z5864,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3384,(R Z6772 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z794,(R (R Z4982 u32 32) u107 107),Z7832,Z794⟩,⟨Z1821,Z5528,Z1821,Z1821⟩,⟨Z2642,Z6164,Z2642,Z2642⟩,⟨Z3665,(R Z6868 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,Z7105,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R (R Z5245 u22 22) u32 32),Z1075,Z1075⟩,⟨(R u7 Z1993 7),(R (R Z5671 u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u120 120),Z6436,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4435 u32 32) u107 107),Z7403,(R u65 Z422 65)⟩,⟨Z1458,(R (R Z5347 u32 32) u90 90),Z1458,Z1458⟩,⟨Z2259,(R Z5768 u106 106),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6702,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u46 Z670 46),Z4654,Z7672,(R u46 Z670 46)⟩,⟨(R u65 Z1695 65),Z5443,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u110 110),(R Z5980 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3443,(R Z6793 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),Z5005,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,Z5568,Z1837,Z1837⟩,⟨Z2665,Z6218,Z2665,Z2665⟩,⟨Z3754,Z6887,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z247,(R Z4232 u22 22),Z7165,Z247⟩,⟨(R u71 Z1172 71),(R (R (R Z5269 u22 22) u106 106) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2036 56),(R Z5692 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2951 121),(R Z6538 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4470,Z7497,(R (R Z491 u90 90) u106 106)⟩,⟨Z1498,(R Z5366 u90 90),Z1498,Z1498⟩,⟨(R Z2321 u61 61),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),(R Z6726 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4925 u22 22),(R Z7753 u28 28),(R u7 Z707 7)⟩,⟨Z1737,(R Z5467 u106 106),Z1737,Z1737⟩,⟨(R u121 Z2542 121),(R Z6016 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z6816 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u20 Z879 20),(R Z5032 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1867 u68 68),(R (R Z5600 u32 32) u109 109),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6276,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3823,Z6920,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34664 ok34664)
