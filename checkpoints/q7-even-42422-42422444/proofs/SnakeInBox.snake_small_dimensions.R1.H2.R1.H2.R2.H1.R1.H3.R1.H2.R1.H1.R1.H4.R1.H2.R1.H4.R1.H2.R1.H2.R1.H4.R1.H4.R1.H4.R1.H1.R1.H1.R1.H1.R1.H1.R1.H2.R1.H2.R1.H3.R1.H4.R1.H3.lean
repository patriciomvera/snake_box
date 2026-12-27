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
private def s38881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 8560009908611962896406) (lf 57349)) (node (lf 127005875298467) (lf 1053928083168247836) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 9150485882748046737466) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234498250) (lf 138001058529300) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112710479093893) (lf 918836587893719098) (lf 7231979448788838760480) (lf 112710479093893)) (node (lf 34638307581975) (lf 119858310889556) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 128655746220118) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 1103490771363348516) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942551) (lf 126450683002891) (lf 8560226092389193351210) (lf 14563942551)) (node (lf 141300197744825) (lf 981894675969933364) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 1117002667207360584) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 1103509465343000646) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 8264979100320919928860) (lf 8191291226307494019142) (lf 10805829783)) (node (lf 57729259987013) (lf 1116998272918945846) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 1053962166686400598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457353) (lf 1044936278015803404) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 1026906483658555403) (lf 7969849206241004863510) (lf 1204363)) (node (lf 102816082665643) (lf 918834391085056054) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1035930175722405946) (lf 6375989319) (lf 6375989319)) (node (lf 8523735143) (lf 1130496975025029142) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433759) (lf 12886040662) (lf 8781587015776552484896) (lf 1433759)) (node (lf 9076653869361651925158) (lf 1117012565899018330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1117018064799334500) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360920) (lf 1103500667102363686) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738724379) (lf 125352782102539) (lf 936857586492899398) (lf 50031738724379)) (node (lf 13624729795) (lf 119852807913524) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8486484170782192386124) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 1130531064315183192) (lf 3277083) (lf 3277083))) (node (node (lf 10805829789) (lf 900805693018800156) (lf 8781650092559614853200) (lf 10805829789)) (node (lf 128107132035271) (lf 8633995060882726027318) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805726941383) (lf 136347898544214) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211609) (lf 8560262104693537964044) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1351813) (lf 119858310889483) (lf 8560262110191096102934) (lf 1351813)) (node (lf 130303739125901) (lf 1026922981165400122) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 1116994970625966138) (lf 5436448841) (lf 5436448841)) (node (lf 202317522337872) (lf 1130493676758532122) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 12013707411) (lf 109960491614280) (lf 8560145024297365651492) (lf 12013707411)) (node (lf 1414162721943142426) (lf 837769590141796404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 918844283602698312) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640382) (lf 138001998348358) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8043618171440365453450) (lf 981879287236476956) (lf 1071984267011932264) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 1117012562409111604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023779) (lf 1053954471447314508) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 7305577262904345001996) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 918820094346887196) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8412697182392592056374) (lf 58829979639883) (lf 58829979639883)) (node (lf 860263) (lf 9150612004428334268512) (lf 860263) (lf 860263)) (node (lf 3539301) (lf 8560054943508725055508) (lf 3539301) (lf 3539301)))) (node (node (node (lf 221195) (lf 9328820276) (lf 1044936278955327514) (lf 221195)) (node (lf 3959857203) (lf 109962706190408) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 1035940077366984780) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 138001058627616) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 112158642372615) (lf 8191327237512327004198) (lf 10537312389)) (node (lf 1432213954964701214) (lf 1116994970222805044) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 794653) (lf 8412697192288196706376) (lf 794653) (lf 794653)) (node (lf 3350935) (lf 1103500668712976446) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575444) (lf 85770363109404) (lf 8781623061066245931070) (lf 87971467575444)) (node (lf 56630687899719) (lf 864793395250806838) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425541) (lf 1035951066443415636) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162431) (lf 7674566187574735667212) (lf 3162431) (lf 3162431))) (node (node (lf 6778298403) (lf 8412697168098940895260) (lf 6778298403) (lf 6778298403)) (node (lf 8634058124478226456714) (lf 105565599203386) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835899593) (lf 1103463281961631756) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359091) (lf 8781559987581718446100) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548871) (lf 94568469200907) (lf 8781397859094644441110) (lf 548871)) (node (lf 126456052375714) (lf 109962706092084) (lf 126456052375714) (lf 126456052375714)) (node (lf 936861435992506508) (lf 8265060181606887161914) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444022773874507946) (lf 1130517865612050452) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7526974222789667537028) (lf 1008908577555300359) (lf 7674728328156437577760) (lf 7526974222789667537028)) (node (lf 93696104730988573316399126) (lf 128654404042836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 1026940574693621850) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 1103500666968145956) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319061) (lf 1053962166686400523) (lf 8781650071668893925418) (lf 1319061)) (node (lf 140750441922744) (lf 1053952271081603124) (lf 140750441922744) (lf 140750441922744)) (node (lf 122610177917086) (lf 1026932871938080844) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227925) (lf 1130522267282505802) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 900825489059938332) (lf 8781623065464292442182) (lf 12819095707)) (node (lf 48933703852101) (lf 900819986804178998) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777123) (lf 1035951066443415638) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 7453376395475658784780) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 7674728322658879438870) (lf 1597587)) (node (lf 129205167038635) (lf 1008906383632629814) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 8634058113476532584506) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 1103489670912180246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187981) (lf 125357211287563) (lf 8781695102167609573408) (lf 1187981)) (node (lf 9076653868811560468630) (lf 1053965469650600032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 126456723128422) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445854496202495295672) (lf 1130534359494672422) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85232590957989897410068490) (lf 126452293746699) (lf 1071965575314260038) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 128649974677556) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564909264) (lf 8412724216084984234060) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277089) (lf 1130534363252768862) (lf 3277089) (lf 3277089))) (node (node (lf 15100813471) (lf 8412616103305648078876) (lf 8781695132953935151192) (lf 15100813471)) (node (lf 15638012103) (lf 1008906378532257846) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 1008926171754922074) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 8559964871516177481748) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 126455380754443) (lf 8781695096670051434518) (lf 13221601413)) (node (lf 129753983303820) (lf 102266125140026) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912858317001) (lf 981894682815184968) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 1130507970409906202) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1117002668079775816) (lf 828755801064947750) (lf 14161207443)) (node (lf 105015911211163) (lf 100061195714612) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1026930672914825288) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 134704671424600) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236557) (lf 1053936881274535964) (lf 7674737351848366751806) (lf 18143888236557)) (node (lf 125907840311491) (lf 1053965465221333044) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 125351037157460) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 8191020978444014092300) (lf 3391797) (lf 3391797))) (node (node (lf 3422904355) (lf 1026906483659014172) (lf 3422904355) (lf 3422904355)) (node (lf 113813212455107) (lf 8634085132875273601078) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032805) (lf 9150639026026098540640) (lf 8121032805) (lf 8121032805)) (node (lf 3457383) (lf 1044936278552674324) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1269899) (lf 136347495333899) (lf 8781541976481743814682) (lf 1269899)) (node (lf 12550856883) (lf 1026930677746794568) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 12885606484) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1130514567882424352) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 119856096297044) (lf 1044936280029069354) (lf 10256777031044682629126)) (node (lf 106115691405487) (lf 12885590068) (lf 106115691405487) (lf 106115691405487)) (node (lf 12839366270349736509468) (lf 981894678385999944) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3514795) (lf 1130534361105285182) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 7527091322972686172188) (lf 7969885260326791331908) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 837769592020877366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 1035953265466703956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1026926280639807546) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 1130496974353940492) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375481) (lf 8560262109091584475156) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 819740897712504839) (lf 882806692101259286) (lf 286739)) (node (lf 7046750245) (lf 123156845822004) (lf 7046750245) (lf 7046750245)) (node (lf 1695823) (lf 918836587021303866) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1103509461987557396) (lf 15906676941) (lf 15906676941))) (node (node (lf 1216014782356865030) (lf 1053944576715079738) (lf 8781532972581023940640) (lf 1216014782356865030)) (node (lf 101717107859607) (lf 123156845822038) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 119859653361754) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264484952) (lf 1130534359360454692) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1777813) (lf 1026943869671735392) (lf 972881985465417790) (lf 1777813)) (node (lf 1597507) (lf 981896874993221684) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 112158642438220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 1130522267685158992) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 981890282352754716) (lf 8191291228506517274698) (lf 14966841503)) (node (lf 12101532535098123534404) (lf 8633977046484216512566) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407277777095) (lf 1053967664244621398) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 8781541968785162420236) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 11543150603) (lf 7969885235038023893014) (lf 1409392645)) (node (lf 129205167022243) (lf 1116992774689718326) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 9150593969139103825978) (lf 14966972619) (lf 14966972619)) (node (lf 1076488969238724782) (lf 1103500666028621846) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1712273) (lf 136352327729163) (lf 855785095276511268) (lf 1712273)) (node (lf 16711688377) (lf 1117018063457157220) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 918844280784126024) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 1130514568553513002) (lf 2105595) (lf 2105595))) (node (node (lf 120407060603027) (lf 94568469397532) (lf 999913478834339920) (lf 120407060603027)) (node (lf 46734412161093) (lf 123151745466420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214162190496) (lf 8486529206778466173004) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 900805695837372444) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638012101) (lf 100064014532662) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 8634112174264247173210) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 7305631310497920057364) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 136350985707640) (lf 828753601236353050) (lf 188423)) (node (lf 12819226795) (lf 12886310998) (lf 12819226795) (lf 12819226795)) (node (lf 114912724066449) (lf 1053952276853243976) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007267) (lf 1130522264061280282) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 112159514869836) (lf 909828290939273254) (lf 1220629)) (node (lf 1126004372998013082) (lf 1053942375476805684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331803290) (lf 109959619182664) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3187075) (lf 134705745166440) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 105563585675292) (lf 8781541996272953114686) (lf 18143888187405)) (node (lf 125907840311429) (lf 1117018059967332404) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 8456421460) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 8559964867118130970636) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 85770363371548) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 9150611981338590085174) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121032805) (lf 1035953267077333092) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 7305793440084505690132) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1206980094170578948) (lf 900819985864507399) (lf 8781623041275036631066) (lf 1206980094170578948)) (node (lf 12550824083) (lf 112161729445964) (lf 12550824083) (lf 12550824083)) (node (lf 119860928987282) (lf 126456722931796) (lf 119860928987282) (lf 119860928987282)) (node (lf 2023543) (lf 1130522264463933472) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 126450682986507) (lf 8781532978078582079530) (lf 12282159251)) (node (lf 105015911309487) (lf 125357211287604) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701911) (lf 9150593976835685220424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 1103500669115629636) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 8264961085922410414108) (lf 8560226106682844512324) (lf 6375612447)) (node (lf 113263121064130) (lf 918839889314283574) (lf 113263121064130) (lf 113263121064130)) (node (lf 9003056068993060733092) (lf 1053968763756265556) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 7453250294686092181516) (lf 3227973) (lf 3227973))) (node (node (lf 125355399856260) (lf 1008892086894460956) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436448837) (lf 105565599547450) (lf 5436448837) (lf 5436448837)) (node (lf 58830516477995) (lf 1130485979774369812) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 5903651740395191353366) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 900805692213133319) (lf 1071957876451164182) (lf 1138821)) (node (lf 1400875) (lf 11543756852) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1053944574500307002) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1130491477466808342) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 12885590023) (lf 8560181050895361425440) (lf 1695889)) (node (lf 100617327796375) (lf 11543756886) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 1117015865776078944) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956300009) (lf 1130507971215212582) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139169) (lf 1035953265466703883) (lf 909834889216999492) (lf 14564139169)) (node (lf 13356277955) (lf 1053954470104891444) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1053954470104973388) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 1130531063778312272) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455674396) (lf 1053947876390813724) (lf 8781623067663315697738) (lf 1297089471455674396)) (node (lf 119310502125765) (lf 918834385313693750) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608413863) (lf 1117019159478976598) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 8781559983183671934988) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 12886311051) (lf 7969930271034297679894) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 918836590108311610) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 9150620990736868098106) (lf 16040845519) (lf 16040845519)) (node (lf 7449944145) (lf 1103509462121775126) (lf 7449944145) (lf 7449944145))) (node (node (lf 1812111379) (lf 109956800512007) (lf 936849888569327652) (lf 1812111379)) (node (lf 34638576050203) (lf 126455380951142) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087627) (lf 8412634141893413404744) (lf 6376087627) (lf 6376087627)) (node (lf 2007277) (lf 1130534359763107882) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 900814493943660572) (lf 1044953873154637912) (lf 120409073868947)) (node (lf 55531042021381) (lf 8456421428) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806307) (lf 8634112166567665778764) (lf 6778806307) (lf 6778806307)) (node (lf 3522857) (lf 6272559594774731063308) (lf 3522857) (lf 3522857))) (node (node (lf 15100813457) (lf 8412634117704157593628) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 1053942375477067830) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 1053962168028708954) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 8560036929110215540756) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646737) (lf 12885327883) (lf 8191120065332397817882) (lf 1646737)) (node (lf 16040583343) (lf 126456723505254) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 112163071639628) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 1130493677161185312) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 1035940071326973963) (lf 1044936279760633894) (lf 10182836931262867980292)) (node (lf 69823216705591) (lf 900822184887795764) (lf 69823216705591) (lf 69823216705591)) (node (lf 745549) (lf 1035937872303800392) (lf 745549) (lf 745549)) (node (lf 3252619) (lf 1130511271360757822) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 981870486713958428) (lf 8560226103384309628990) (lf 88521223397517)) (node (lf 1026930679425286276) (lf 126452293746740) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603338648727339044) (lf 1053962166686400596) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 1053928081825906716) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 1053942376819408950) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032777) (lf 9150639029324633423974) (lf 8121032777) (lf 8121032777)) (node (lf 3408241) (lf 7969885233938512265236) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 1116992771199516683) (lf 882806692772347936) (lf 95118293082253)) (node (lf 1387137825643986964) (lf 1053954474534322252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385237) (lf 119859653066838) (lf 5973385237) (lf 5973385237)) (node (lf 8121147447) (lf 1130534359092019232) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237141) (lf 136347495596043) (lf 7674755355251759988778) (lf 1237141)) (node (lf 864796144299262110) (lf 12885934132) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 9150611991234194735176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 1130517868967493702) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 7379535384781250838556) (lf 7674755370644922777670) (lf 4228112407)) (node (lf 126457663250626) (lf 1008911881861857334) (lf 126457663250626) (lf 126457663250626)) (node (lf 61029942616135) (lf 128651317035092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 891813890684928012) (lf 3211591) (lf 3211591))) (node (node (lf 3691307043) (lf 8634112140179386712092) (lf 3691307043) (lf 3691307043)) (node (lf 130306155323595) (lf 8043681238323460374586) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630361895557480490) (lf 1130493676355878932) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 8559982887014198624278) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 8781370837496880168982) (lf 286725)) (node (lf 127005875364007) (lf 100067101294644) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 900822188511789114) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234498218) (lf 1130507970007253012) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112711552835717) (lf 102260219002891) (lf 7305766425083811184672) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 123156845822036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 136352327729238) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 1130514568150859812) (lf 7986798647) (lf 7986798647))) (node (node (lf 1515671) (lf 128649974693899) (lf 8781587021274110623786) (lf 1515671)) (node (lf 141300197744801) (lf 1008916274136809524) (lf 141300197744801) (lf 141300197744801)) (node (lf 123160269373598) (lf 112155958083660) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326223) (lf 1130531063107223622) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 8412553052910864777244) (lf 8560226107782356140102) (lf 12819112095)) (node (lf 48933703852103) (lf 105565331111990) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 1117012562409111638) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490121) (lf 7453340366678639755276) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 1035913683047514123) (lf 8191210135125922136086) (lf 1335435)) (node (lf 129204361732267) (lf 100067101540406) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 1053944574500323386) (lf 7449731143) (lf 7449731143)) (node (lf 8523735119) (lf 134702523662358) (lf 8523735119) (lf 8523735119))) (node (node (lf 1695903) (lf 119859653066759) (lf 8560262115688654241824) (lf 1695903)) (node (lf 9076653869361651925142) (lf 119858311184474) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 125357211500644) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360888) (lf 1130522264866586662) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85231410240267290920763402) (lf 1053968763756265483) (lf 972886383511928902) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 123151745450036) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490593) (lf 8634058123372137234508) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178785) (lf 1103512765085892696) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910173) (lf 900805693153017884) (lf 8781695128555888640080) (lf 106113677910173)) (node (lf 14027399367) (lf 918834387998048310) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941351) (lf 8412724223781565628506) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227993) (lf 8781623033578455236620) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1613957) (lf 123156846174304) (lf 8781623039076013375510) (lf 1613957)) (node (lf 130303739076749) (lf 1035930180420157498) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 918844288031883336) (lf 6510223437) (lf 6510223437)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1026930672914726923) (lf 8191327236412815376420) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 105565330522164) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287405265141786) (lf 109956934828104) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1720444884563509310) (lf 138002266783818) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043618172539877081226) (lf 1008900885000749084) (lf 7674728344649111994430) (lf 8043618172539877081226)) (node (lf 97926681115943860034904068) (lf 119855223881780) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772459235) (lf 1117004866230616140) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 85767679016988) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8634058111277509328950) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755017) (lf 1026943868799320160) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 882806691967041556) (lf 3359079) (lf 3359079)))) (node (node (node (lf 352267) (lf 119852807651339) (lf 7674728324857902694426) (lf 352267)) (node (lf 3557187619) (lf 109962706206792) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 1053954475876499532) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130507970812559392) (lf 2056371) (lf 2056371))) (node (node (lf 85771907383428) (lf 112158642372619) (lf 8560262118987189125158) (lf 85771907383428)) (node (lf 1432213954964668446) (lf 102263037575220) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 696397) (lf 8486484168583169130568) (lf 696397) (lf 696397)) (node (lf 3416479) (lf 1130522266477199422) (lf 3416479) (lf 3416479))) (node (node (lf 87971467575436) (lf 6863008536317934354460) (lf 8781650082664010203198) (lf 87971467575436)) (node (lf 98530627489893313900199942) (lf 7379535399074901999670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425509) (lf 1053965465221333076) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 8191075021639542636556) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275619) (lf 8634058096983858167836) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058123378647646346) (lf 105565599219770) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 1130484879725854732) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391859) (lf 7969930269934786052116) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 94568470110236) (lf 7674611229068567592982) (lf 155659)) (node (lf 126456052433063) (lf 112161729380404) (lf 126456052433063) (lf 126456052433063)) (node (lf 1062963875027697804) (lf 8412634134196832010298) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906726117) (lf 1103500665894404116) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046280383705464964) (lf 1026922976333217803) (lf 7969876233336327274528) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 136350985551956) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1035947773948379226) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1130525563267301412) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458901) (lf 1117012562409111563) (lf 882809992917844030) (lf 12416458901)) (node (lf 1153027620231119008) (lf 1117002666804314164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 1035940071327039564) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 1130525565817438282) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 918839887569453084) (lf 8560289158177139441734) (lf 14966579355)) (node (lf 57729796874309) (lf 8043681236124437119030) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 1117015860944044118) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260747) (lf 7674737324360576057356) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 85770362912779) (lf 8560172038198548529174) (lf 1597603)) (node (lf 102816082649251) (lf 1026920782142144566) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 9150566947541339553850) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 1103490770423824406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 126456722931723) (lf 828753601907441700) (lf 10805715085)) (node (lf 12953526455) (lf 1117015864433901664) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987481672) (lf 1117021363334217834) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056427) (lf 138001058709546) (lf 2056427) (lf 2056427))) (node (node (lf 102815008792731) (lf 1117021358502264843) (lf 936859785516154954) (lf 102815008792731)) (node (lf 8338874188302428700867) (lf 136347495596084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 8634085144969901506636) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293473) (lf 1103512766159634536) (lf 3293473) (lf 3293473))) (node (node (lf 10805813393) (lf 8486403079600620503068) (lf 10805813393) (lf 10805813393)) (node (lf 119311039013061) (lf 1026920777310175286) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266394278) (lf 8634103167064992415834) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178845) (lf 8781325800401094754324) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074183301) (lf 128654404042763) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 1062944631225090188) (lf 109964049088584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 1008916280579457096) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666396739890462770) (lf 1130512368456482842) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 112155823800331) (lf 855785095410728998) (lf 12013756563)) (node (lf 102816351084699) (lf 100061329932340) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 1035937872303784008) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 138003206307928) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830107) (lf 1116987276057837596) (lf 7969885257028256448574) (lf 2214830107)) (node (lf 125907840344261) (lf 1117015860944044084) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 126450683002964) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 8559955859918876213260) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 1035913683047972892) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047258185) (lf 1117015861346893920) (lf 7047258185) (lf 7047258185)) (node (lf 3359083) (lf 7674701299961603538964) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1400971) (lf 136348770959412) (lf 7674755346455666966554) (lf 1400971)) (node (lf 12282388643) (lf 1053952275511066696) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 119859653066836) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 1103496268653133856) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777044238822162438) (lf 125351037140999) (lf 1071957877793341482) (lf 10256777044238822162438)) (node (lf 106115691405471) (lf 12885606452) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 8412724213885960978504) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1103490773510832196) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 819740899725983772) (lf 8560181070686570725444) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 8633913996089433210934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 1053967664244621396) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436448843) (lf 1035933479894564922) (lf 5436448843) (lf 5436448843)) (node (lf 136355080077512) (lf 134702523580428) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408249) (lf 8781623037976501747732) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 891813891356016662) (lf 548883)) (node (lf 860199) (lf 125355869110324) (lf 860199) (lf 860199)) (node (lf 5436465227) (lf 102260353433658) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 1130531059751780372) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 1116994970222805003) (lf 7674737335355692335136) (lf 1187979)) (node (lf 135802102669479) (lf 126455380754518) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1026943873228505184) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307161192) (lf 1130496976098770982) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14564139157) (lf 1035951066443415563) (lf 1044939579503476798) (lf 14564139157)) (node (lf 4765294659) (lf 1008918473160097844) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1008918473160179788) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 1103503968455868496) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 1008911880117026844) (lf 8560226109981379395658) (lf 8191210140627843104918)) (node (lf 12101532535098593321030) (lf 9150485880549023481910) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407277777063) (lf 1117018059967332438) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 7969903243938975268876) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 100067101294603) (lf 8560181045397803286550) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 100067101884470) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 9150611983537613340730) (lf 16040714443) (lf 16040714443)) (node (lf 131407344681134) (lf 1130522263792844822) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14027071633) (lf 12885934091) (lf 882806693040783396) (lf 14027071633)) (node (lf 136352328261814) (lf 125355869323364) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 918844280918343752) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 1130517867088445482) (lf 2056429) (lf 2056429))) (node (node (lf 120409073885339) (lf 819749700650844188) (lf 1044949475108126800) (lf 120409073885339)) (node (lf 55530505183301) (lf 126450683002932) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 8634103159368411021388) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 918820091528314908) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668971721) (lf 981884780365398070) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870067985174806694) (lf 9150621008329054142554) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 11543863422) (lf 7305676349792728727578) (lf 319495)) (node (lf 16040452267) (lf 119859653738586) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 1117002671636545608) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 1130525562596212762) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 981896878281670732) (lf 936849888703545382) (lf 46732801122323)) (node (lf 1126002723126591642) (lf 1116992771199516724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020317460381850) (lf 981894675970048072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 138004280049768) (lf 3195139) (lf 3195139))) (node (node (lf 2214830101) (lf 900805692213329948) (lf 7674755366246876266558) (lf 2214830101)) (node (lf 1026932878649893058) (lf 125352782102580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1008926169741606996) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8781325796003048243212) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 981870486714236956) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 9150620988537844842550) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032777) (lf 9150639028225121796196) (lf 8121032777) (lf 8121032777)) (node (lf 3539307) (lf 7969876226739257507860) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9887797112474035109892) (lf 900819985864507403) (lf 828753601639006240) (lf 9887797112474035109892)) (node (lf 837769598262853778) (lf 1008918478260535372) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933445) (lf 128655746220116) (lf 5704933445) (lf 5704933445)) (node (lf 8523817079) (lf 1103503965234642976) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282224791) (lf 128649974677511) (lf 7674737340853250474026) (lf 12282224791)) (node (lf 105015911309471) (lf 126456722931764) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 1008916276150272072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 1103509465208782916) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 8412535038512355262492) (lf 8781587035567761784900) (lf 2080595991)) (node (lf 1035941177416278210) (lf 105565330767926) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9003074083391570215076) (lf 1117019159478976596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 7674611223571009454092) (lf 3260741) (lf 3260741))) (node (node (lf 1026915284114751620) (lf 8634103132980131954716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 7527172404258653405242) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 1130488178797658132) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 6272586621870053474326) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 85771235786780) (lf 7231979443291280621590) (lf 1204357)) (node (lf 1342104577679573002) (lf 837769597792239670) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5302214727) (lf 1116994970223018042) (lf 5302214727) (lf 5302214727)) (node (lf 7449960551) (lf 1103472078725873686) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 12885590027) (lf 8781541979780278698016) (lf 1302667)) (node (lf 105015642742935) (lf 1008926174841929818) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 123158188245088) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 1130512369261789222) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1777849) (lf 1053967664244621323) (lf 936856486981271620) (lf 1777849)) (node (lf 13624713411) (lf 1117004865827602484) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 112158642454604) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162395) (lf 1130534362313244752) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455674396) (lf 1116998271174115356) (lf 8191327260602071187536) (lf 1297089471455674396)) (node (lf 128106595147973) (lf 8043699250522946633782) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526599) (lf 126452293746774) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 7969930265536739541004) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 11543412743) (lf 8191291199919214952470) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 102266124795962) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 1035930177333149754) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909417) (lf 1130531059885998102) (lf 909417) (lf 909417))) (node (node (lf 5570207763) (lf 109956800512011) (lf 972878685588357156) (lf 5570207763)) (node (lf 32439015923739) (lf 1117021361992040554) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087579) (lf 8486421118188385828936) (lf 6376087579) (lf 6376087579)) (node (lf 140754267570412) (lf 138001461477438) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 6862900449933387776138) (lf 918828892453175324) (lf 1071975470918910040) (lf 6862900449933387776138)) (node (lf 97926090784102505085681668) (lf 1008926169741606964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 9150621000632472748108) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 828743704692031500) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 8486421093999130017820) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769540) (lf 1116992771199778870) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274597) (lf 1117012562812010586) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 8781397857995132813332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13422952580) (lf 109955995041799) (lf 8560054946807259938842) (lf 13422952580)) (node (lf 1071961176664260774) (lf 128655746760810) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 941365585509941392) (lf 981896881838440524) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 1130494776672829472) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 1053954470104891403) (lf 1071957877524906022) (lf 10182981046450943836164)) (node (lf 69823216705567) (lf 102260219002932) (lf 69823216705567) (lf 69823216705567)) (node (lf 745501) (lf 1053952271081717832) (lf 745501) (lf 745501)) (node (lf 3260675) (lf 1130512370872401982) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 1008892084880834588) (lf 8781587032269226901566) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 1117021358502264884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134550210374361710628) (lf 1117012562409111636) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 7453178237092054122508) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 1116978477548617756) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 1116992771602710582) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835916005) (lf 1053968765098475622) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441009) (lf 8560181044298291658772) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479126669) (lf 105565598990343) (lf 891813892027105312) (lf 112710479126669)) (node (lf 169328347742228) (lf 1117004869317623884) (lf 169328347742228) (lf 169328347742228)) (node (lf 48933972254741) (lf 123158187999318) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1130494776941264932) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376981) (lf 136348770959444) (lf 7969903260431649685546) (lf 12416376981)) (node (lf 864796144030826654) (lf 918844280247222324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 1026930674659786824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 1103500669249847366) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 7527109337371195686940) (lf 8560199086184591867974) (lf 6375596055)) (node (lf 1646665) (lf 1026926280371372086) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 136347898544212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 909828289194442764) (lf 3227975) (lf 3227975))) (node (node (lf 6912663591) (lf 9150620974244193681436) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082829) (lf 8265042167208377647162) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 1103473178103300116) (lf 131407411962027) (lf 131407411962027)) (node (lf 3416479) (lf 828750302432985110) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 828752501456273430) (lf 548869)) (node (lf 100067236438178) (lf 102266124582964) (lf 100067236438178) (lf 100067236438178)) (node (lf 130306155323533) (lf 918836584202731578) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1103490770289606676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 102263910203450) (lf 7674701306558673305632) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 125355869110356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 12885934166) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1103496268921569316) (lf 7986667575) (lf 7986667575))) (node (node (lf 1777815) (lf 8456421387) (lf 8560262121186212380714) (lf 1777815)) (node (lf 141300197695649) (lf 1026930672914726964) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708908190) (lf 981896874993287244) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 8633913981795782049820) (lf 8781587036667273412678) (lf 14966595743)) (node (lf 57729796874311) (lf 7527172402059630149686) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 119855223881814) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162443) (lf 8560145011103226118156) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 1053928084040663068) (lf 8560145016600784257046) (lf 1597579)) (node (lf 102815948431523) (lf 100067101556790) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 8265123232001670463546) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 138001058545686) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 119859653066763) (lf 8781623044573571514400) (lf 1695919)) (node (lf 9076626847213796245654) (lf 1026943871886327904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 1053968769527660646) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445854497302812229816) (lf 1130525563401519142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85232590831888008332066826) (lf 1117019159478976523) (lf 999907981276201030) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 125351037141044) (lf 15235342531) (lf 15235342531)) (node (lf 141302345441489) (lf 9150566957436944203852) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211553) (lf 1130534362850115672) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954589) (lf 8043681221830785957916) (lf 8560289168072744091736) (lf 123705863954589)) (node (lf 128107668906183) (lf 100061330178102) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143297191) (lf 8634085152666482901082) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 7010438369321756573716) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 125355869110283) (lf 8560289131788860375062) (lf 10000375941)) (node (lf 95119165653132) (lf 1053944578929672250) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223433) (lf 109964048367688) (lf 6510223433) (lf 6510223433)) (node (lf 974899) (lf 1130496975293464602) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1026930675532202056) (lf 8560262117887677497380) (lf 10403111059)) (node (lf 105015911276715) (lf 900819985864507444) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 981894675970031688) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884026638398) (lf 134704134553680) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 1026915283510263836) (lf 7969876249829001691198) (lf 1286173)) (node (lf 112713432342723) (lf 1026943867054456884) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 119852807929940) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 7674512144379207122956) (lf 3326251) (lf 3326251))) (node (node (lf 2885984291) (lf 981870486714220572) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 981884782781349942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 9150621011627589025888) (lf 8121032807) (lf 8121032807)) (node (lf 3408231) (lf 891813891221798932) (lf 3408231) (lf 3408231)))) (node (node (node (lf 614411) (lf 125351036878859) (lf 7674737332057157451802) (lf 614411)) (node (lf 3557187603) (lf 981894681473007688) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 1117004870659801164) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1130511269347491872) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 5772050439) (lf 8781623047872106397734) (lf 1237015)) (node (lf 11732696719070832541726) (lf 109964048269364) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 696349) (lf 8634058121173113978952) (lf 696349) (lf 696349)) (node (lf 3449251) (lf 1130525565012131902) (lf 3449251) (lf 3449251))) (node (node (lf 86321998758028) (lf 864791194482688028) (lf 8781695118660283990078) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 7527109351664846848054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 1117015860944044116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 8781370831999322030092) (lf 3309887) (lf 3309887))) (node (node (lf 6778429477) (lf 9150566931048665137180) (lf 6778429477) (lf 6778429477)) (node (lf 8634058124478159274122) (lf 981890284366020666) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542600) (lf 1130488178260787212) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424627) (lf 8560226080294565445652) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 85765396856843) (lf 8781415873493153955862) (lf 286731)) (node (lf 1035927981531652258) (lf 11543412788) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062962225558880396) (lf 8633995063081749282874) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 1130522263658627092) (lf 15906726093) (lf 15906726093))) (node (node (lf 253963) (lf 1035930175722176523) (lf 8191237162221244547104) (lf 253963)) (node (lf 105015777091751) (lf 11543756884) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 1053962172457893978) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136356019617974) (lf 1103509463061299236) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14563942549) (lf 119855223881739) (lf 891817192172601406) (lf 14563942549)) (node (lf 140750441922720) (lf 109959619084340) (lf 140750441922720) (lf 140750441922720)) (node (lf 6510338129) (lf 1053954470104957004) (lf 6510338129) (lf 6510338129)) (node (lf 3326229) (lf 1130534361910591562) (lf 3326229) (lf 3326229))) (node (node (lf 12819095703) (lf 105563585937436) (lf 8781650087062056714310) (lf 12819095703)) (node (lf 57730333745221) (lf 8412616117599299239990) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643239) (lf 123153758814294) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7969885229540465754124) (lf 3342667) (lf 3342667)))) (node (node (node (lf 873787397950750852) (lf 85771236130844) (lf 8781532967083465801750) (lf 873787397950750852)) (node (lf 129204361715875) (lf 1035927981396901942) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 981886981804605498) (lf 16040730831) (lf 16040730831)) (node (lf 131407344877774) (lf 1130512368188047382) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14026940557) (lf 128655746220039) (lf 8560036937906308562980) (lf 14026940557)) (node (lf 136902151184567) (lf 123156846067808) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 128655746383978) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056411) (lf 1130507971483648042) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 128651317035019) (lf 1044946176573243466) (lf 120407194837147)) (node (lf 1613893) (lf 8456405044) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 9150593979034708475980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326241) (lf 1130534363923857512) (lf 3326241) (lf 3326241))) (node (node (lf 12953329821) (lf 8633977032190565351452) (lf 12953329821) (lf 12953329821)) (node (lf 14027399365) (lf 1053942375477051446) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 9150612001129799385178) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162463) (lf 8559982885914686996500) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221666949) (lf 128654404313194) (lf 7674566195271317061658) (lf 13221666949)) (node (lf 129753983254668) (lf 112163072344140) (lf 129753983254668) (lf 129753983254668)) (node (lf 123709085573321) (lf 1026930679088971848) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 1130514567479771162) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 112159514853452) (lf 882806693175001126) (lf 14161240211)) (node (lf 1126004372998078634) (lf 981884780365135924) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331868874) (lf 1053952271081701448) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141303889002688) (lf 134705074077790) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15944730714125) (lf 94568470003740) (lf 8191246185913173721150) (lf 15944730714125)) (node (lf 112713432342661) (lf 123153758814260) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 128649974693972) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 8781316788803793485836) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 1053928081825890332) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 1008906380545622070) (lf 129206509478091) (lf 129206509478091)) (node (lf 860261) (lf 8634112179761805312100) (lf 860261) (lf 860261)) (node (lf 3391851) (lf 8560145015501272629268) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1663115) (lf 8456142859) (lf 7969930273233320935450) (lf 1663115)) (node (lf 12282388627) (lf 1117002670294368328) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 123158187999316) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 1130517866417356832) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044239291965446) (lf 125351037141003) (lf 7674701312056231444522) (lf 10256777044239291965446)) (node (lf 106115691372719) (lf 119859653066804) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 8486511190180933402696) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 1130514570298343492) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 819740899860201500) (lf 8781541999571487998020) (lf 2214846487)) (node (lf 127007083520195) (lf 9150422830154240180278) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041039229124) (lf 1117018059967332436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 7231889365801174908940) (lf 3178821) (lf 3178821))) (node (node (lf 125355869642914) (lf 8634085118581622439964) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 1053947878404079674) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1130514566540247052) (lf 1925227) (lf 1925227)) (node (lf 3424633) (lf 8781650059574266019860) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 105563585478663) (lf 936849887629803542) (lf 548899)) (node (lf 860197) (lf 126455380754484) (lf 860197) (lf 860197)) (node (lf 5436465223) (lf 981886979388637242) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 1130534358286712852) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 102263037575179) (lf 7969885240535582031904) (lf 1302673)) (node (lf 105015642841255) (lf 128654404042838) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 1035951072483262560) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 134702523793446) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1515681) (lf 1053965465221333003) (lf 1071961177267748926) (lf 1515681)) (node (lf 5033730115) (lf 1026932871938015284) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 1026932871938097228) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 1130525566220091472) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1026926278626541596) (lf 8781587038866296668234) (lf 1318945)) (node (lf 12101532535098593321028) (lf 900819989488533558) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 135805324288199) (lf 125352782102614) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 8191264172823892541452) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 102266124582923) (lf 8781541974282720559126) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 105565599924282) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 1026922978078392378) (lf 14966972615) (lf 14966972615)) (node (lf 131407076245678) (lf 1103503964563554326) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 918844280247222279) (lf 891813892295540772) (lf 1204243)) (node (lf 1531963) (lf 1053968768185483366) (lf 1531963) (lf 1531963)) (node (lf 136354476007624) (lf 8043699260418551283784) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105589) (lf 1130525563669954602) (lf 2105589) (lf 2105589))) (node (node (lf 120407194820755) (lf 837764099160358940) (lf 1071971072872398928) (lf 120407194820755)) (node (lf 55531042054213) (lf 128649974693940) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 9150611993433217990732) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 6051198665889813790732) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454621) (lf 8043699236229295472668) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564335817) (lf 1008906378532274230) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 1035947769519194202) (lf 1908841) (lf 1908841)) (node (lf 3342687) (lf 8560027921910960783380) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 102263909990452) (lf 7453250302382673575962) (lf 581639)) (node (lf 12819226791) (lf 123158188621920) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 109964048711752) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007219) (lf 1130531060154433562) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 1026932871938015239) (lf 972878685722574886) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 100064014286900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794715) (lf 1008916274136924232) (lf 794715) (lf 794715)) (node (lf 3219847) (lf 134706147819630) (lf 3219847) (lf 3219847))) (node (node (lf 1946329101) (lf 918820090991247388) (lf 8560199081786545356862) (lf 1946329101)) (node (lf 918844288368394372) (lf 1053968763756265524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1026940568519524436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 6051225687487578062860) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 1008892084881113116) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 1035927978309894198) (lf 120410416439491) (lf 120410416439491)) (node (lf 991337) (lf 1053967665586847844) (lf 991337) (lf 991337)) (node (lf 3285391) (lf 8560172037099036901396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1207006482449645572) (lf 1026920777309929483) (lf 8781397864592202580000) (lf 1207006482449645572)) (node (lf 169328347856932) (lf 1026932876770050124) (lf 169328347856932) (lf 169328347856932)) (node (lf 46734814781461) (lf 136352327729236) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 1130525562998865952) (lf 8121147495) (lf 8121147495))) (node (node (lf 100066162565266) (lf 128649974677515) (lf 8560181056392919564330) (lf 100066162565266)) (node (lf 864796144299327662) (lf 128655746220084) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451407) (lf 8486529204579442917448) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 1130534361507938372) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 8633895967397272535068) (lf 8191327254005001420868) (lf 4228112411)) (node (lf 126457260597442) (lf 105565330784310) (lf 126457260597442) (lf 126457260597442)) (node (lf 9003074085041038983332) (lf 126452293746772) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 855785093665898508) (lf 3342661) (lf 3342661))) (node (node (lf 125355869642884) (lf 9150611967044938924060) (lf 125355869642884) (lf 125355869642884)) (node (lf 5167947789) (lf 900822185693216826) (lf 5167947789) (lf 5167947789)) (node (lf 1630363545429098538) (lf 1130491477332590612) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 7010456384819777716246) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 85771235803164) (lf 7305766419586253045782) (lf 1335429)) (node (lf 1342130965958639626) (lf 105565331488822) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6375989323) (lf 102263037788218) (lf 6375989323) (lf 6375989323)) (node (lf 8523735147) (lf 1130493676490096662) (lf 8523735147) (lf 8523735147))) (node (node (lf 1433739) (lf 12886040660) (lf 7969930276531855818784) (lf 1433739)) (node (lf 135801968320663) (lf 1026940573351444570) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 1035953271506518116) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956185273) (lf 1130514568285077542) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320429716) (lf 1117018059967332363) (lf 972885284000301124) (lf 972878685320429716)) (node (lf 14161584323) (lf 112158642372660) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 8265123241897275113548) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195163) (lf 1103503968992739416) (lf 3195163) (lf 3195163))) (node (node (lf 158336117121054) (lf 105563586281500) (lf 8560262142076933308496) (lf 158336117121054)) (node (lf 13490512069) (lf 8265060179407863906358) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526567) (lf 1117021358502264918) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 8191291194421656813580) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155205) (lf 11543412747) (lf 8560226081394077073430) (lf 1155205)) (node (lf 95119232770189) (lf 981886984891613242) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9150639005135377612858) (lf 1712209) (lf 1712209)) (node (lf 909393) (lf 1130534358420930582) (lf 909393) (lf 909393))) (node (node (lf 1812127763) (lf 109956934729735) (lf 1044936279626416164) (lf 1812127763)) (node (lf 1414164371814629418) (lf 128654404206698) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107521051) (lf 8633995070778330677320) (lf 6107521051) (lf 6107521051)) (node (lf 69826438225983) (lf 134703329247300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043492070650799079562) (lf 94568469659676) (lf 1044957171689521246) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 1026940568519524404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459523) (lf 1035940072937799756) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454609) (lf 8633995046589074866204) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 100064014549046) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 8486529217773582450784) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 7453250299084138692628) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 112155286732811) (lf 8781415875692177211418) (lf 1138699)) (node (lf 1466419) (lf 136352328155256) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1008918479602712652) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 1130496975696117792) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 1117004865827602443) (lf 8560145025396877279270) (lf 10182981059645083369476)) (node (lf 69823216672799) (lf 102260353220660) (lf 69823216672799) (lf 69823216672799)) (node (lf 794709) (lf 1117002666804428872) (lf 794709) (lf 794709)) (node (lf 3285391) (lf 1130514569895690302) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 1026906483658752028) (lf 8191327250706466537534) (lf 88521223348365)) (node (lf 1026932878649892996) (lf 128651317035060) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1603336999258325028) (lf 119855223881812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440955) (lf 7674539165976971395084) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 85770363387932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 900825491073204282) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 1117019159881777254) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457393) (lf 8781541973183208931348) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552868493) (lf 105565598990347) (lf 936849888300892192) (lf 112711552868493)) (node (lf 1499191) (lf 112161729790028) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 125357211287638) (lf 5704818709) (lf 5704818709)) (node (lf 8523800663) (lf 134702523777060) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319063) (lf 8456405003) (lf 8560199070791429079082) (lf 1319063)) (node (lf 860289795624386718) (lf 109956800512052) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195679) (lf 9150620998433449492552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 1103503967784779846) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 837755298235498524) (lf 8781560015069509140550) (lf 6375858207)) (node (lf 44535120453701) (lf 1035933479626129462) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 1026940568519524438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 936849886958714892) (lf 3260743) (lf 3260743))) (node (node (lf 10847144912192639614982) (lf 1035913684658733084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 8412616119798322495546) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 1130494775867523092) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359103) (lf 7010483406417541988374) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 828753600967917590) (lf 155655)) (node (lf 126455515504802) (lf 12886310964) (lf 126455515504802) (lf 126455515504802)) (node (lf 1062963875027697860) (lf 8043699252721969889338) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224435015574619766954) (lf 1130514567077117972) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 6346382602072256233604) (lf 981886979388424203) (lf 8560145022098342395936) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 126455380754516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1008926176184107098) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 1130517866685792292) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139159) (lf 1035947767908483083) (lf 8781623050071129653290) (lf 14564139159)) (node (lf 106115624272032) (lf 1035937872303685684) (lf 106115624272032) (lf 106115624272032)) (node (lf 123160269275294) (lf 1008918473160163404) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195157) (lf 1130517869235929162) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 837755301054070812) (lf 8560262136579375169606) (lf 10671579287)) (node (lf 57730333745223) (lf 900819986669961270) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118569510) (lf 1026943867054456918) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195211) (lf 7969876222341210996748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 1116978477548142603) (lf 8781505945485701529622) (lf 1335443)) (node (lf 129204227498147) (lf 981884785868357686) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 8412697184591615311930) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324303) (lf 1130507970141470742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927837191354318986) (lf 125357211287559) (lf 8781650066171335786528) (lf 927837191354318986)) (node (lf 9076653869361651826838) (lf 1035951071141085280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 1117019164310962278) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9187586568371679461560) (lf 1130531060959739942) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85232590957989897477251082) (lf 1117019160754192486) (lf 1044943977549987910) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 126450682986548) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 981896877409255500) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244321) (lf 1103509466953613406) (lf 3244321) (lf 3244321))) (node (node (lf 12953329823) (lf 8265042150715703230492) (lf 8781650096957661364312) (lf 12953329823)) (node (lf 14564270279) (lf 981884780365381686) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 9150593986731289870426) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342681) (lf 7674521155976508391444) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 125355869429860) (lf 8781650060673777647638) (lf 11074117765)) (node (lf 129753983303844) (lf 1116994973712973882) (lf 129753983303844) (lf 129753983303844)) (node (lf 12396644407632502292552) (lf 109964048384072) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 811059) (lf 138001058578458) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1035937872303685643) (lf 8781695104366632828964) (lf 12013723795)) (node (lf 105015911276699) (lf 918834384642424884) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1008916274136907848) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 138002669437008) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236565) (lf 1035922482765021212) (lf 8781532989073698357310) (lf 18143888236565)) (node (lf 125907571876035) (lf 1035951066443415604) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 123151745466452) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 7969660049559096819724) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 1008892084881096732) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 8412724203990356328502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274569) (lf 1035951068054077536) (lf 7047274569) (lf 7047274569)) (node (lf 3424615) (lf 936849887495585812) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155211) (lf 128652189450292) (lf 8560181047596826542106) (lf 1155211)) (node (lf 3959873587) (lf 1008916279237279816) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 112163071967308) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1130512368859136032) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 5772050443) (lf 936849888971980842) (lf 10256632915856606773254)) (node (lf 106115691405495) (lf 112163071557684) (lf 106115691405495) (lf 106115691405495)) (node (lf 630813) (lf 9150566955237920948296) (lf 630813) (lf 630813)) (node (lf 3482023) (lf 1130531062570352702) (lf 3482023) (lf 3482023))) (node (node (lf 87971467526284) (lf 7379517370382741323804) (lf 7674737355146901635140) (lf 87971467526284)) (node (lf 98531217821732469624815622) (lf 837769591886659638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 123153758814292) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326271) (lf 7453223273088327909388) (lf 3326271) (lf 3326271))) (node (node (lf 125905692565667) (lf 981870489130188828) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1008911882130292794) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1130491476795719692) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3252619) (lf 8781587009179482718228) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 85771235524636) (lf 855785094336987158) (lf 548875)) (node (lf 319525) (lf 119858310889524) (lf 319525) (lf 319525)) (node (lf 1062963875027648652) (lf 9150503897146556252218) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906726061) (lf 1130525562193559572) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 1053944574500093963) (lf 8560172043696106668064) (lf 647199)) (node (lf 105015777091735) (lf 119858310889558) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1117012567241195610) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1130531060825522212) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 1026943867054456843) (lf 936853188446388286) (lf 1515669)) (node (lf 140750441873568) (lf 112155823800372) (lf 140750441873568) (lf 140750441873568)) (node (lf 53332690018385) (lf 1117004865827668044) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 1103500669920936016) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 105563585953820) (lf 8781695123058330501190) (lf 14966579351)) (node (lf 57730333810761) (lf 8486403093894271664182) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726957799) (lf 1035953265466703958) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 8560181039900245147660) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 11543150599) (lf 7674737329858134196246) (lf 1089541)) (node (lf 129205167055019) (lf 1053942379906416694) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 8634085135074296856634) (lf 13893198023) (lf 13893198023)) (node (lf 131407344877742) (lf 1130514567211335702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1319057) (lf 128655746220043) (lf 828755800930730020) (lf 1319057)) (node (lf 16711622839) (lf 1053967668673855588) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 136352327778424) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 1130512369530224682) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 136347898544139) (lf 972891881070067792) (lf 102814874558611)) (node (lf 55531042021443) (lf 119852807929908) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564843680) (lf 1008918475173527628) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 9150485866255372320796) (lf 15100813469) (lf 15100813469)) (node (lf 14564270277) (lf 1116992771199762486) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 1026940570264436826) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211615) (lf 7231844334202947633172) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221798021) (lf 136350985551883) (lf 8781370839695903424538) (lf 13221798021)) (node (lf 11745452199) (lf 12886310996) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 1035937878343729224) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 1130517866014703642) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 112155958018059) (lf 891813892429758502) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1008906378532012084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331868826) (lf 1117002666804412488) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 138003608961118) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 819740897712701468) (lf 8560181067388035842110) (lf 1946378261)) (node (lf 125907571875973) (lf 1053967664244621364) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 136347495612500) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 7674521151578461880332) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 1116978477548601372) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 8634103147273783115830) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738633) (lf 9150621013826612281444) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 8781505944386189901844) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155085) (lf 105565330522123) (lf 8560262112390119358490) (lf 1155085)) (node (lf 12550824099) (lf 109962706534472) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 125357211287636) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 1103500666699710496) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 126450682986503) (lf 7453367404769078444074) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 123158187999284) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 8634085142770878251080) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 1103496271069052996) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 8043600157037493141532) (lf 7969930296323065118788) (lf 4228128799)) (node (lf 127007486189767) (lf 900825490804768822) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229092) (lf 125352782102612) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 7305676342096147333132) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 9150593952646429409308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1116998273187381306) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 1103500665357533196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 8781695095570539806740) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563585478667) (lf 1044936278686892054) (lf 77978150488493595035746308)) (node (lf 162734700544036) (lf 136350985551924) (lf 162734700544036) (lf 162734700544036)) (node (lf 6376005711) (lf 1008908577555513402) (lf 6376005711) (lf 6376005711)) (node (lf 1067481769849749676) (lf 1130488178931875862) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433745) (lf 112163071557643) (lf 8191246169420499304480) (lf 1433745)) (node (lf 105015642841239) (lf 136350985551958) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 1053965470992777312) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307046488) (lf 138001058676774) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1777825) (lf 123153758814219) (lf 891820490707484740) (lf 1777825)) (node (lf 5033746499) (lf 1035940071326974004) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 1035940071327055948) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 1103509466014089296) (lf 3293463) (lf 3293463))) (node (node (lf 158331889238044) (lf 1035933477881298972) (lf 8560262138778398425162) (lf 158331889238044)) (node (lf 114912455614661) (lf 918834385179476022) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288167) (lf 1053968763756265558) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 8560199054298754662412) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 12886310923) (lf 8560199059796312801302) (lf 2483200005)) (node (lf 8633913991695816810634) (lf 900822191598796858) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 8634112156672061128762) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 1130525562327777302) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 918844280247222283) (lf 909828290805055524) (lf 1543675923)) (node (lf 34638576115755) (lf 1117019162968784998) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 8265060189303468556360) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 1130531061228175402) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 105564660269084) (lf 999917876880851032) (lf 120409073901723)) (node (lf 55531042086981) (lf 136347495612468) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1026932873683042380) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 6124985642184786214924) (lf 3457321) (lf 3457321))) (node (node (lf 12953329809) (lf 8265060165114212745244) (lf 12953329809) (lf 12953329809)) (node (lf 15638077641) (lf 1026920777310191670) (lf 15638077641) (lf 15638077641)) (node (lf 7047274597) (lf 9150639022727563657306) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 12885327879) (lf 7969759136447480545306) (lf 1646725)) (node (lf 16040452263) (lf 125357211877476) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 112163071623244) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056439) (lf 1130534358689366042) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122309) (lf 1026932871938015243) (lf 999900283486847014) (lf 46732801122309)) (node (lf 1564735) (lf 105565598990388) (lf 1564735) (lf 1564735)) (node (lf 745557) (lf 1026930672914841672) (lf 745557) (lf 745557)) (node (lf 3227907) (lf 138004682702958) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 85767544537116) (lf 7969930293024530235454) (lf 88521223397525)) (node (lf 8412634141899923931268) (lf 1117019159478976564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727339076) (lf 1035947767908483156) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522871) (lf 6125012663782550487052) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 1026906483659030556) (lf 15235080355) (lf 15235080355)) (node (lf 129206509461699) (lf 9150639002936354357302) (lf 129206509461699) (lf 129206509461699)) (node (lf 860233) (lf 1117018060370149476) (lf 860233) (lf 860233)) (node (lf 3375473) (lf 7674737328758622568468) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1207006483456303114) (lf 1053942377691824182) (lf 7453250305681208459296) (lf 1207006483456303114)) (node (lf 169328347856916) (lf 1035940076024807500) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973385285) (lf 12885934164) (lf 5973385285) (lf 5973385285)) (node (lf 8121147479) (lf 1130531060557086752) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 128652189450324) (lf 8781541985277836836906) (lf 10805764245)) (node (lf 864796144299327646) (lf 136352327729204) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451359) (lf 8634103157169387765832) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326221) (lf 1130514570432561222) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 864793393505976348) (lf 8560262135479863541828) (lf 6375596059)) (node (lf 126457663258823) (lf 981890284097585206) (lf 126457663258823) (lf 126457663258823)) (node (lf 1892455) (lf 1117021358502264916) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 882806691430170636) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1026906485403975708) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 900822185827434554) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 1103472078591655956) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3187075) (lf 7674539171474529533974) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 1026906483658555399) (lf 7674701301061115166742) (lf 1597573)) (node (lf 10994736881380117200906) (lf 900819992575541302) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731147) (lf 1008908577555529786) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 1130494776001740822) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695883) (lf 12885606411) (lf 8191291205416773091360) (lf 1695883)) (node (lf 7010591510958326464662) (lf 1053962171115716698) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1053967670016032868) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 1130517866820010022) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 1044942878038360132) (lf 1269787)) (node (lf 15235326147) (lf 5772050484) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 8412697194487219961932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244315) (lf 1103509466550960216) (lf 3244315) (lf 3244315))) (node (node (lf 158336117121052) (lf 7527172387765978988572) (lf 8781623070961850581072) (lf 158336117121052)) (node (lf 119311039013063) (lf 8412634131997808754742) (lf 119311039013063) (lf 119311039013063)) (node (lf 127008828350631) (lf 128651317035094) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178841) (lf 8781587004781436207116) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1220741) (lf 11543863380) (lf 8781587010278994346006) (lf 1220741)) (node (lf 130303739125925) (lf 1008908582655885370) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 1053944575842664506) (lf 5436465225) (lf 5436465225)) (node (lf 860241) (lf 1130491477735243802) (lf 860241) (lf 860241))) (node (node (lf 10403094675) (lf 109956934729739) (lf 1071957877390688292) (lf 10403094675)) (node (lf 1414164371814629402) (lf 136350985601144) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905995) (lf 9150503904843137646664) (lf 52232909905995) (lf 52232909905995)) (node (lf 1720444884563640414) (lf 134703463465030) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8043618172539944263818) (lf 94568469676060) (lf 1071978769453793374) (lf 8043618172539944263818)) (node (lf 97926681115941660810297348) (lf 1053962166686400564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459491) (lf 9150639015030982262860) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331))) (node (node (lf 8265006124671624773776) (lf 9150503880653881835548) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 8265123229802647207990) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 8634103170363527299168) (lf 7047274569) (lf 7047274569)) (node (lf 3457381) (lf 7674611227969055965204) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 5637570571) (lf 936849887898239002) (lf 106507)) (node (lf 3691421747) (lf 12886311038) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 1026932878112227404) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056419) (lf 134702523744288) (lf 2056419) (lf 2056419))) (node (node (lf 10537312403) (lf 1117004867103031372) (lf 8781587019075087368230) (lf 10537312403)) (node (lf 1432179320012849182) (lf 1053944574500094004) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 794701) (lf 109959619199048) (lf 794701) (lf 794701)) (node (lf 3293443) (lf 1130517868430622782) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1053928081825628188) (lf 8560262132181328658494) (lf 720662262378037388)) (node (lf 1630279) (lf 136347898544180) (lf 1630279) (lf 1630279)) (node (lf 1603338648727093284) (lf 1026943867054456916) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522875) (lf 8559982881516640485388) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 918839889582719034) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 1117021358905032810) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95118293049477) (lf 918836583665713163) (lf 1044936279357980704) (lf 95118293049477)) (node (lf 30239992635415) (lf 11543429204) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544182333624451366932) (lf 126456722931798) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800631) (lf 138001058660388) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458903) (lf 123151745466379) (lf 7969930282029413957674) (lf 12416458903)) (node (lf 106115691389089) (lf 109956934729780) (lf 106115691389089) (lf 106115691389089)) (node (lf 123160269373646) (lf 9150639012831959007304) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260687) (lf 1130525565549002822) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 8043618171436002656284) (lf 7969930297422576746566) (lf 10805829787)) (node (lf 48933166964805) (lf 1053947878135644214) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 1035947767908483158) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 972878683977744396) (lf 3342663) (lf 3342663))) (node (node (lf 100617059360931) (lf 9150638988642703196188) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871693) (lf 8633977048683239768122) (lf 130305886871693) (lf 130305886871693)) (node (lf 129207851638955) (lf 134702523645972) (lf 129207851638955) (lf 129207851638955)) (node (lf 3383707) (lf 7674566193072293806102) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p38881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c70a82470d621abc17c82fd051a2ae418781ad010d49ae35982551c2a091c357925d05fa0a3414d8e24a4bb009c934802b0d5a1aac0518191031a0f9470b8e2f1c6e17bc2608a9e801300247104ab98d621abc04a80ab157100267228eb51d62018405e84250982002270ac6af0d5649aa147c6b30d5e1aac147928100ce385492e8255048e49ae0e9823aa4bb3854748820f1d511b7636e871501cd3856940828f047a3ae4031925d02d206440c6818903063ca471e8e571cf21d5c02880911dae3854935525da4ba051493a8e571dae385608a810f1cf2051c70a528782e6039a942c15924e9497692e8e792507045476b52618bba07c292ed28304aa3aa402980a525020a3c930823d1d72018c35681970e461b4437c80910eae4972941c1950d621abc17e82f905560c3a940c78b051d49fe3fc871c8f171acc35786ab0492093403582510f1549f6126878b839a08ea3bbc4310a111b563fb87768013049438e87210daa1b7437d878b012200241e2527b8da21c8c0cc526b817a01449355279832e49de0489259a4b21c8a93ac6af0d5a49ce034813ea4e31ac4357830f05e949be357818305fe0be2936c0bd012249ae37c86fb0dfa1b4436a86d90e461c743898199024a13b4074526983124912399c7150faa1cca792c7250e0f1fe4383428f9dae3c9414786af03da3a441078ea924d20a3417e5269851e0954754820f03da3a42933c7ff0fc107d635786ab00d607d2932c3fb07c147ee03691faa4c720043e6c7fb0f99496e35786ad24b507d6128823683db07b400e81f4a4c305a435786ad02d605b472b8e3d24bf01a492d525d8a123ca292dc0c5028549663fb86f8a4af1c74923c6d51e5b1bec04847578d5a1aac210841d1e0a481c786428f851e46dc16b925704aa3aa41098f2d1dae1bb402d811b02061d5c9235257851e1abc17e8f25832206240c18ed71cf2395c79486b10236043c792852d1c2a05842888147128546de35787dd812a025c17e46e784aa0bde0e58204851f0bdc35886570c9e0a3c15786a2851f0bdc147869f1dad1b9637387dc85ef0bdc37291b6a4ab13ac29751b794ba0aac76b46e58b6a0a3c24782d723661b9433b8a9895730c3c17c46ed8d66197c3278041008615ca372c5b5051e123c34887ed0dca1f6c3f486ed05ae46cc1dc8a6f0c82110453e91b71572297c21e86b10d5a1aac32f865724aa481c2d9828d022e0c3a92ac6b3080e102c1a8924ca36f1f0c53786ab157a14ec2c08361153146ce33986c11deb46cc34842f785ee175479642f78cbe193c359856d1e5a195c77a8a6d0b8e2adc17b85aa9deb21443568aa10d562aec1a58347236d0a3e35986b10cbe195c3278f25051e491c77a856f0ada1a84796804f14da0e3c8ed8f1a9deb3bd435886570c9e0abc352525386320dd2928c01f005607aa927c04323b53bd6356828f15422afc2da82d7248e3bd432087d70dda1ff436284f3152d3bd65368f250d661ab4355843d07060e242208f051dea29ec903804308164936054805aa48f1ab492385e124972a2c924c4d71541491e35986b10d5a1aac32f86570c9e15b4350834b068e2aec5508851236f29ec1f183bf1e190a3e14791b6a48b1abc356924380d2050a8dbc2f71e4a197c32b82d71c7a1d5c79685ab0d5a46dc24184851e523c140c884350a1146de2e28a928eaf38f479286ab0b6a1d4c55e875714de177455c853b0cea1a4c3f486ed0f8616042428a988eaf3c9424d8a988ea719cc8db42f7851a3b5a147c28f1dad0bd617b80a105e91bae37587568dc70afc3ac875b0dda1b8c3a387e90ea609d43498211050548a69148758a48307540eb866a8dd31ba43f9523fa45648ce91987fca47b01ec207523b8ce61b0a91cc277246f1fac91ac7fb0e9148ce37687e90d2948c63408361091148be344866d0d920ab4352522da3fe00b2915c67f0d851d463ff8750a4531ffc3a35227954a489626e8a84a447125c1b091888fcb1f943255221836a14c23cdc7ff0f35487e35782cf05a209bc11a474b8fde1d2a90ec07b0366058a90dc1b100f6058a90cc65f0ca21aea90bc251046548561278234a4270cec00b876d0fee1b3a908c60d07a6101a230c6bf0c821ff43ff87d688af115c04c8460a41f006c0148354a41b073c0e682d2a4170b3c169806b039a094411a5209886a47d28efc32123bd481e036842f06420f92354c6c70d510b4e35782d28ec31fdc3b052058efa480e3ea87148b17162c2ca866aa403027c01651ff839e074433551fd885e0dc28fdc43107c947e621c80a6a3ef030c23851f5830a14028f9c6c90d5147c634386a6a3df00a407147ad8fee1eb28f6c3b700b547ae33686a8a3d314848f3c42b08bd479635586af187d478e1d8805aa3c31fdc3c751df80da10bc1ee51dd8d6214c28eac5270d75147e28f86ba8a0701b418d91d489ff140c05184fea3a310a48e851db816247661d6805aa3af0614290842b0a0947561fb842707b9474e21483a306e147461d1845ea39f19848e6c6530d75472e1298236a393074c11951c78d2615648e2c7eb0f771fec3dd51c38cc2194c8e0c6150d7546fe0268166a37b030c0668160a377113422a80a6a37319cc2d785b30b6a18648dbc693236b1b048d9c7e923631ffc3fe51af819a04f28d6c6790d2946ae0e9824f0419) (ReplayFast.packedGroup 6 0x9d40ef81e5179e15bc2da86d905622f5a36cc6730d2507e63558267169e077c0fc922915e907e65a781f91d76188e9388e47030649a4942802700361e2c0f541f9969e32b43578b3f05fe46dc37182fd014a094412c86d1051e07e495781f50c4639dc76086d88c471b44147811b0d5a1ac4109862302da05c49568e371d8214c428246238c463a6a957c28f1c8a4abc31146e3967e32b40c481911ca619fc35686ab0dc52cfe97c8e488dc70ac497986e3167d4be603486ad0d621abc186817f035a04fa3d4c7fb0f512d3e656867f04ce2d3c97c82bf0eb21d743af87ff0fde1dac3a38755100e09d414181e503f64bec97986c2a5f748ac327865f0d664bf497d86ad0d5636c42798d96a5fb1ab43558dab09e6364297dc5db0add4be665692f925ef48ac97b8800a5f31ab43558b3f967e13cc59a4b4f8cfe1b8c5a786930fd64bde3fd875b25ad4bd61d0845a969f193c32f86b30d5616d42e8856f169d1b8e13386e2995b099c3558cad1bbe19e43718b5c995b099c3558cad0d5e0afc3ac87ff0e8e0ac475d8e4703120bf412a8b5d1d2e083c13a52f38d56377c3568db709e63672978c4f317714bbe15582a28fdb1fbc3f652ed8e020242713ce4903ea389a3cbc7fb0f2d4bae1308276a5cf1aac35792e717d94ba635586af148a2af416c8a2ea5cf1aac97382d919594b9e3558b7ea5cb19f427886c2a5c7098413a52e19dba107c77452df83120bf270bceb71c2d4b760bf9284a5b716e48e341f5830e07d296cc0690d5a1abc05f815b02814b5e13382d9057d4b562168632a5a71ffc3fe923aa5a3098415f87590ffe1fa434952cf9c8a17bc72652cd8d5610e431952cb885a029a964c4390a094b1e96082fca53b02a494e4de7817e49a26f2c1cb03d5378e6f392c71bc6051c6f252c782a205246f94de79bea38fc0a68de6a58b1abc15882af05e94b0e355862ea583028c31952bd9cd205b471752af822a040c95752b784c248a2957d2af1c2e05ac70c4eb781ce02f405b8df29d373adc76092968c47014c031861d0c46491a39dc7f70e7539ee0c88508909b1ab43558eb1240e3aba398c7e70e611b6631e8e6c8da3040c00486d9051e1ab470f86d102da05ec72d8ea523ae3a9a36cc6af0d56017403080631c863a4c0c4884c8da3002470f92b700a20a3c95e86af01221be437e86d10db21c8c3898e7b1d263a6c72d82ff05ea09f40734ea78c7a3a7a74dd2b700a21ab435580e9033a142c27f8ea5090e13b42788e9b1b72481c2f78e9c9cf74adc02886af0d5601ac128823704761e2c00e81cd1cf6085475380a900b60ee41d48ea31d36121407452bf828a065a95ec6ad0d56107c2118e9d240e3a6a95dc05101224a0407752b7816a02f495b522984ea48a415f52b98ffe1d6295bd2691c854ad605182fc9cef18ec73b52b384ea4ac691b8692a55f05b40b98e3ea55b18ec71d47498e9209d2378c7f90de14aae8d887b8a5531564933c64b24ce1ee2953c72f254b1fe439e52a3836a0c3a950c16b02920244039929f8df21fdc377529d80ce00f40434c3b8d5e1aac61d861d186d4a6e01e803f02c9496e213925a9def107c2118ef68dc31dfc04886e10e054a6637e8090a52f18f4759529181220d9437e928b8fce1dea932c05300aa3a6a92dc0670d5a1aac9324ab98d5a1422426d24504a2009c11d41f580d2496a004c0090f1607d41478ab91d560a3c0048ab904aa1ac43578063109a0c3c17a82f904fa0a6c0b4819103124a42944ce4b240e3932936c0bd0db92136147800915721e2c12a86af03060be417e827d05362132760c04123d92136712926d02e602f40288063109a4a24053841101221bf436c871301de18f4763842b08523b3c2438ec0a51302cc937c63d1d8d2136355806d109a17bc761526d9c8e06b493a525d80da385621380a695731e2c0fa82550d5e1ab4355828d24de0bf4102809b014605a40c88189005607041f28ab900a237e470a92891cd237b47268f0b029210949364e1582c61ab46f48e451cba3ac475a81490982250255cc18d013607d492e8e208013095400481cb2516095414786b10d5e2ae40b48191031a06240c1830f05ea09f470a5295a502024236ec6dd01214a4e3f387129c2b019c70a8df9252338947238051017a039c94992818e261f9c37e46dd8dba1bfa935c3a30b512ae612a8ab90012072c02380671c2a0a3c35886af05f20bf4053830f04fa0a6c9428df9040e49ac723865f0cae4a042d4836f00b54a0620885991c4a014405e80911d821bf436c871301de18f42438ec708563b3a935ce2502e6391a72cc63d1c9d37e603080631c8900260048df89c3b1fdc3874df9807a4a02004c0090d6609540338e15048e0a3c04a8169032206340c4818324d6018c9488e1d1c823964745842524da019c0a28147010e01146fc526d80a249b2948c28f04aa019c70a800924d607140c6816901464a2c94852939c4a3b3c028842501214a4603386ad0d5618f47128ec700a24a249328ec2a51f0954945c28d040949ae12a8205051a3aaa004c6b304aa019c70a8247051e1ab4355801d004e00ac9349281012a028c0b481910306022c04383e502c20f9c0a2926b031a0022935c1c124d60144945528d8faa1c82945d289021e3b0a944c063083e17bc923c21d248e1cf2940c6b304aa)) (q (ReplayFast.packedGroup 6 0x24475286f90a0a1fdc285872303391ba678a842d0d5a14243b1419b82ea018435686ab1bd239740a4819b1332264439483c10dd11d8e02986b1061a05d403086ab0d5e4c8492d82b926b613045f683c101221bfc3ea876325f64c3c0818ecea6b71ac418686630cae4d6a9aec4c126b5496e03786b1061a10f4331865724b64d6e97f935726ab040c15453218d661abc124816326124c82997c6ad0d5e2f92990c6ad1bd2397475a81490982264278acf152642045474b53219e2a3a4c15c86ad0d621abc1868be509824c7c7524f15a6aa4c84029817526ba0ae40e3935b1e2a104c030932ea6bb3ad49adc4c126b304549abc6630cae1ac4150830925fd4d5635686b1061a4c7c380c05302ea018475982b9038e1c04947d353251e3c529a9c41301213ace358852f0d5a397475a8eb326a313042898c86a65f1c040484e7989824cbc73c534f8a6213fa9a6c4af0a614d2e21580a6a3b3476403a530f89824c3c1408ea4a69300f402d53479dca398c35686b10d5614bc76f85131b4939e679486b10a5e39e478d52cfa59e1ff273cc6ad0d5e0ae49978c250a2639e29a2cec326871304767470b8faa1c2a9a0c1ad061d4cfe21c9326a67b104420d86371db538f671e85ef1c414cee0bc817d1c6e07d4729533981fe0aa299bc3e708b54cd613a867325614cce1f583c4a6631dfc1b15297a52e3ae2997c6ad0d5e0ae435e8c2ca65b2f3c0ce532b8ef24ca63fc878687c301b41f0528181224a040744c3f8d5a1aac1f2c06d07c930ee35586af1876188461f4c379e0e3c6c2f7835f0cbe195c35586af186e3a7a31bc2570c6d4c9e3559326a63b05d4030931ca64f095c3195325814a1422991c42b0a321412990c6ad263f10e4284531d817a0a0495d4c378b6615fc61b49f98d5618743108c3b024227e2774c28f1dd14c6e2198632a633096431953178d5e01ac3558253047600ac356843307c94c5621686ab2627094c319525b9d6a37a475984c124b63ac2988c70301214c3e71b84c11c5d4c3671e841f1c5d0b9635e82e4a59f4b3c72b46378d5618da1e1c2b90026005409483c3043d3bde77b8f0508363c32985c6f901214c2615c8a34a5131ab4355841d08424a22983c6ad0d5610742108edd240e3b6a982c6bd09823242981c0a10c654c063fd87e30c954bfe35686af16ee324416c8be4a5fb13cc5f152fb85720b7a426c6b100c6017c0328e5d1bd23ac4426925b090e14bc759851311fd4be637f8090a5e7476403852f181460284355841b083e3bfc79486378b4a18da974c06501214abe3fb8723032d1d5e2128756a55b1af4171529f8faa1d8a92cc09124b20672947c41d01211c06380821b0e871ecc3a147718fce1dc2938c1f124530734124477f8ed21dfa8f2c6d923c348dc97151d9a53e02428dbc047047a3ade0e681ea9d37024422391e10df139de35686af1d6e039c03480b5028107e603581f89ccb072c9474dfd817a039a6f9c2b9043537c62768dc2995b018c10d4c3d8c461fc2374c6e901211d263fd8748985f491405f816683f31aac35781f898471fec3ad4bcfa5261c9a5e4c7d50e81224636c826124711ff644887fd1be52f0e35686b109fe1424226853096d71e543b486f6967f10a44bac31906e12246723811501a2058409f8e4705561aac4cc813f1c8e0aac3558af510ef03546394737835a0582368c1bb0a6107e60e9824f047504fe0fc86d1027d1b8e16b830c8da31ac497382d7032a0c32311c7df0e6d04fe0fc92e705ae1ac409f830d0dc607e435986231be607d40bf9245250a37c401382811bfa0814127824925d1188e31181f905b24b9c35581ad14022d7406a8d78827f1b4435588770dc607e497386ad0d5e06b40d38975027e37cc56880d517591b4637181f925ce0b5c35886d106151e6600d803d02ce0502368cdf50d621aac158811b17ae39c45d6847b093e12847328bc90da22e423acd27703351ba63ea86fe8dc707e497382d70d620c24085830c8da30eb429846238d561abc3568c2909ae306217fc6e90f3107e60fc82ff1c921ab435786ab11221b4470186230286006c09f86b10dc63b8c60c847b1db21d6461781af02ce14c405491d88eb31aac357849118451b8e35686af0d563aec61491e50dc630bc27784ff1dc91b8e35586af096212bc1598c3d17fe17643ac46238d5a1aac3578c290c464792368c6ad0d561abc61491e5017e4914311c18b0dc63b9217fc6ab03f21abc56f82f5167e0bfc0c482fd04aa1b443118e97041e39fa368c6af03f21aac5b58adf05ea2cfc17f818905fa096412a865f0cae1b440fd8c370b5616d43acc6ad0d561abc61491e505621d6461e42ff8d561abc7238df305fe05845a7c98501aa306259fcde70ffb043c72347598db21fa43ff87fd24761b8e2798c2283f31aac0fc86e303be4adc56846e38dc61abc0fc8759167e062417e82510d561acc1238a2e967f1aac5ec8b3f04a2096472286d1038e4aba59fc6ad0d562f0c5ec86af05fa06449788e528eb31aac0fc8ad10d5607e413082bf0eb21d7c3ff876b0e8e1fa44038b4f167e2f5a5a7c6ab17b2193c32f86b30ce61a4c13a85b50ba2077c2b78bce967f1aac5ec864f0cae1ac435284b117724b945e446e39d761aac0fc8ad10d5607e45bf8bd90c9e197c3598261057e1d643ff87470fd2) (q (ReplayFast.packedGroup 6 0x2d43ccc1790df21bf43fb87e70e461c4c0738281032e396a3c3c1f51c3205bc04886f90fee1c8c0ce81971c6614440a28e37031649d23bdc0b701cd1d8e014835a8dd31ba497f46378c6e3892380c70125fd1d5e75585ef1dad1c7601f80690d5a1abc3cc4701877e389431b8b708dd30efc5b8463785023a5a2f8c1e5238d0f0e02880531c3d052e0a581f90786393496782bb1c96106c18b86e903f237e47248e3f02de0aec725805501221bf43f387130ef61be43fb872304ae198c32b8637039617c41028207054615dc0ce810506ca0dac24b8e508c6f095c72092c3042a164c72a45f18576392c02a825703960814087810304fa385a1e1c5f11d7604541e145f18be20f0c0a58701022a03f438e86371dad1c7612b86630cae0a8c97f92cd26891c0692d83c28df70e9c2d446378ec63b0a2f8c14b078607e408a8eaa8787052c0fc8df90d661aac1e18edd1d5a18dc77485ef0be202c437d805b007e010401e929b048e378c4a446fb9dd20edc3ab45f187863b740a581f91bf217c431bc6ab04ae4b5499e8e6302d60aec76d805501221bec3fc8787062e3b7c99384391dca130499943c38d620c340a581f90d561abc1e18eb105722fc45f68f15267e187478643c382961ac418683c30e3a1ec43fd8067057218dc05881f90c9e1ab432f86b323b6016c1db856d0e022614123808b089e13fa4c2c1cb03e1222607880ce8ff707e435982490d5e4c223f1c1cb03dd1ec605886b1061a07e475c87b107464d2472e86ad02c630dc6f447b183f239743d88eb5083e05d46fc86ad1d5e015404886f90fee1c8c74184fe8f631ab4982473d8826107c78d471d82961ac418681f907864a5c15c86370e3a1cf4356875b812a0264284473d83f21ac4186871d0d5a016c9a786ad095e13fa38eceb30e030ae438043c382961aac12b92d5078518de35686b30d561abc01f803d2536010c6f1840d12fe26141df897a8787052c15d82570d620c340ba81f91bf21aac993809908724c847598637007a4a3c37d86fd0ff21f9c38e873d0ef60f0c31781f9057618dc2bb85930eb60dec02d475b8eb60d9477c863f1e051d6e20d84131df118de358852f0d5e01547578eff1df2399c15c851311110aee21b863682970aec0a586e9822a391a15dc14b1c861ba415d875b1cb2395a3d5c06b23951ba60a58e491c8638fc726806502de014c729928901221be43fb87230dd21d6e058820f042639047608e548dd3394c71f8e4f0337144c0ce414b8336052c08a8eba8297066c76e80611cc605ac0a592e10eb63a6402980910df61fe439e8ee90be202c41db87ab00b63ab400c86e88f57071c2f7821c8eb73ba43abc63b1dcd1ba605886b30d561abc1db8ec100b6007401e824d047117c6774863d1dbd052e74c82bb029513a6020805a857710e435593031571052e358830d1dca13040a5931501621ab43598a53048e084c7608ee68297398c0b5806100a63b9420e80910dfe1f543d886f90fee1eac26086190d621ab43578edf0a5e4d1c2898c251b5213e433e86c110021fec3ad87e302960af41308b3a829717c415d864b02960fac23284e883371ba4356819b1cf2475c941875724dd1d8e35586af0ec539e60cd930f1cf2066c76786630cae13049ab933925fd39e635883090eaf04540cdc6e90cc6195c358830d033639e474e8f0d00a61d5c785818f055238bc97382810c3a2e0a73cc19b1cf2063c331865705521ac418684bd25fd1c0635686ab0d5e2f945f684c10bde3ca20cdc6b1061a1ba40ba86ad03363a7478680530e021d5c7858e871cd2018435686ab1bda058c10d8149014a26744cc85050c4e142c3ac47579cd23c340ba80610d5a1abc3ab86bd012232445f886f902424aba380cf0d0d620c3435586af1d620ae45f6861d17e1066e374819b1cf21c043568e7f0a123aa42158ea69cff1ab473f8e878a1201ac35586af014a10ac11b823d0c7a083c7434e7f8d5a39fc2844e838a16067273fc06b0d561abc0528237047a083c7484e798dd21ac418686ad0d5639e425e8c8d0c3a324273cc6630cae4d747944c37829212f44c847018d5a4c9410dc06b0d661aac357927d046d066e374817500c2096c380819b00ce02a4053842b086a499494b82b9186e4d4c37d87f90e3a1cf410d8011097a04a20cdc6b1061a058c0cd82b9097a4cba61bcc371df1066e3568e931cba37a40298149033613544c847638bde0ae45f647018dd21ac418692fd0ec61c0473c8ea48dd339fc3748e83261d1ba635586e904a64b02741c6b30d561ba403582530d5e08dc11d81cd049a39fc05580a7087204549a193569cff1ba435782530d5601ac11d81cd1cfe3a741078e829cff1aac374825325821acc355806b04a61abc11b823b039a093473f84390152029a73fc6b1061a1ab405480a7085a14bc73f8e9f1cb64d447524e7f8d620c3433186571cfe0aa497f84c1041e3a2a73fc20f020639fa374c6ab0dd24d6605193028ec71d8c75284c126b54bf6358830d1d261d8c75946e98dd24bf4987c1151d854bf675882b90d5a1ac4186931f1e294bee2df84609e2b1ab43578be517e24bf478546e99e2a1ba49ac86ad23ae1304767c1151d9d496e358887b822a0c22374cf15085a05d403086ad0d621aac357830d0dd23a4c72d82b910f62fb45f283c10982) (ReplayFast.packedGroup 6 0x1cce074873303f91b6e07492030db530ee2698508986f090c35d4c2586021aea5f8c511090606645e780e897db11ec06d4bc9a41a07aa5e1c2590c691fbe39887ee957315f4500c31306c927e63078246915b183435d484d804e038a3ffc6f50e52065a3fdc0ad0806022a3fcc31906b11fde3078248863f0c7c18e866a8fdf05dc20b92988fcf096417d42a7875213a214fc29f0cba0a9a3a0c741253e0b7a3f2c01f23dd1f8602f91d88fbf19e496847d580c637ca3e8c4eb10991f2e357920a8ef705b43bd47c9809607aa091c061024501d602f8074843b018c10e412580c20492094c06102510d9e02a836686cb01541b2407180be01c21e3c065078d0d8e02a836286d701541b5436980aa0da2093c061024d07f602981fc81df014407740e980a203a2075c05101d503b602880ec81cf014407343c580ca0f12039c05f00e501de02f8076843f018c10f47c78fde1f923dec7ef0f8d1e763f7879c8eab1fbc3aa47b78fde1ef236bc7e70dad1e8e3f387a28e131f9c38447858fee4c2a367c7f70d9d1dae3fb87848ebf1dac3af474f8ed61d3a39cc76b0e711e0e3db87828f871f7c3e847bf8fbe1f223c0c7df0f011ed63ef87be8c971ffc32547b38ffe1f2a3d3c7ff0f851da63b487b48f4b1da43d347958ed21e523bac7690ee91dbe3ea87a48e531f5439446d38ff21b4a36fc7f90edd192e3f0864a802f1b7c00b46db8db6005a36bc6d7002d1b4e36980168d9f1b3c00b47b1817a0144943479980d648523c6c06b242d1aa633686a88f0f19b48f847658cda47ca3abc0b123a11cf605991e887bb01b41ee408b80ce022a2b7c66f0add0f7e03683de87c701b41f146038d56180a11dc06b047508ce0358232846b01ac11a423780d608da390c06b239108e60358238859f1abc16746a18cda1a82267c6ad099d181e355860689a31ab426844d38d5a134a266c6ad099902260338088810f019c043456d8cde15b22bac66f0ae915c633785708ae719bc2b946058d561812304c6ab0c11180635586008d4719b435146a78cda1a9a352c66d0d490b5635782d485a31abc16842cd8d5e0b3238ec069235d04f6034813c827701a409d414180d2050238dc32123f91c560588ec08e27184435d470f8a9e00b2381c6cd0d751c0630a82468df71cfc3f387130df51bfe30a84068df705d402982811bf91ba60c285088c9f0614283463797921c821e1c7b30ec90aee15d87fc878317543a942bb8d5a1aac15d8c3b0d5604844fc8a00857736e43108db082971da43c641438dde04fe3fb871a81230244761813f01223aea09fc14b03ea024415d817f023e198c32b82a3027e0f040fc86ad0d5e01a40a18027040a095c3ab43c18296047c331865703ea0244151813f0d620c2497f83c105761ab4357806902fe050c05a928500ca1acc1e186370dd2102c8eb933b0dba389215dc0911d76052c048864f0e3a047c331865703ea0a8c09f86b1061201a435686b30d5e4bfc1e0870103f21bec92281410142025410281cb048e022c0b3811105761e1c73046fb8e3a07d432f8657004e02fc1028209023a025c12b805b07721bea327c14b0e3a02440fa86b30dfe025402d870325b2193c08e47038d66102c8ed840c8dff052c38e809103ea01a435686b30d5e49d40a180bf02ce0474054805b0c9f0ed41d78406812304540a5811f0c9e1bfc7138edd1cc601440b6810f00ca380c05b811b1dc602440c58ee50f321c3a048c14b023e389c7318edd00ca1c740b6805100d249d40a281670df202a476f805b23b60e8c1bd873d1db23b6c0488315090a4cc438146ff8d620c340a581f50dfe39a4717810f02363c2438a818b1e1614b4241851118f51c5678481f51c5e381c05b80510e3a39a495e9275028a059c0cb80a90e4e016c3f3871301d2120c5e18f0a8dff193c0a5810f02360aec02881790e2a02840c587990f0e37d47388e75016e120c37f478782f21e1a3ccc41d25e11e1e028806500d21ab435787870282051493c478780a2019401380b5040a09f436e471582960aec0bc80510e3a01a435686af24ea050c0b380b50152016c39e87870f321bfe07487150faa1bfc97447999ce2120c5e18e748e7b104405382570e7a0e8c77b4787829649d40a282bb02f2014437ec06524f10aee03286b1061a052c0fa86fd0f0e106c98682bb1c591bf60fc86ab00aa22b471682bb1c79193e0a581f5023e0f0c3278e271dba398c0b6871d021e019470180b702363b8c37e927503163b94983870f89064a0237ecee31cc6380c74c816d0786197c32b814502ce02a402d86f91dbe476c1db83a31db23b9c76d85af08f615f42428d4a8df301949a9851724f61be2327c14b03ea0f0c331865705521ac4186864f1d3a4af47348e2f0e3a043c1408e070ef6046c3878f090fee2dcc391847b033a3bb428b91db1e0d193e0a581f50cc6195c15486b1061a4bfc08f813f078601941e0811b0f0e05e432780950f620242327c14b03ea198c32b82a90d620c3497f811f027e0f04087811b0e3a0efc327805b06f61bf41db86a105651bf60fa83c300ca1e1c0bc92e90df21bf43fb87e70f1e1c4c3d8818b0ff605143cc80b71c123834707850f088d1fee0bc81f5078601a435686af028239dc05a828101d23a8c2418ea48f6307d41e180690d5a1abc93a8143028a)))) (q (q (ReplayFast.packedGroup 6 0x4e7e06480f4837b06f4229852ea73b058c9cdc167017e490a9ccc2070046029a9cbc7eb0f76155a9cac6af0d754e4e36586baa723191c13c538f866a4e3629b8556a7170ccc2e78556a71317249c487b50ab2190c3238693246e09e29c4c74d0fe209e43228692a70f060c94453858d560a3c12c862ea70719cc348538182c60584022808aa6ff0f4c206486b8a8221aa9bec56f0ada013c446537b8a86088c30153798d6e0f3420553778c3a23c629b88f10be54dd629b87b90f6617ca9b9c61b26e314ec2f9536f8c2a0214124536d868e0d3c016476380361d8a717c06d00d638ba9b5c61304914da686490d10bde436a9b3c1df0ab14d963db87daa6c71a1c9b0c6c90d4521ae2ee856c905321ac06a8828a6bf1104320535d80da01a4268535b89621a929abc44f0a614d4e8d886c0a69f01b40358e0300ce009400c860d269d4d4631a860890871864360480b907e210c272880a90874c9426e8842a69f1034205844f06b14d2e13b874f0fea1a529a4c66f0c261aea9a3c06700d60924122861326194d163da874ca687097c13b533f80ce01a40b2532580ce01a4992533d85b21d4a99dce330c094ce604f809b00da01a428384d0a6674b8c3a787f5265d4cc629b8558a65f17543495325836a058a990c5cd0ab14c56033806b04894c3e00c802303d516262c4866a8dd714dc375530d8032008c0f846eb8b921562142c679050a1a5437587f4a617117c205530980ce01a4983c1af02c5215606a88549ebb05440a38f5ca60b1f1c4015303849e074c10352ff8092022a97ec1d903b619aa978c06325d94ba60e582068387014c0e186cea5cf15fc1b452e1817a49f296fc065083a1e128bad1750a1e145c8465175a2ea144c84552d98cf61b02969c183014d4b460c280a6a59f10dc1bb52cd8852116a961c1cd04654b067c080311f914af696987e8a55f17242af92a9a38a1a4a2aec5370ab94a5e76085f4a52b1b943f8528f8bde0f1a946d28d0dea01ca5f6c03917d94a260358251014d4a1e3068602a50b09541025283816e02f479852818196490a93ec051250149ee2b481f0a4f3013c01652758a9649be345866a8c67026404b8632a4cb185403e8248a4b7071410e523f884615e41b25217814a0264103801d00b548560c380c501e924062178900a41705b494a80eca3fb17d48fcc2d704320b328f9c2f9058e39228f8c2e704d20b32313c4f50c4e1afa8f7c2d9247d47460428166a35f17542e68b509e17188477cc44508c13b9e0dd830e9dbf12c43544ecf8a6a1562494c583124b1e9c3dc49238a6a4aa248cc4b10a59241e36486ba9093187436048239dce208c492866d0d5a212448386ba91b3094417d48499092185446c491385621a92483c6c71df12406190837291e3155c1aec7b70f9d0d4e1a9801f06b9231e056808a915701241fe888d86360d52411c8230fd63c2a411c8ab12321f344118ec31245208e77c88d9104623c2261c4f30985208e45589190f9a3b3c26b890707a6208c1968335118d208e45589190b9224a4339806109ae241c48084950d221fa48d88c230f76018c2ab84e50a66191c41186010582186444691af0d8122ae78587eb0f9a3b7c48991d10cde22ac8f786baa3a324a403280630c1647428f7c6ad1dcd47b6042813302c9478e339854307a613348f18600a3d31b2c29451e38c3213ac35f51db8cca15bc2b6804f063a0d52463c8c7089e48428ecc4eb24753c2e78588f1092a24023a5c75d0e964baa8ebc22905a5474649185f78c3a17da8e5c07d081547262a18600a35f0b5c3568133059e195435d88ab8d9622aa794c1b506153c6e1e984cc9e2b04cc2674f0d8a8e00b2785c9290ce61a52784c7eb0d293c1e33787129dff151c2a2802c9df33b7c4894ef78cb215ca776c06500c617da772c1b3034a029a46ccee511b13b9e48384d711e13b9627188f09dc708a43014edf89ba23c276ec11302c13b6e11482cc9db309841604ecf8c1a184449189191d8701940318eba9d831fb43e74ebb8a6e17e2161c26705b20b0a75cc25105924b7a759c065083e1e12757c0670156029a756c01b03d53aae90d80a700ce058a754c31907320dc270cc1971c3201c2753c04901113a961f083e50636103a751c04b03e1391e0598e469d3f1bc43bc4e9d830a02cc9a54e9380620144745877b1d2338743774e8b82a201c2743c66f03e13a0e2a486009cff4bb41e182de8fc300d43f04e79807a022273bc187018a04ea73ac615081939c6257852a9cd301c470c81989ccf1d9435481be9cc7010c8f14e61806a0fcc03a4e038c16380a72ec13b24e603342664e5b80820ee402d470f8aa21c3a280c4b70a01168621585068b3700a406080c306f2166c2d0866a864b0c94191866a9cb30c7c1aa4e5588560ed422f4e53882e1e12426c18d014d1f26025884d0f91394630686069c9f150c2b64e4985f238fc17d4e478a4206fa720c2b9027e1cec0918011043d048e15c8175024538fe13482d29c7b0bac0534e3783223832719c6350c6638be2a486069c5b145c2234e2786260d8a712c02906e1387e0cc80731c331bc43924e1788722f0a707c43506f1383612c91f89c0f10d41bb4e038a86181a6fec7090de537e618c8df5886a0dc26f9c2610579378e1f980729b7302c48f64db188520dc26a5c5170331) (q (ReplayFast.packedGroup 6 0xf7a4eac49513a9547616982cd031204f2a8dc25f27ad5466041824886bb172c1ae5517884e117aa8ac6870b65544e04c83e4aa2316c434a550f8c8e17e2a86c25d2999542e1f28427081d542605182faaa0f18742798ef4aa0b13c46be55038b92172c67f47b78f9e1edc9c65501a7ca15d2a7fc027005208ec05283e4a9bf028405194dea9fb02c402d54fb823e3b62a7cc027248553de26a8c6ca9eb11142eb8640a9e70d2c9ed54f188a2029aa77c2d70d8553b633686c70d7553ae24c8d48a9d304ac0b154e786520f92a72c43d0c814fa629d867527d1538e194831b0ad953860ed81cd0add537e11d802b07c9514e33a945326e553762de94dba7965256a4a8802a9b312542508cdaa9af174c34854d5869621aaa69c6210b7a46caa68c2a3299f061c062813ca99b4f5c34b54c18bb61504a6054018bb65002a65c7cd29931f6432053cb8cf64f2aa63c5372641531672594c3841e160aa60c6870b5152fe3108ca4a97b18846b854bb8e8e09d2a5cc4990946330a2d8c5b10fd50d7629b835d271d52de16b93f4a96b013c0f845f18ba217c2a59c01f03e1241e336890686bb0d742fc54b18c3635d2a57d2bd0d2952b630e85c91de952ae0e68572a95316cc2d585df06e1529e22784ad0a5152961a58572a94718748d954a1809e103aa4fc34d081d52763a78276a46748cc9725239892a48e29f6d3ed235948e612f80d5247246b2a4dc5f70c3a52663e188050d81525e1a881e90ae552563f686d8a927188496c549186a2103a905c0512415523e1d7811c9d833b042fb548b8b964e3a1d9c3b3291552360e9824f0475522e1cf85aca9130e842d985e2a90f02fc0715485893a127c2488cdca90307340f852238c4a488a739d4810a1e145c73954838ce619e456a4b37893e124459b54819cde144c78e53d18b6e4f428f7c67f23dd51a60c780f4a3c718348f14bf182e22fc2494c5b712514e5e2dc9396a7f719ec9fd53b7862a4eda2cdc4370b35123633b848c9c1b019c706542b8c1e50aa70fc0b91c3d51660198074923306bc48c52e788464b9a745c0311d15130e23484c2a8671aa427f542f83aa5162a02c41328654dee0c5942ea62f062ca0f4e5780625012726c60f26f5392e2db8ece9c8f06443f34e45830a391a3bdc0510ef5390e03086ab0d5a019472692071c96018c72281f91c864c5c72b865f0cae51a2a3fc6ad0d5e050401486ab24e6028c1f281890121472630591c8a757062c9d5524d807a4932390c24f0e4151b6a36947b011551f61f083df00560c9c78a8238a8f7007400f9479846a51de05283dea8eb04cc2685473826651c6267866905a551be03080631db151b604b8099046a00ac1ef546b8872094c05354698afe16cc4115467886a3aa2a32c2c90619518ea3188450c16212aa31c6130c1e246aa30c0d104f5517e0da852e918712b446183371175517613482a0a6430794990545b804e006c0f8545985160822a2bc1cb041151561ee8e02a8a73b0434a54518a86182c2b7544f8cd20a926f2c0411bc90d9e1898366a89b071c0fe544b8096038a4dac4d71369512689691410bde43a2246c49508ca12324dac4e509c626d2a23c6810cee19f46ee54458b9616fc2e98dcea8871a2c2a085a8a8832c1466480d5135150fe2eb85d519f150f62db85cb0b9233f2a1dccf90b7a33d29d5c0cd275538360548e0ca87300f41db924c9cf302a473c41ef839a07baa1bc66b063e50d62a6802c9deb19cc77a86bea8670c541f483c4a8630b4c17e53b58b224ed23ccc1d30f3150be21884c90a0950b6306854f07a21802317c93103ca2512316c62d014a18baa15c229048d50a631086c110061d543de82830c8e160a494c5351d9e188449454278092021a9cbc6750a6a4e5c34953e9a7d21a4aa12c1590111508e91986be9bfb00c46fe415382a60662a10c3e706a9507e264813ca83b05b493e541b83d615caa0cc66d0969505e22f94158a4a1aea978ccad0e864bc2a09c1511c3150463379392a81f11c4335540d82f6502e24380e8a8130fdc1aa54078de201c2a02c15100e5387e018814d01b51c7e384871e828700e40a14dfd82a2387a3c1c0311bf90e4634887830721500e94a8640a80315042b653ff8fe21a5a9fec4f90ed21c629fdc6210b010bfe17f8696a7f348e434953f7a68a157a9fad2bd0db14fce0b6819ca7e34ac49a153ef82664eea9f6c7eb27d748d49a153e98c961fa29f3c77d2516480c94c800b01d1188e3a68623042d1fce2a0856e8f071e0c3f953e58bd617a42a08572a543018495053e38a6a155a2d8d23504f516b62d886590b594f86007836a9bfb05446fe44898c92191424453df8ce61afa9eec3d30c014f6e30a8085081d4f6618b83c4a5c305cc97053d78e921faa6fec0731bfa036a918c46524614f5674f8072a7a71a241569360a7a33b3c9e7d34504e94f362f081f0a797188435f53c9826605829e3c6130ae94f162a085aea787007410253c18bfa17fc2d453bf82de0b7a9dec0cb018205829ddc269059d050e0bb814d0982378c0a193aca7730c4c1bf8362a76f104c1f483c506761dc43c453b5886e0dca9d9c6290a9216a29d8c3fd275f0c6c1ee53ad8172053409253ab898e490a9d4d24104090b960be82e4a74f02ac0ac8086a74b0ca433553a38992477a9d0c04d06b5) (ReplayFast.packedGroup 6 0xd2c1a8865b0cca19a4237802d05a61e64a7085b30bd12cbe04d95ba960710ac1e584068c9318449c394748ac3019c0368093013e4c2a21dd41b0ac257ac21d81ad0c9201a404d809d013e3aaa324c35106960d2430895d92bb6009c78695c52a2613a22b0c4ff28360d2c45584b506a20d24adb85690ac21b345818b2f218644dc1808cf12bf6083c87045618b6a506c1a588ab06a20d24adb95eb2af610ec8fb81ad0ac20c0467895ff0cba19c416682cf0432056c3244cf180d2577a455ccf1290a52e4af846498c9257e427f86110d2a1fc437284dd2b72102c21e95a70c82187454646498876034430884ff28360cb4455840b087a19246e58da71b921874acc84608c931a543f587971aa611fc324934a9aa7351c6b18d532a0e359a455c3bd2b7256bca8787eb0d22165e26b8da68ac30d441a485610b2e57a4aed459784e2480418382e905d60b1c75545618ad215841a8834b04de574c346859703ba0c1c164954100b510ee308941b06920d4499f843b115655ecaf595b72bea0c04166866704de07ac2b748aba9c2576a21dd33f2af657ac27f941b06a20d2c1a495b70ac215a4b008305060205840b395fb025601ec45584032bfe1974346858f0b2a10ecaa295daac03506cabd95eb2beb0d2c25a95f4abff576cafec02708e2574aafdc7992be75764166554583ba08ac0534cf1abe6551467855f989ba57de26a8d5aabeb06b40b09215023955ee30895eb28360d2c1a8834904d247c4af487992af61a2caed85e929c157ce6a38d650936331aaf5c6cd2b6d57a603480232b2d571630887cb02b6493c2054cf199e2124c6c5541bab6e57a436686112836542ca6a95c50d1a1844a8595eb00ce0204ae995daabe3353c24b8cceabdf49442b955ed8ce619e433a8bd4abd7199433484710ae604bc3e555e98c2257a4a0dc02b003e1514a0d55e98c224934a8555e78a76186c2fa55e58862141a597cb2f168613b459c4b2f89e213bc5974ef98c3a19fc77c55e3ab2e05840b2801d0362022a581d5e31696174c58155c585565712af1cb3b16622d245a695071695578630e8ef4abbf0b3c168806b2bb15776034806b05a1576eaec802d025e565aaecc26f04e200b2aebc6790cee2dd2a85d50b0819575606d8f250331574e33786af04de151c335526d80a249b2ae8c61d27bd500ea019382ab9f14ec31291fd25b157362ed86a6ab9706c418655c989e231e2abdc2e72af555262b695490ae9571e30e87eb0fd21f348d885f709724f7aae2d53905ce056418355c389e64f7aae0c6210b7a1902adfc5af0b5656f621b8370ab7702840c8921eab7356a4abc54d58c225352adbc66f0c224e52adacd5309b2341a313c61d0cfe1b643a987eb0fd20b743e691b10bee17cc313853f25e156ce27986beab6318742f986430d8156be55495ad89ba2a22ad5c4b30f0d27b64f684dd09c227324f6cd6309ca27b2ad4d47303b218449c355a5ab4a569e26e84d51ab15696ab28d62aa7f47c4173953eab470c6c1f155a18b92174c67b4749a38e1fac3238748ab3f19149e7559d8b621a5aa82c4ef2a09566e26f84d51a3d566627984ef1b15459e332865b22cd565e16982cf04a208d2acacd2909b2368aa95c6732a55564e33986771b09564633a86771b35459e10085b2871f0e3c1c6838722cd563e33382ccab1b4714348558b81a24d0a2e1c53b0b85562613482f10599561e8d8922aab0b561458984e712b5561626f84e112a9355e6ab84d91a15560e312946d24c64b62ac0cd5d09b23442abfc66d0d5e09a4344866aa4472a345418a61150e488c53f54aba95608d2abecba709aa2ea2abdc2ab28b955e654084d5150555de2348a7eaaeb55d426a84db138d55d66a984e1138955ce13482d4aae34aa49c6556f88d2353aab6d46d24c655824efc4e513bd55ae26b84e31a3d55a626b84e31621559e32e82050b6552ae2a394aaaacb135c26e8da493bf135c26e89de9a4f135c2718d26aac714dc0f28558aac3189433d86beaabf097c784d3011e1155762798d869a3b135c27184dd1a3936a626b84dd1b51556e24a8d8caab3193432885a8aaaf08648f8555584d247c41738689055a1e64150555385e64a222e1c3610b86126caa9497189ba25c2aa9d5530d291e9e3d387e8aaa71fc4aa8c7bf0b014b6e29a867525b5553e12f86830c95553624f8b46aa1f48d43e6950f04ed3c362ba856f06a23c32a75d4eb1abd552e9a2827aa70f0f2c0999473099e199433487cb059e15cc1fe81632a824e1aaa4c6670f95551e34582a4aa8b12542508cd4aa87132c335551baa3646b29ebc25f27ae1a528e6c6af02664732aa0c07b0356058aa9fc79928b954f68fc86c0a8fb173c9c7547b84be09d29d2c327274951e624a849f1b0d51b629d86250be50766a3c947b28da1e64036947d0266058c05280a307aa48042678165243e076432d80f7021606b4a9e51cda39a133aa9ec2a505f554ee3a78278aa7309a417382cea8f3009c0149478936f26dca9c89b309be271aa9cc4e109ce341a4dbc4e309ba13944db5537808e0222a9ac9cf09ce343aa99cc5709ce2632a98c499138554a612f9528aa5f1264681552d892a2cc2a95c677190948de9a192370d2154a60ef8274aa4f11bc09c84ceaa4b07947675523884e0f7aa90c6af04d249d2a8fc321085e))) (q (ReplayFast.packedGroup 6 0x498c5d78bcd2a71498e6bb8d7b2bee14dc09992e5059e0b4433482191e2a13ac93152e5826623ec16b82eb05d2137c687921b014e0f2c2698d4f08c658ac40192e4a4c71874adc92630be9545607b8c74a953370426e8d6ca7ff2dac22353538ed61bba8e2c7b527fd36f63db9612977f135c5df4da98cf2557a5e6c1332bed2a6e34891c526611f1eae580a681ef03dc3e3810d1abe2f346de8da9153536f607b87c7021a2eda6d4c7c7021a03dc5e69555178e36fc6e18b450cfe361e30e825f021a04cc6e1921b1b7e361cb0284650cb6199433482cf05a60b5c175879925121b041e5880128ea4c0421a84390a7616cc6de4bb789ae368a3ebd3530fad2a6e364866d021a185c9ca40f78f8e2aa407b8bcd2aaa14dc3e38aad153628445488bb7145135a66d48d66979b1f1c52a4bb78cfa11a42799620969b02040b34aa780da029a362c133079e581caec40f7826614dc3e3866d021a03dc3649555272a579430b84630cca19a490d95e9059e0b4c16b82eb05d208643cc80a7079651d42758439086a545459286c52c262f346c68b4d2c561f3a07bc1330f8e579407b86650cd257a416782d32b2e1f2c16b82190f320944aa08aa7243e55141e5947509d610e421a9167164a1b145564b258c3a5522553c1332bca19a41698799059e0b5caf4846d0cca196c3e380a32b7652a426883bd155a560c55347c7821a1f1caff87c72c165554364866d021a04ccaf293950cca19a430b95e9059e1f2c169959724360b5c17587992a8a0f2ca3a84eb087210d4a8a941b176e13743618b251ad62eac6b4880304be57c2a0dc4dd1add1f1ea0d96292c46582caaa86c90cda043409995e5272a118c33286692bd20b3c3e582d32b2e0b5c175879909ba185cb16921b1a9a2eb4aa2867d25ca097c1e588030f8e51d429a8439086a54546b8562d82660b4c3cc8219059e0bac16b95970f9657a433686c9272a185c90d9545079651d42759626ac57097c34287c6ac53137454656238eca582cb11810d0266579433482cf05a6086417582d70cda1b249ca81330c2e486c94483cb28ea13ac26e8b292c4f18743625625823e0582b11c4dd1659588612f93052b71587e30e85cd0d7e58769559330ac37079450c46c5ac26498c3624bb78cfa19fc5db561989aa585e26e8a80ab9313bcae456158c3a5266a4c96138a6e17d2a54d3132951584630e85f4abfb0794afe40f78266579432d86692b2e0b4c00e8799290a0764597850711b20264157808b054a03dc0b141d98266076426855e582663c542698b2f2bc948960869224ac1f19a432d86b72c06583615786a4ac171374527560989ba2c92b03c0e101020592b01c1332bd223640d095bb2c05581609984d31e2a0f2c5978506ac071344b00c3ff02c557fe26e84d51aa957f6a3d9345266157ae9e79330aba7137459455798a761a0c30d94f183f6160a07dc0fb01fe0582a48c433274a0f92224c44929e14df60f2825f27a14d861928378a61715b402781eaa41b137450851b5a36a1a52785c43107c13be621383e09d570ef42034b3b877a0cb42034a738e0e1de221dc43b0ecb137426a8b2088772c8c26b8b3a821b10ec0868a730d9256dca4881331df21d947554ef98cba0ac49b0476589660ac43b24a738876043436495b72aaa29cc2da85e10bb657ac9be84eb09be3c2c26e8cc71a223be45cb4f0b9a8232f469c8ba10cfe3c2a8edc04902c9043621d810d292204cc9be8b2f241a4c2c46c86690cba134c03691daa61704cc21d937d241a09a434495972616007435b95d3290a042c3514eab9d56565c3e5801d00560d542b8469ba6da15b2324c4d509ba3572086c6490d3604cc9be810d165e23643349223abca134a34dcd1d0c9357f421d8a7329221a6c32448d985a62364167469bab6e1a6c2ed862d0bc2381c26e9222a92329cca0dc4dd2af1043621d82af02664df421d85e104d21a24a0d86b72ba61a940869490abfb29ccafdc4dd18e557e6013802b08e157d61a785709dbb046476e55f18a7655b43e383bd08c6134a539c43b14aa1b24adb8a729a5f359c2718d2eaa2700acafe51dba3b61adcae986a302321a828edceab2a26476aaa4c61b1b8d4836308954906960d442b0920cabd71b24adb8d1cabb72a0c26b8a9aab630abc35351fd8fb21f5c3e691b10d7e1b1432191fca3f31f643eb87cd236217dc8fc95b0ab8b1374ae255d3965e4e0404c8506ab8b137c58755b59646138c58955a9ab6a56a2adcc61d0cfe1afaadac4dd2b69487e17d921eab6b137c68755a99aca138c69655a788620f7aa0dc2d3059e0944a0d443b887655ee53984dd09be29c2539ca8309c629ca9bec1332b5213428edd37d23b6134aa89d30b2a9209bc138936caa1f095c1025507838a1b5c39f8caca9731adc2ba534b8a8215c2689c4951a25347668e934aa923565c00e948582c20594055808aa8531874320541ba95608d49c3c01d00560d529a5d5b509be1354682530b9d561f2c2b7526f8cde15049374cc79962137c663520d9d5618442b6856f06924834aed5297a52e1a4a8fbc6110102524289bc611003e02041a8950aa1c319fca1450c38c3a1d4a17fc2ff08fd3aae33385472b2d165e26e85969aa719d45ac4b0389ba135c643443b887604cc3248b2f0c22141c04f83cb086a10e458184d30692) (q (ReplayFast.packedGroup 6 0x123c7524b2f84d203dc0998b2f243a0b4c167844b2aa52cbe09982d32b2e2cbc1158d869d4b03dc36386892c191b162058ea5079247ea244c48900ee1b148d68a4f27164fda9abc67326ad4fde26b8aa28d8b123c07b81af01ee1abc09981630d8a10141fd8f0928ea194c28f538b8ce617249abc4772ae14b9697284a1092a298a972ca7f09362982933d4d9199a126c6a6524b988a126c6345071a0e2128424a8cd2a0e3351424d8cc4891301dc838848f01ee1abc92584890d6e1ad4362851f23aa499c3348f148913492c35792e5091219a432a8f0907f30fe435d448981ee50d424446c582662cbc36288d8965f03dc59781a50a554b96247891101ed41c607b86c70d5e53b403b848f123206bc23393572c1e41c2933c0f70d5e04ccb0181630a3e0feca3a5249a7ee09d290fccbd09b233928ccc53727152a9e10c8aa69e1304cc2694aa7877a17e241dc097012a0bea371c5eb0b511a5629b85f28c4f10cc553407780ee03dc34a86cb036a1abc54486270cd2195435d861720e2487a313ca8903b2487a03bc6af01ee1a54365883b0caa1aec134825d0cd214dc0da8077056a185c838862725ca1b8c3398f0890771a540ec80f70d9606d403b82b51b7e189c26b86e28c4f14dc540883b141a288c31392e49b7f03dc513c6cb036a3e8a0ecc1331b7e0762371caa30b921b8ca5146958d2a289c8cc91ad953e135c5444acd89ae138c5cd4a27949e1a54134825d00ee492451384d71599289e26b8537144e172433c8da908e655c2566c537159a172433c91ad2ae21fac2399300a4931a548ccc6550d5e1b1430b91990d7536f626b84e31a451a566de869500ed487e26b8a9ea3fb135c5a146958d2a47e626b8a4e9b7b01dc09982cf05ae36f452d51cd8d1616aa6dec5c92946297a34acc91191a18742e491b327060b5c3f5955f059901de03b86950caa1abc6de86170d7634948ccc0f70d9609a433481331e2a134c27e84fb0a4601b41ef8163243e007c04b808aa0e304ccb0084d29b7b2a2c92486c58cd204cc269806d0d891a5634a80f70cba244c07b8a4f03b61abca7686690266134c1ff93068ecb1eeca6441db89ae294a0ecc0f70d9606d4acb95e302c600744638765061d01de03b86951a4a076c0ec84e31a7d076609982d304320b3c16b81db03b213acb1384e31a85076e6928d771af6353c33e8133059e0b4c16b82192c2901de03b81da88cf04ac59741db9b7a36fc0ed8d7709ae36da0edcdbd1b7e119c83881db2332135c6a7519989e6135c33e85371656187435f880110061f34b1596132aae2eba838cdbf15413e8e173830c88cf119c6bd4dbd99562a2c6de84d7191d36f655f80f702660b3c16982d7043209446c384fd05e651d41de8ebb0f8620144248a8f8cfa19fc5dd44898266473416782d3243a13ec27e928888cf135c6dd407781ee01dc0da8dbf24ce04ac9ab4077951e135c63984d701ee1abca76943518ee14dc26b861d00ee172c6de864108ce29fc33e84f30d7e200440187bb26021e749c6837d091136f630e91fd097247e203bc61d09ae311436383e70a160514256844f294e47640c28509086210e42089199233e12f4838844702b21e447d186f100ed2a3e07b86af29da50d464694ad01ee1abca769435150203dcaa0861d18920cd4a4585cb1b7a1ee410c91b1059a0b5c360867d151d550630e86c7294e47640c28509086a10e42188411089e12b41bd83e70a1646648cf9189062e111c1e293290f2152b607b86af29da50d455152638d0e498aa1ac1332c060b3c9e7c2f105e6361a9abc6c7123212c4284844b0a61499e07b81b50d8e1abca768163080a12c429852638d8e12b4912c5df0d41476636384ad26ad244e36384b1122536fe09982cf05d20bac6c3d5e901ee04cc90e80a7079613eca3a4d259a4a135c26c8d0e9a4b356c2718d24979b499c7254911835e14c23b2c1130a611a5607b86af0c2e53b22f8c44f2699119e233957683b7119cab7410d88a6112c05340f78eca17c408686951222357c27184d71a52368c09980f70cd21b1426940f78be21a540868d5f09ae368c09984e31a52370c07b8dc10f96565c16987992a822f3409982d303b60b3c16b867312220bcc8ec9544979b17c434a810d1abe135c6d18b4509c634a407b8dc11b8619cc6df8bc71b0e4f3a3b2c5f1021a1a5407b8dc128f2357a34ad2250be317c434a87651ac6498cab246278a6e36a42e494ad097e189a3b2c765179a17c4a1a95548ecb28442f8d5ad0eca1a5433495e5179a14dc13495150be24b969728a8c9e13119c78447658eca50d69318694a467567c2ac4aa98a9650d234ad233155248ccae58bcd0d2a5556aaa8d688d2b14dc5e695cb246604cc16782d305ae086434a95f10be319cc2f855f1aab6359a34acaad0ce61a52ae5ca112467135491955bb8b925254ae8555f84321f34b0954af8ce652ba8e2d1c50ab1555633985370be11a5634a87eb0fd21f348d88ebb24760ef4aa4c4eb09a148ceb149617179a04cc16782d709ba5454339923314fd545624c849f14fd4f3e07b86af0266579416782d311b2194c597818309a207640b183ff0e0515769e7855ca3b31a541e587e928ea46c48ec52e59546119c50c8da914652f3607b810d295203dc55584dd1799498e33495e4979b03dc6b295151656) (ReplayFast.packedGroup 6 0x598630c8640acbf01341aa52cb81664b2ab2ec22105a14af695e9382acb701e412656598c061c842d9565780ce01b4206565580d201b426956538cb619740674cf180d201ac04d809d1c9233c2b28c0a90115593e08b8166ac7358e462d84e318d5234e26b84e311a559362ba856f0a8a0d52b25c6670cb20a8ab24c03102de38622d1c5a30cd5591e0da816685f3064417c4cc7998e13742718cb6ac8b1a2c2d7564387c60242b20c54703ce15baa70d4e1047558fe09880df02c958f61369242a95b00b409795de9113037c4445447a88e52b2b1dc18311b1492e92584950942311aab4d56916421364587563989ae136462b558180d201ac16954f9a9f208ca697d5811a5d589e0369626ac6f06441675635949e137452a563389ba58c626f8c56aaab04c4aaa4c2f8d7630bc0b1559d81a25672b17c2d70ea557a62a1856f2bd258b6027856c9bc700d46f1530b8cce073c985562b8312490a756c0271d59379e0b1816700d249a405f8de7009a0244b13c31b0059588e05b80e8ac43094411d52698056009c356924324d2028cacccc3f0121369e19383dc8b63150c2d84d83ab32360c2788da6ac2f0a8408382a8ac2b0954103560f890e4b82b06c3cf080d581e1ed91c8ac0b11bc09896052b4e134ab02c4cd099e0f7c0989200ac0704b42674d698d16579433546498c9235a2b00c2a5019219aaac8d591226157c6533849f14c157a62a186071d6e15baaf2c26b2bc91fee02487fa8b6316c430155e584da00b2af1c42b08b1572e12b8206a36b19cc8da54238ce6508aad6cbef05b22e02acfc4ed1921564689a86bd221d560626e957789be34420d0c12d03420582ab7c2b32271555e0b381650342490aaa2c4eb27ed064e0d08192aa8330749718b2ca92b021420553d78cd20a8299ac1af0a553abe2508bf69b0f2f8416c8b729aa704b42694c8f991e13bc64c47558eaa200a547c0c1018619aa381c673151d16c630785430e0615bc0f3856d009e181c18d85b1086601b433786ab1aa6525435d86cd1b0e150c33786ab0d0e18ac335802d01824ef40658165099e06147574d878b62183c2a186070e0615b42b7804f03ce354c18d9495086601b431a80a1005a04c499a4d53863610cc6c347038c1e091c2d8860f0cde1aac2b48d5328021c0a6a9c5430c1e181c219863503d2079c2d885430c1e181c219806d0142354c1ed802d026211bc99ac507099d354e9b78d1c8b63150c30786070cde1aac35d824703ce07a49b785b10ada0c6c21983dd292a01b401681312a8116c630785430c0e10cc337824726de4f5c0f481e703be18642da85690b6218d443586ab0c1e53b40369545266a354c1ed95569aa7320c6328c53195e110433e8d52aaaf3b9401695570262559603c8162aabf3b94053807927394cd6355860f00da092403c933507b6555eaab80a6a66b0f74193927504ba4cd463384d91921551630786ab29da2bdc036860f049201e4053954507b6555e09684fd005a555623784ceaa8b2be4a5393f68b63183c2a1860708661aac33786bb048e4e2c9b781e903ce53b430c80a10c5655142d854a795da13cc57545b18bd216d40ef85b09aa7555464745b187ba00a49218d530b62529aaaac4f308c116c6aa981af02c203442d855538d261b64ac854ad8cea366a6a9caf71aa64a54a56554580da0f6c016813108de5506267852329b3037c0b04d538d261b646a954ad8a1251c60d794e51ce14f5e9c586ab0cde183c35d94ed0a86181c21981e703d24f5c2b6831b07ba5254a3854a798ca138c63a549580da5252a38c60f049201e42a1860708664e2c35594ed0cde1aec0f381e927ae15b418d83dd00da51c4315924f00b63b9405384fd1ce1522e56182d915ad4f5e03693d707b6522ca4ac46f0059522e1ed843300da150c33786ab28e218ac2c7866b04e63b949de547180da00b409884cf0a461a349de866aa7af10cc2a1866f0d560f74014832704e619ac2c7868ca717150c30782290c064e2c9eb813328e20b4412c81911c914f5e9eb94351a394f5ea1a93d70c1e1aaca768d24a7ef52549ef53d78452150c3078603271619bc303843307ba0c9c18d856d294e4fdca6c825d0ae6077c03683bd049201e4a56822927ae522aa6cc2d3059a04ac3f353d78b6a123c30c93d705a20b5c3a984d729b14f5e2da848f0d2e1fac3d4811f0256135c053862b2bda53642618b1f27ae2e92a6cd4cd1659522e24785b50c3208a4a4580a702560b4c168825d05ae1d4ca6c548b8b6a123c34b87eb246a0964166825d2916138c13a8b20a9b353345a154ad8b6a1864a5682d102560564053862b2bda1a4c3f491b10e2a14ac27593df0911532639d8722a95b096471b8bc31dca14ac2ee845aa94f08a4355826924ea2f0c166548ba99a2c429fbc68f2716183c33786cd27294e2e2a1860f0452180c303806d27ee4e2ca1ac22926dd38f61748e3ca7ef2cbc09994711c6e0b429c5c66f1d4a347290ec12b05a13a9630786ab2725361e9b783dc965f01e412444899a4e56020ecc077091e076424444678c3a11820ecc0f70d9606d429684670a62112c284813303b2058c32a84052729122603b848f09122cbc8d68077091e03dc6c392e5089e06bc29584eb1d4a1254add8a989d4b56ec5464d8780ee12242478b2f1b0e323c26b8a8a9b0f))))) (q (q (q (ReplayFast.packedGroup 6 0x50aa282c5052672029abcbc0cb02755e5653084e512715e4e021805aaf230e2c8bf48e9803a00ac1ac48d389ca139c685481d872e15b240dc81b092a2072466c8d311d21364466578f80ce01ac35b824aaf1b183c717578b8cba199c2d457898cde5e1e30993928ac318442b0834b2cad38fe03580691c7d211e42397871072019c035936aaf0f019c035936b1015211e00c802303e2211a9a8c09f013a01b40359350af0b05240cc57838efe5c3abc0c09f2eff026c283484780ce01ac12285cd108d3c363088f0c8c47188c13c577d8c2215b2a4ed38d2ae21f04322949c93035df44c084dd12f95df627084e5182d5dee014846d2dc7134cb7184ccaef32674a498996aeef31b4270898caeeb56349c6547d8b9e51f2bb9c9cf09ba27babb8c5d12e555dbe27084dd13915db6bb584db09ae25f2bb5c97f09ca30529bbc40f08160cb41de9376abbf577cbb4c2252be5577e01681392bbd5d9e1e584fb09995196a328248aecb1abc3568c28aec7150c014822904e23b8c70182d3086604e41ee576180d601b470156b78b965adabafc3f31d215d7619b938caeb70964301575988662f0a58dcb1b16555d5e35c806b00ce0924405410182020a8a58dc33716355d5605b80eaaea707946b6574d8cf24ac4a3d4aa583ca2a926a7c4791a9d5cf632382749a9f5cf4ba68b1f0cde352433687491a9d5d46337866d0bd55d3e0a8862eae9b19bc6a481e5163d5d2e337804103e207340f686b9249a0922ba4c6d50f3d5d1e3378d5f03ca2c8aba2c1332a715bb61fd80ad2dd93c4e0da852c9ce71bc472b4e6b891e39cc7898e6aae871b543b64f138a22145c78953d5ad360fb49ea574182f2588ab9fc6b503524cfe0c8852c8ff3010c3fc48fb8b923322414c0d10cda4cfc41488faae7b19bc33685d50b9a364ab49c0392d253bf624284831df95876b0e8848ae77183cb9cc5490c055cde0f291e4a9e31a0ca7854e3a9c60f7a94bc53b0c3616f494b5735817e4c5ab99c327098a0f92b98ca8f00595cb633585b324825cb2b97c22505a55cb612a829504095cae0f28748ae53184c2b7547587a651d2b93c43908623a0ab1bc18b2c6d41160b9817720895c960158023003a57cab91c4ef27bd575605b816d2ba9594601e9650ae43011c463571fab320c6c048547da8fa1284ac6571d85b2099c15e55438d5e550c169571b8cf24cbab8cc43926315c5e3088574ae2b16dc310867b08c14b2e035825325954f5e32d93d6a0b7018c030905a96fb32a45f582d916f95c4e0e5829b25095c46242966aae1f05bc988570d84a608eab85c42906ed5c26b8490bd041e4362b84c215042642aa059c529016614b242ac85511095c1e6d89705803e016ab81c37f08f62682b7fc5d52dfd5c0651581e514055bfe2e685c11b9d5bf605e80e8adf702f4092422d8c5608b430156f9a5fa08cab7bc18905923972b7ac431275d5bce27c80b52de312dc09e41f38ad207cab77c68f0bd55bb6213845a9feb05bc7fa56eb872e2cfab74c31708360d92b73c0950146116ab72c3bd09990afe13382beadc7062c09d429185360a441834f5980c601847ac532d82da4cb407356e1a49e14c2b6fd0cf05024432b6ec7750ded5b6e02081f103d65b66309856cadaf183ca7656d581620edc22f924d08ae109c20656d38d8e14c2b68c5410bb615ba127c1d3049e0812b67c42f06420de2716c3831c595b3618d95a6ad1b182cb46428780a2014c14356cb87a6134ab64c257041548ce26784d308620c6c71e95de8e931d2432192328e931d2434941f3809e07cab63c20103d55b1633a86250d7d5b0e33284cf09a60ca4ad35305a60a1b0ab60c43107b95afe27c812524fe1ebab5ec6210b7a4cf2b5dc6ab0c1a241ab5cc61d0eca4cc2b5bc44106664d9632093650aad39fe0be84171cfd069e0d396b585de0c1ab59c7bf10095ac61ed84ccaceb16f436c4eed855606b41834741895e4cd22fac61d0ce614ec36c875327ee1fac3f8817d0f9a1efc3728eed26e617d42c085832b82107402a831703f64c440e4814b27d212fc1f583c483930adc0e4874119591f0e29b87b50f8659d42ac562f8c3a58bc18654cba99617cab57c04f2c4d5ab636384ad0d415aae117822101ed38560bf806901663852b54c17f02755a9e354845ea6c350bc1bc936100560a4c10456a582f6120cb1156a388424ee2b50c415090a4ee2b4fc7110e0e0372b4ec06b049e029ab4dc41b062e0d8ab4cc3971bf15a5e05c816b02495a560629316ad270c4c1bf969188f60cea748ce571d221deaaf1c3b501621464af153138bfa4c4ab47c0ad084e0fec044801f07b95a362a18602ad1707942ae568983ca4f42b43c5491dc55a160998669059d5a0e0998edcad0304cc167567f8bfa0f7ab3ec0d5268559ee13082beacf3098432556778f761f347679675ac26077c10c8246ace714d440088030f761ef4a624ee38c1e3b8aabac5a52b9524a633d89289ceb021473a545f8d96517a4efc9df2ae9525e30a94969c1b0644706537f8c1a4dfa48cc6c7123159063099640a4d31abc93456718d121b1c157935a9e0b1ab43558f05051e481c04846dd80a21b72b37c16f1cfd4f9e02893e6acdb11ec19f566b82da588ab34c06125c1599e020922caccb013472c4bad8a960dc25d0cba109c62eb2b31c0d525d5) (ReplayFast.packedGroup 6 0xf34797c60d1d052ae604b82049203072c93c46f98932127c634421186f61c6a0cdc51923cd00469208206801b00447a5821103363d340088f4b108e003412b86f9014e10b4bdd46f980225f4c7a5419baf8600460088f452f723cbc55c8f4d1e663d041d48591276a2404015819b1e8655d47a48f370df25f02799d7b91e5e00447a297c71e665f0447bc41502da0e0c24288f7001e5e8255cc0112f9123de1c18f3a8b330ea42cc921706ed004600883b701625c1a008c5b511ee3d341db97b91e5e5f1c79980111e9210940b68f411b72121c00e804327ce3cfcbdb83131e6e0dac2bb8ab92fb53cee0b6848506e5280620a837d14013ce62a1857291ef02c47a5842d001a3ce447b8f369e73095c2c993989e6b13242844f3184fa1b726f0c6bd12092fc6210960e8b3f032c066859e957309f410445a7896e14222cfc59f0b4e19aa077c0ef240a5a6a14dc26d018a0a6c16745a38b3a168a3b4c06302de496237cd7c71e66120c029806502e2105c28b800d0df24c44970927d028a1da4b798f3091ef083c1098f350e2a3d2a398d3ab2e590046be080b1085600340088f4b108e029c79c82570423084c79b4011a49e1c54058842b00223d040068f3f06260dfc1088f4300da029c79d97c71e663cd40818f2f02da12141b984231e9a095c1078f3686e74f9c1b1421180223d0479f837f2f8e3ccc032841b1e76040c797816d2fc900466fa801f00223d2c6dc819baf8e3ccc1908f4300ca0c6479f8323005200346f08f45081223dc20997bf1e8e145c1c48447116a1e443c793290f0a5f44a02816d02d63cf425b8f2f1e62381c07a95212c550046bdd8df501625c12006c00d06f608447a280951e76046c7a3979307123cfa006c2111e8a00342098f4315723d040088f47031b0e9c38d401186e63cdc1088f45001a105c7a481911e7a063c7978281030a3ccc0c592830a2e4cb2006c2111e8a05a498e8f33001a3cf40c6818903223cbc9418f490a265efc7a3848317e203a438c87a509ca1292006c2111e8a4b9c006931d1e660dcc79b805302d24be439480111e5e063c0cd8f4880230dcc79b8053001a05a494c8731050207f400886dc801b2ae47a083731e6e028c03280611e863cc419081870312062c7978f3d1e9200342418371074e3d1a98ec3731e6e05a40c0817f0306502c79752e78aee2ae47a082111e8a5f1c799931d073a0e9c79f8f470a2e4b9c55c8f412d9e08447a283731e6e014c0b488f71d354c7655c8f4101460dda973c0652fbd2ae698e8f2f1572041497357dd86fa389a973c2111e8a4c7479781811e66063c7a485131e8e14ac1c1848119a92ae61088f45082a4c7479781871e6201840b483731e6e014c94c928b031e3d2405180a106f62ae47a3848106d24b9c2bb86351e99502e79e8f3125060a04bee4ab986f60ee41d78f4b15723cfa98ed7c104223d1420a83731e6e1214a058f3302fe060c798931d1e79502e24282111e8a0e0c20a851728161c643ca87a5088e138c252421186e63cdc04a97c71e665fac7a582111e763cd408d84e902063d1c1d197ed1e5e3d043be920328170dcc79b97ab28165f9abf6d7eb1e960dcc79b837b076a0e8c1d68f471e823cfc2be8367090212147a4818f1e5d5fae1b98f370e2a083c79a57e9a5fa08eabf3c2811e795f7eb678f42a81705a40c6818903223cbc941940b1e913ce6be18f4c86e70dccbdc8f2e86e75f7c1b947338e321dfc1b4437381420814015801d0416025402d8f3906e616941d18f4b0e663d3279cc0a1040a072c79a820b1e72164cbf34f399e820284102801d012a016c1bd824f1e72018c0b48f4d08463cec08d8f472fcb1214bd057dfafca5fa42c985991e9a3d0413e97c72fbe3ccabf4c2011e96085479a804103e21504b6d924f2f755f9604a80a125d2081c1058f35003a00ac13e805b2fca5f9e10a8f4aafcb5f1c79983b91cc60dcc1db8f471e7e3d047a297ab240a5a82bf1d20501d95f862438368afbf05a421197db090e3d240c58f3125065f7603086dcafb74f9c9058063001e3ce41b5857726055f660c680f4af9f05e4be7527b839649eabebc2990cd60c7c0648470afab104c18a83c6a5770c5c1b247338c723d12006c17900a20a04006929925761cc400881fc801b002c0068732afa702c4bdd43738752166490b8372afa305bc3c257cf80c64a62be6c32123a549e618f9278af97025c04c86348a031404a0257c98c7a3d12be3c1151e755cce2189732af8b0e74bc957c38c763d2abe0cf472f7f046c79d57bd8992481abddc63f1e895ee60818f3aaf6f15fc189842306d51d2e3a5967a8b13163c2c457b580f2059abd9cb7b05b22fa2bd8ca1d146a0b6452f4fdfab5a32ba5bccb7905b22f9a740cabf155a127c54648f791ee3f7c1f78f4491ef0fcc1f48f42904b209447b80d510cd386e7448e1b1d023bf46fb57af862648fabd6c66f13095eae0b6848501d95e9605b86dcae8f018c36e4efd890a353a6e0c66d1b823bf4248849916553bf66e0866d2f4a5d1a6e0c66f0cda3bf4ba3849503ca370277ec66f0cda124424c97529c6b12142408e349c57120c6a74e059c563bec7028efd1a9d5ea621b8378af4f125466b57a5892a2d2abd1c66d05663b42bd0d27d27ce5e7e0098362af3b12c4350579b85a60624166579983be)) (q (ReplayFast.packedGroup 6 0x2362c30c09f07b213442698e370cca1822c2fc4fb09a1244635b89109bbf603c6ef4f6f80c6017c7b7532ba7b24cacb4d585d84525a32c2dc48109064072c2cc18b086249140148c3eb0af197433385aab0ab102ca138406b0a7135c4f2585183ca1734924584f88664ebac26c3d31e5d612ebe985b2b093089c2a881dcb08f2bb44a8812115ad61160c59272991f323c65758438cf24fe2c20c34b1c9d5b5692796d4b07f02bc274583d8cea1714349583b8bba1fcac1cd0bb041e4352c1bc34b1e7160d6159811cb06710cc1ee58319cf20912c17cadb09422b62c14c0ff0a594f9e3158e828d37590434d481d87422072571d8290e4d2b069f38255289d258e560896301aa2d9a4c3cae3130e035460e5827b04e25dac16c0b7265960ae79e9138b0534a4cb7e5827933a0b644b2582595ae4b5c5615005a02e40142aa9010b04717243a4582193a213846b3495b89ba256ac0fc63f0c764282bfcc6672ff16076887863d2229606e130977783ca57aa4c9d77709ca13744c957d98cce09b434d4b4f969e0a124fbcd6f09ca27dabd9d7b31945031e06397d8977b19e43398bbcb02b360c6dd578582d65e12956c17d2559602e33d980a96935fdc5a457e188425f82bbdc3cf2ef55cde2e89736ac0b009cb024de78d5e379a0ecc55303b101de2a98076a7b3106c9ec57d587d25f52789c6cb1e2555d622a95748d4f0abc35357b98d565ee2beec4152fb908b62a6822cadaf1aacb6b531388664c4ab51c4812d455a5e0a39696834f0aac0d34cf1804a33c2a23c68f288d5d9635597649c9f182c7274f5980be3d6292fc18724bd5226a4485eaac0309b4b00560580365812678c01919e1511e3399446837b1b2c0de53fda7fa588a59fc71b167e102a9d6d3ad0e3e387aa12c0ab284948b6025922cadfb05ccb7e4f319e620822b15c5310d6e101aa7cc2c9012a025cb1594f9017e5ed2c09c1892511574e26491faa89f196ca2755198c22113ca69c34b080d2d761db83b127b52d6e38a912e96ab09541054b49b03203da59ac2d929a52ca630a82cb2a325762584c1cd2e192bd634394c1278a1fcc12b82f6850b0a14ae98b48922708040ee4285b026257c5ad828516aa1a1c4898af48f3b06bc25896d288c30ab4794428596ba06bc4af8b5b050a13ac9e588030f3a118421e96d3091e12b45948b3524622c22230c28509d62d7433d86210b821182c08c6212ce64f2ab12d67101e92c661de8adf889e101a4afcb5d0baa257a568c0d12c49257e14284eb27ea0b5c57a86cb061a06d4c0948678c421d4a142c2850d962bd2142cb3515ea257c5688b5d30222c64c0a81bd037614bc29685f10896123c2588b0916b60c3433e94d70fd246c43f887810ba6219c16b8e3d0d862b7c1338285090e0e4a4afd8111632219c57a81bb055614bc594981b1e52257ac0dc2ef05da0432c0cc6152729605e29a94f0b02b10f429781af30272ca44afc4e512bd60462718b28ab57177cad557fd8bb64f4a9a2c559268a5ff2c07c61d0c4237626efcddd0c36377ac06c611079e0d24206580b8a7618942c1580998ee03544ce5807826652123b2c61d0eca4e32c02c6070c02094c31a47d78fae1902923c063248d600e0268358aaf31704abc580184620772bffc66d0d924e52bfec26104f1565e0999596aa97552c72557fb83ca552c99057f985460a9412a8010afef18349ca57f589c224f279cc60b1e715fce1339300adbb00d419d96dd00e5210e29986431086180abf8cf4d2fdf1994b65568b80aa5a2abf6c5cb0b923402bf5c50902660bf2bf3c16d033149261309248846b150c7a686111e724dfc0e68047047a08d2bf2c5932d915f7e1a597168b7316e433a92b2afb704ec0a0818b09993cfe20f8f3eafa70c941b857d195f60cdc57e52aba5564e32be4c6cb27295f1e30e9612af8712943cf87a30daa1c9c1b1808f03315d26210851109020d8cba484a4af830b6462a57bf884e0f7227cc41d0a2213e2792cd4b1e4a2fb2022c163008a0582bddc04b008e059237dc1c70df61f52a8ec2292ec64e2ca8e57b98c1e241abdbc56d1c9e1514a8557af817e04f2bb9c04501113bd62d985af0c3216d477a57278c0e092c21993b0a88b360c6e54f3da88a3cf2b83c4fd2c054f7630693dcae0b00ac119823904a650b2b79c5511e995a2ebd786e188461b82946c03502924a34092563d9dfe15c2b07c4430c814e463dd923527221562afbc3372d151a9e25986890d4d30f62ea932f187a085aafac5410bba57d22add3450ab555d60dc8e70a9cb10f429549a589ca2692a4ac42707f60f82968c06d08624b42a29c6b7061150f6227840ea877367c6cd94531b41502e134963ca7cf196c33482a2a733572c301458786c2161a794c6cb1e514d9630a845aa63b1aacb8c828ea5cf16dc29a9364a5c3184c2b952d389c63022947c61d29c94a0e305823126da393a31bd71d25ae087431b8124a4b30cb41de8e74a483037c8e84b9d973a138c5d452178c1a196cb658f1b025a5c9c28351e78c1e08a43034f4d87a6394211ac087012e02b490882349acb5dcc27284e11ac9165e2cb95f71ac93d2e05680869e931854a4a4f478cce19641504f45882e05f43c24f4384b24b4a7a0c3fd2b453cfe18a928e9e7b50f4a1d4f3b8c5a18d421986069e6f019c04094ac9e67) (q (ReplayFast.packedGroup 6 0x5074210841b2342465418d95d286b7407c8a4915b21da455c0b6842300c6121493e429ba05e402c80f903f00aa48fc031816f0dc103260108847039601041ad4021a49e0a6c01080c920790d6e06298888193493c08191328187051c0188e18804301040e581f1068e072c1ad95cb0aee3e3c1bd839d01860a6c3f18415019201a4033809f264e00847d490371ff23d4495d8031029a501c3bc40218082008412b82f70396572c2bb97ad2e26040c14c85a308e212dc896806700ba01a420a805525761de4945932925324f641f68f8502ea3d7a064c56b068e0d6c12b82f70396572c2ce8f8f073a0a6c3f180412f5a5f649b68e3b2e2603240488d689c770d1cae5859d0aee095c20a805506f638ec81b987122f6019495d8ff925164a640b4931f20890d6e14d804103963f041ad8207013a07c49b680f10c7a41227e0cf8f06f60e7414d87e31f8218f48a04fc1a8ae15dc373841500aa04540819001206e4094032978325753e3e0e580411e323e3c1278205014a07c4790c31b1e413e3e18d81cb00820d6c9818207014a07c4790c34b2d1a0f7a78cc31b0082072cb13806d2f5a095c21982f7264e5794b3f834b31013c0e8cb8433187d1f8e8198103224d0a6e06183af073a493c1bd81cb1f1e0a6c12782050dce515c12b87e32132045489347e38aee01443f184151e063c64242836925163c847e097cf1f993c86ba09087022a444a78cd0a3022a44e2781c4150e324a4c3bf8f03090a0da23f1cfe5233a45648d184852e82108c399429b81860ebc1ce924f06f60104bd681cb04fa1f8c7f2919d23063c64242975503e21c641a3856b06961dfcb4d919300da589cbec829b2cfe510cb469477040d1f8e13e83af073a0dec0e580410fc64c0c10396152b96027405281f1068e0d2cb46936d07be02d4790918f21ea453c20c8fad82f25d1a790cf2101d6039c242817922bd3c8620a80510e324a4c3bf8f03090a5a6c87e97cf22a93c0e02891052f9e457a3f1cf8f075e0dec2bb82031e06105479087190efe1f8cbf08369090a428c8d280af25a13c861ad859d04fa030c1d780412f5a072c3d881f11f5a5d542428f2122f641ba7d6ce1322f63eb2781c35b0b3a080c2bb827d1f1e030c1d7839d06f60104bd681cb1e0642648c38fdb015e04540f883470ad60d2c880917b20ce465c0b987b10e321dfc8c5519780da10cc1ee97d930e1462e05b93f2a2f70d1c034936d019a35a2880c34b068e3c0c34580e500d64f04bec936d1ad245ec15180cd082638dc83390452316120c260850f27f93e3e06183af073a0dec02097ad02da4404c46827d232e07e4981857706b61674c3f877b0e324a4c3bf87272e66461c6a5814502a23e3c11e929cae6715dc03584150fc65f841b4831b0bfa12146b49733234961fe7f48fdb082a5eac2428732a32f0dec927839d075e4404c46919725d20d6c2bb827d02da065407280c3008262041a3834b310602dc3bd87190efe4fccc4584330d5a0f729f9c7e321ea45ec20997468fc71054c49435b8d160e74020944330fe16a43f186150a960d6a8cbd24f073a0ebc880988d04fa05b40ca80e501860104052825704aa5c7cc41988b27e602dc8cb9187220a106cba3588d8396093c102825727e618f48d453f382da014428b88f721ea463c031841924ef49dc9f9510182da030c1d7839d249e072c7f2919d230602dc242988d049e0814880825700c649f421191a2b11b493c1bd839d23060ebc8ce848501863f94b8887190efe5a6c8c98f19032a0394020988b8396589c136831b2f5a07c408e856506960a4c14d967f0cd65a3423795a28187493c061810f2265030ec4880bf016a622cc47816d311a09f41d7839d06f6072c02080e725261c9c061918720ce145c6a59785028a3e3c054977320b70d2c0f840c3816a05b413e80e70e321dfc05f826d0082072c20a905b0aee0da42428f210185416e981905b1e6162460e596af311e623413e988b075e0e74927837b00826224034809d25d215dcc4891832326106cc4a589180ba01a4087988f311a09f4c4583af073a62448935895b1261df490197ab0f6241bac49c369257612148cb589182da105447b86dd017a41ba061c0c324de07c2c47c0f9021e405ac46c109075e0e7492781cb03be07dc10286e728ae03e412b810f060e56acc4690490c7a40f2c46d127311a121489c588d9906575c61e588b8212043c83f5889a6da07c2c3fd87f3101621e02081f0b10b121407758839fd23f9447b8fdab10301044c2587fa8860e7443558418bc26102c3ec531030a14a2c3dc54330f34f9cc02531da63a024294bc675252d61de8f384331dc561d602381f0838f071c10e504b813202542834ffd890e4ff27fac60f0aa2089c3014ff19fe205cc0b6817920953fc67f8816b02ea3ff27f8cff51fe161ce11487f6b0e300b4103820508de49bab3fc4332b964ebc23785a2a78310ccb3f429b80da093c981868b2bca4f04a4683e3053604e4a35c46f019d3a7ebee8e619d3e3982698c06b28d5342e24196fc997732ec68583351a6161be04a80a308bd5576aae8dc2b0db0fa42f951e1a3c21a42c35c4a1093e299a55ccab900b55cc601f9730b0d3139c27189a0aa6b037c0af49bfaa6a139427189beb0cf2ce424a8b2cb057179cc1558658c76467ac31c2f52bb2) (ReplayFast.packedGroup 6 0x2dc20b8fac8ed319dc5de473988260fb42238b6b00e91cd6031805f00ca3dc2395c67718791b9e18982908dc301845f8448b8396010493081f888d311a42428483230218f48c6446988d2121c8cd863d234d11a68bf863d23110d6e1ad84870906452a1add14d090a4572149c4851d3d085e01081cb042e0a4c09181cb0082515c10380f103e2027477f96da8527085c01081cb0526515cb0a835b021e0a6a1adc2170526515c35381cb2b965854010804103be07dc0f88e4f05360aac08d835b0c7640ac7d4846918e2329c23d85d5208111a6234861b195511a633a8c3c86b7410c81690491f5611ec63885c518e90b8e6ef944718790a6eb2596da8527085c0fc429180aa108c948421783963074a2b821705260a44ae583b70dc1085e10b81cb183a081c14d850b053b029405085068537072c0208c1d05224f3410b80591cb60edc01081cb2b96585410380a12606515c14d82ab1dda47c418382a302125e5c1ad86e71702143c61d429b9bca178cb4686f91bbe320c65784f1208d0a4610b81cb183a081c05280a1013a572c981945700b2396c2da80412f5a03f414e8299052203c40f88eff0bc25a344c285090536511c37c86910fd246c43cd848b05c611942348c6a8917321463f8c790c425c8a171c48b2b92567a14dc50b1bbe31d46418c8f0922469a10bc1cb183a081c05280a1013a572c9819457076e16d402097ad03e21784b468563042e03f414e8299052226142848e71192a326464b85f51935085e60e94570082072c14d81f10bc2154c13e95cb2c2a016472d8599076e16d4010837b03be07dc7048195023a0aac10b901f1c761da210bc16f033a085c39587350e720f0c91a87f5277e0b8c97186d915ed38ee3b98729033a18f40b790269c1330740e595cb076e1b8408a8fff0c7a400a370c6e120290cfe23d8039067d1da67d2901d2042406c01c83132cd90a6e0e58c1d28ae09f4ae59615260616641db810901f2043c8098ffb00aa0a6c81f900b203e108c3b4429b882a015414d816f033a1cac39183c30f0a0b8c03188230c4240326f2d039187718f48214c1d808203224c2c6ad13092e0681f90391fee40a48058fa70d7a11ec15c8c1c930b19ac144c46f05111f8e0d781608dcf40ec31e90468dc318f480c435ba03e0a6e31e9026851311b401642058c7a44ea0fcc0210396048e02081f10a825b6a064c1cb24c1030e30a943c80430ec401088470082072c06480c328ae585435396ff068e4db4af28123022a0424151863f0511048e0e583b10042211c06194570d4e493cae596ff26da02d40209615040e02949818f2104fa03241d7839d06f6048c7f8863f303e61940fc8205062e621414d42058c7646520fcc63b2309048e05f86e081870ec4010863f03960ec4010884731024db41a581f91cf2037c02083af019208140f5823d04060d6c0618e65023a060c0d68e488187072c1d88021108e62049b6820500820d1caf2834b03f239e406f80c906b6030c0a2924f0d160e7416a81eb047a02d4101856b1e0609f42bb837b054604547f880e70e221c6493f877f02465ba484986e71fad048e8359153024643e20fcc04103960ec40108847040a62041a395e503d6080c2b5834b0d4e09240fc98710baa3492399c9b51365030e064924f01863e9a16ac1cb288607c2102c1cb310e0e740e583b1040a095c01088470aca4db42d4863f05a9168e20a8419082645f216ac0c907620a2408787e285130ec41ad965281930ec40108847075e0e740e5804103ee039407e9713020603242d18733049e0814a2b830704ae5e2c16a828913091e2e61d8e7085131594b4685a90ce217545f78b81195632bc13395ad10921d54144473383e203c49b645a38f0e1a9ca2b40c383960ec4068835b0b461ccc927804120b63fdc80f8ff11ffe030c05c81472ca208f40cb900b0e4a49fc0914733a49e03f408a90148b47493cb8985a28dcf0e741ad83af249e06547f886e70f163d746f28733032d3796927835b032a030a3c5c04106b606540e5905b02c239e2399c1951fe21c9c39992931c76588a399c0b70e4e1c94949927f0ef65c4413e9065049e048c87946e7832a3fc48ab903920da02dc0a381970e4e1c94949927f0ef6048c13e824f21fd030e7fb8f4f1ffe05ac06145a39cca40521adc37b249e00841ad80c91f4e0e747eb83af1fc612142d18e0900825eb40e58733049e08143738fbf04ae3f2c0318fe702f2108cbd0473383e215948bd45a38396515cb0a95cb04fa3f2c7f381790af2108c39980ec86b7072c0108847008207c49b680cb019a15941ad8de501920ebc1ce924f06f65eb42d181150fc609f43c59303040e572c0528f21202a44bc89084852eaa1c643bf969b225538ee80f848522911e2e1a594250d1645ec3c582a28fc7072c010924f040a095c31d91348b47072c736811d0cd60a4c1028257303d0d6e6f281950192008442383af0082168c1ad82d70dc35eb40e581f1023a15942b5834b2fb24db414980cd0cd61aac35695a301210d6e2d1827d032a03241d7839d249e0dec1ad8f190dc2407c8a4915722a602dc0b698848dc33994a47435ba49e008442383af073a072cc40944326da4c0cb0a80b506b5168e0648021075e0e7492781cb049e0814a2b82572e7618ec81f9103233e461405b8063090a)))) (q (q (ReplayFast.packedGroup 6 0x18f47ee810f2251003600680ef021e044489140ef801a003c92680ef1f1a046c7bc40ef81de00341718041001e016c04b92e90126072c55c82d50b1a1a2c13e983f2f5a017c2348fb1213602dc20c86dd02f205ec84187b1212d11a6077800d05c60144020800f249a072c55c805b012e4ba416a927b04fa05b40648fdd1fa210641f987e0819305b402f80b71d221b7420c80c881df00341718041001e016c0e58ab904fa02c4c1f924d1f1645fc84981111d263f5a006c2e30082003c92681cb1572016c04b92e905aa49ec13e80b1307e003423480ef023642747cd8e931fc503be020800f00b6025c97481cb15720b5492680b124f600347be8041001e016c04b92e90126072c55c82d52f5a60fc058827d0d16163493d82e3001a11a402f80ef1f66428405b84230dba05ec19587b1213d03be02f800f307e072c0208ab904fa016c058924d0ef6108c077477b82da1b7405b8fc688d3043c0888b5a801b0b8c020800f00b6025c97481cb157215dcc1f924d08d21e2c500877d2406003408781111efd003613e800d0ef618f47b2478b88d2003c9268f8702363dda234c1cb001e010455c983f00b6025c974857705c6105404982d50b1a1a2c13e97ad00be0dcc234811102361e2c7d780b70dba05e40bd9081211a1ec614a89850eb51e2e20a816d0dba02dc7e14469882a09f4845816d0dba02dc7e9810f22390dce7308a0085c70104007805b012e4ba40e58ab905aa0b8c1b98577016249340f885530ad211a481f8f53205a0fcc01a837d06262804ba1833c88d30104007805b012e4ba40e58ab905aa11a408d8373016218f480a446986e60104007805b016237921b9c103020a44ec31e8b5a85c70b8c818811b20250b8e007983f249a5c4c07c81051fb23e348a5909502a2592210bc48f012609a44c281f991561d6c29540efa33e42847cf81111d263f9a073c48f0082003c02d809725d216340e58ab90d1602c404c8095012660fcbd6829903e226142ed85090a5622aa010c17b090e5f8cbf0400f83f2072c020800f24c24c0a007c1f90082072c93081f90b32085c010817b076e039c087837b03960104a2b82072b9609f404e82e306e6105c007841702f603bc31e906886e744d4890842502f6003e243800e85c70b8c0ad81eb26d607c2007d7a1001e0dca195c16d02f24212171c0bf0fca00b2094c05f00ca3d6a077c06124d9039626284311b4d03268b683f31f2102d684883f31ec900860fc83b701ce043c0e5804101de02d401080c92b9644d205ac1f90082072c9309456804303bc0fc8599076e039c08782e30212085c07280210082072c0649303040e5854ae5809d01420294560913b04fa043c05a8129017e0cac26490a711ee4632195d40b05370b34921412981ca3fc4094829b082a44a214dc0510dba4a6405e929320d25eac827412980c6018482e40b5821e0394b25827d0656168c01680b5017e3fc43c586dd0a0e04a2077c1f90082072c93080ee8253018c030905881df0b8c073810f28ae085c07281f90b32072c1038ac1014a028404e827d2c2a4c0c1db810900420dec02080ef053614ac28484b709923fc431e812920da4194831848508460c4c1b9412980a2018405e87b10e224a4c93f812908d243cc15c914888d3108c94c429b8a0e18f489840ef821e0394b25810904fa18641bd832b005a02d405f8ff10f16141c234863d230203bc8c841f981ce043c10b80e50042072c0fc94572c2a0a6a245c67d19050b8e08880e681d746141b3917281cf085c07280210396122ca2b82072c2a025c0738e5b02360a6a073c48b0082072c0f880eb0bc2039cae593032d1a0b8a075c0e70396122cae5930328ae01040f8968d03be07dc07542e383be2e02075c6a705c5039e5b581cb0916572c98194570082081c0f8968d0aa6029413e9615042e00841bd80eb076e166459891851fba454487b916d016e11ec01c81791f5a039c2d187110dbe0cfc1a1831107ce0f7a598c485177a2cc48a390f122e605e403184152f412ef6baa80ed02f23f3a598c3130e221c6436f877f067e5a847f340eb96d62cc40e5848b2b964c0ca2b8041040e07c4b468553014a027413e9615042e0394010837b2f5a1a9c14d8115285e5b6c332865f1dfe4d8405a80cf01d63f748b6909b08f62fc463a40eb890a03ac38887190dbe1dfcb4d8bbd2122320c5f8c6f926592ef618996a3067e3f847f684c929cd2dae0e5848b2b964c0ca2b8041040e07c4b4680a50142027413e9615042e039401097ad03be2dac353829b022a5b6c32f8eff26c202d45c09161220e4624852817900c63cc499684210a16141c8d34b8183ee0b8a5b5c1cb0916085c1db859916d6572cb0a9303233e45847f59107231210540bc8bbc96d758549818b6b1702108c0bc863d1fc643fc5dec0b700c63cc25c0c63d22ad2dae31e917e9663072c24595cb2606515c020820703e25a3405280a104fa585410b80e50042077c1558eed23e207ac183829b28a6045c0dd85b5076e16642f082491cf2141c1f38407077a2dac5c09135166244247f69163231a018c05b8179090a105493e4b318906143c5988d8b183e47946c64b818c7a44c40bd848301da1c4438b86df07864ab47e591432d2645225b5cb6b0c7a45fc8ab919b0d7a121ca1d4b6ba33e45847f59107234e) (q (ReplayFast.packedGroup 6 0x4cf430c8cb509ae5af44248ce319ca15249434fd789ae33a27e9ce931991284650893f49f9b26947e689a09fa35fb467d4fcf8d261b6433c8b9497172e1c26b8b8a9f4b3e944d04fcd89ca136c6624fcb8c5218ac0534fc196de5f045ee4fbf8c524ecc2178e8284734bf411c4fb3a99e0aa23d9c7b90f66584a7d8c96709b62e2a5fcc97909b62fe24d3c9a709ce138465b4faf9886110c62549a7934e137c4cf4fad8e1e18227bdc5352ff53dde7d68f7b07da0fa47bb4f7ba2320fcc7bd4fad9efa44ac1f7911a9f573e44a3d4a6794ce13545324f319e6230027d4cb0b25b62c1a7d3c6650cd2612a25cc4b9276d3e964d7849513453e7e3e294f09f3b1f343e24f9ba6623e460ef87309f1f1c3c7714f8d87a2600a7c5d8192fee07627c3c4e513513e162718c429c9313947244f7fa76e19027b8c1df26612f3629a868117993d9627289a29ec739742684e15810a47449ed8e751c2a05927b0c4e5135d3d7e10c936e9ebb2fd42718bf29eb7079429a825f2a9e52ea7a9c5492cb13d4610c86029e9f185448349a589ae2692798c5c917f93c86130957108fa4fe278cc1af23a13c0e30a808504953a7e2e48b929d27135c6704e7197ea135c5fc4e6d815a116a65ace6d196a135c6584e6d89b2138c6624e618982334a724c4e3133d38ee114958f23cd385eb428f089c13382416496ca9c1318341e98f4d0c0a152470b4d8d9e3651d43328d8c9bcb337c24a8cd09b4f10e42834d8d87a63d34b7b84d099330cdc9734c8f85125ac40164c7995fe125457e4c3d8c1a473c78d4c3b8c1e1aea60fc12f2a693076a398f15044a0a225f8c611081d2ef6164927297031a2c1bc4b6b84024732598d4d70ba64a549af4ac184be03449fc4aa589d652da548c6cb254528462758f1291ff07ec2e090e08fcb183c30147e18c22534a3d8c41506c51e2e3dd92352e7a4c821adc35b20451dee12f98428e63021430a824c8e57184ca76457fa16a15fc85f46ff8c361902373d3dd0cca3c6a36ec35b2041187e0d895648bfb08c4169459d809a476a2b8c22923ae0b44333826903221f9c771448b8cd60b2cb7c446986965df221fc0cd29090dce30f843f0c810cae2f094b90bc20b8e35086590ae10b56c3686408583151c0e5856e85335454548849515050a4624f8a0c85172a9450842179cf207e637f929c82475684a818dd281df039c76840eb9f02054483f40e78b9a50fa064c0090121003e1ac83550c221fca006c0410396003c02d809701324ba4006859912ea048a05ac3812f2100868bb918706fa4672006c04103965eb40078ab900b6025c974800d01324c9c2c981230d1660fc01080b51cb20a2c14a83071886138c62240b58082072cbd6800f1572016c049809725d200342ce80b101324c9c0f8859302461a2c2b581eb249a0d24af28985081652442fe87f68043032402081cb2f5a003c55c805b0126025c974800d0b3a0264993859302461a2c01080b504fa60fc926810f0236175c82090a31f423a4c7f440c98396003c926804100b602c404b92e9001a164c09197ad1572024c345859d01324c9c010983f0192039c13e907d202a3a4c7be40e7b07e039c83f838520f5039e13e924d01ce0e1480b8e931f01039e8098e931ef10326007804100b6025c974800d0b2602d407580c90222039c7e440c98082003c02d809725d200342c980b5019244e2075c04100b602c47e38111225d039e1c28fc481930e1489140b5801e010402d8099001a4c9c04b92e90b3a164c30c81cb15721a2c049983f249a5eb40ef81f7091e07ac0f881230ad6008405a8289130a35a4a90825d05160a5418d8787023a0c1c06884cd09d6134c124811f043203249258c83092631d2064c0c901ce20049ef848b0d7d039e91a8c2304f20b04c178b0a819334043958cde816b01040e597ad001e2ae402d8093091e025c974868b001a16740588099264e164cc1f8123004207ac04a80b5063e5cc408e82af03f102d6247828b04d209b43c3811d2896557c455402185322614beb400d839601040078ab900b6025c97485770162026404a983f249a5eb416a858d24f6003407380c901d6008431e8f5306e640b2010c415070609f447b848500420da4945879301de111c31e80b481df123c28585071ec60dcc8ba40eb8d1615dc13e8099012a03ac7ff90891ec24284736848506260dfc02f842300420a44b34909f06564134283972d2ce2085c9d540eb891e1a2c2bb827d0132025417180ef0a0e59c48ee821708d21214bd587190efe03ac21193e1241503ae8b9837f01d511a62bb903f1e9e40a402f837f0dce05bc0b5901f0e623fda077c48f0a5603bc240842119aa23fc1bf920b20510b8e13e850b0a22141c077d03b23423e74242842300be482a064c041001e016c00680b101320254c1f80c9212603bc28585110a0e4602077c041001e016c05880c9230a60fc849809725d2072c55c82d5001a039c817827d013202540778425083e46048bc850909924cb405e906481df0104007805b012e4ba40e58ab905aa003407380b1019240bcc1f909302da49347c5805f00a249da064c00f249a032431e8f9081930104007805b012e4ba40e58ab905aa003407380c90c7a40d2064c00f307e032431e909a81930104007924d03962ae402d809725d20b5493d827d0192) (ReplayFast.packedGroup 6 0x139c4b5496989ca138c4b448c5aede23146af4ee79dce091a055c0ab049112e634784b89ff3278426c89b89fef136c68f4ff189d610f499a4fed8806379c9c94afb89c62bea7f5cba709b22e5a4f8c4e509ba27c24b8c4e512e13f9e144813509a53f96b0c95da9fc70d24bbe4fe1a606091a7eecead24a207ac23891fe9fb70aac1504fd7808e012c0b34fd18a824f1418c95be92b7256c4ab84e1164525e607880df12f13f3ea3684eb2dc93ea61a5844f2a32393c90383ba9f4b1ab49a44f4380563d0a34dc6130d353e6e05283789e8700a400f92510c263d0a689c49f1a253e1e98193989e87211c2da936d1dfe15b2079c0f305e60a7a798c6771aa13c661ce800d2789359e6b384991aa11be637c8c7b092a31b24eac9d5138d3b9ea9b82489d3f199c985856e9cff60fc08e4d7d9a92135c6be49bb89c626ea724d30325d2091a70bc4e71a1133deaae8da299eb138c6af4cef823a00fca7e4ced896a0472670c04902cd331e9aa82a0997b0bc417980a699730a8415282f110992eb62d685ab086a2eb265ac24730ea0922624c4d91389256e272895a96c709a417394d12a712ca60dc8f42958b0d14203430b85ce0c2a552c4e509ae2782535c2ab1521299627d84cd2ece517c1ea83d92a4526b6100964492f304c4a35495f89be137468442ef85de029a462d76f09ca27a225cc0e7097121c627594e4897321c44628979158a048c7e787eb0fe21eec3e686e512be26b449c84e5097229aa4d6c0f700ee123c439495f92f221c456281232f2a26b44af83d328ea2a9470b495f998e257c43949ad94c2135c53249ab95fa135c580495f996a04cc76e8a90916b3924c348cb090e72e44508487190e625e47e787e923621fc437287eb0f9a1eec4628123158a0ad4438895f116a18543e189a7935a139466648b5916a32f427389ac92bf183c5b189a71652257c4d597c909c233b24d3c60f0d5e269c36593931892257a45ac6730c3a56ecab893312f8e212434a8641082e071416e83e9116a4bc2594c22924ca183cb43978d0c5218ac7198e3d07a20b3459482d0989308a4b4389f90c321d4c16b987305a20c34023942496c71fac3dd97991c95257e11486550ca20b34c3b8ee305d218d2439c9791f9e1fac3dd88c502462b144af887316c512e6339861d2b7655c499886410d2a00ec25c4bf399de137c65e4b63998e3e6c67784dd199921ce0918ac512f223144af8873198e08a478181df0e923ea24afc1b50d9658bc5b1977112bd2d8e992860f04525f2459786550ca20b34c3b8e3c91f71874b074873af1a23ea438c2b510e221cc5b1875327ee39fc32048c581ce2312534ce3d2be523ee30782292d0e2cbc5f948c592f2048c5628a69160a3f3c5c6825f0ce64fe4a2087e923621fc43728673118a33dc30e88492b72190416b850d097633aa462c8c50c1e08a459788fb19ea2feeb438bf38c5218ac71e921d014d23ee3f491b10fe21b949e595c109d610f4a39945f11f633824bcc97919f52e4616b84ba958b2b145c88e7117e617247ec4bf38db21fac91a898915ca59f46224b91989a17246268b91158a19e409186d917f61fac3d48c4915ca292c5f982d71d3e32e46284e9f8db21fac679c7bb298d32e61148e3b05a20ef408f84c3188d2fee09986790db21fac3e68a4b17e60b5c70b82d1077a08641148ebb18a12fce36c87e923621d4ca4988490c32313cb438c5097232b140918fd11f9e1fac91a8cd1161a4d0c27184d714de034466091ed19d12b165628b8f92ce13945c34ac5971a3a7c5c38a1f158a1d2427181df0e622e125b1c6190c4218745c7968717212cd6b9b8afe95b30f6c30049a5810a058a4bcd771161923ee2778cea89771b2c0da830c8247048c6008b931a020b6433f8cf9199e12ec6738fdb0ebe3f5a25dc4d7199d048e4bc8123097633445c389a111f62bf416c87df0c6f053c44844bb82463e1c2e8812309763e9459a44bb8246269215ec6cb1dcd048e4bc8145024633446648b8711f62bf416c86d90fbe1d24448933d27ea1fac0bb84bb03c602e430e8c230c6d048e4bc812316c60af42e48ad904ce2fcc24a867308f24fe457f4bf385b219cc9c184e3257a1fac2758c2325ae5c7408f8219099e118cbf985372e6e2becbf88284857b048c2e4897915b22d8c1338673057a135c23c93f916012d8e091897915b25cdc562412392f22b645c682d92d7a33d47498b632f4e46d430c861d09c632e40914b63971a2c1416c88910fbe313439bc0d1023e1cda56ccb951fa22c3433c826727f2034426e84e314de33cc78c8cc092f32fd45b18ad918063cc433f825f09ca4fe451b84dd09c625e40688bfb1e322fca7edc8070d82524c42484e30c3233f467f984d197d3f5e16c867f25ae5c7408f821909c632fcbf88cdd19fe119442485372fe620027d2c4e51f492cd66718e710ce64e0c3f587e9184646c47eb8b8705b25c7459a88490432332c66698690a923d346584fd79fae0b648d9861927061fa48d88673166a212427289ab135a61347244fd99f0e33227ebc4e512cd39c666884e51361338e5fa84e512f132e62a493dd19711f0e30e87c29717200442442bd971639c415e82d9057f3f5c66842bd8cf21a443f58c23057e0af46688cc5097647ba15ec2670cf21a443f58c23057a08643f491b11fae))) (q (ReplayFast.packedGroup 6 0x138c58e453da41a283224cd24d049911ae26f8c0486e7255426c89588357408c58f84991645035e2718a7481a758245a240bb89ae264200bc0bb0356175433c86930fd648d4235868f0cf21a4c3f592350fe21efc52a8b312496150400b8fff09ca136ca4b8ae918d64d0ca8d81df0df20d24c0494a305ae41646c340178cf21a4c3f592350fe21efc52a8b3124961b943e68989131e205c40a898d12a2138c2328da906e614f429f84d72686035c06980170dae1d0c3c483c5133a18742fb933d19592cc6a6a8ffe94ab2954598967d1a512bbe30e935e88d7281c143c9372cfa293a05dc1ab0baa19e434987eb0f7648d414380bb08d6312c574446ba496424a143caf1132a59f463740bb86f619e434987eb2ae22bbc05d847d15d102ee33c95710d261fac3dd933100761f3476185370fd21d4412f81e3050e4c048198fff207202ec23583e724252bbe9f5909494ab55e44cb47778992062c3bb41ab8baa06ac5778a55035e19e45cf924b0d221fac5f38c7b192a422452f4c95a792076a63dcc23035e1f8c8e8811f09c658e463393c925ae2f7a5f3c6790d221fac91a80d101c24d0c26b8aed15f2528caf082d909d6281c60e8ad6973f295433c868f17ce1a4c06887eb0fe248d43df934309c62b9ca6a8b31aaf22bca52ac67914aa2e7c52781af23a2315c9258c4518ee18745984b9f8cf20344574924b246d295633c868f14aa2f9a577caef0baa06ac0d78b9f0d1e2f9c33c924b0d221fac3dd8c7b23a2424263dd0bf271e3e125cfc0d1173d312e9c78ae4973f19e42ea86930fd648d45cf934314a22bc424a84650a6e01dc8429300973f19e491a87cd26862bc4575908b092a2e7a577c5d503562bbc33c868f17ce312c5288c7b093612e263dc67915de1a3c5f38c4b0d221fac3dd9090989706bc8e8924b2b1a42946374be7835e12bcc1a921502c12bbe33c8a5581a24fc457446f98c224f94b8b427f85b2528a0d5c6f90baa2f9c87090ed18da295463d86790d22312c2718c5d0fd21e6c3f887bf04fe32542a0949715de47440d5805a95df03449f68aeea1db137437c85d50cf21a443f592352c622ba4a3d81df0e62293a870cbe70baa19e437c86910fd243846368c7b08ca138c62e94d5192a14ecaa78aeea1c32f9c2ea86790df21a443f887bf2c661374a6a8d29aaf231c25f3cd2917cd42fe63790a789c6317a852cc57233231125f3c5d50cf21be434887eb0f9a1eec6368c7b1926138c2328537271a4cc462e97f3065a077c5f38aa700ed34a637c96330baa34a433c86910fd61f345cf960a95832b041424bab97564286bb88ac8a10b097c842509f8c220d24b06509d83ca51ea84dc5e9227142666028443182d425e9ed96271e9142564a884e515d1424e33c86910fd61eecab1509194ae4cc4846c1e5140d422e57384e315d14226bd894a2945313745144d639a1a137c6b1508789b613644e0508584ce2b5a37fd37307d61bfa841cd0d09b2356213fc4650cf209fa5cfca9b0a6e5dd42c2c1df065a2a9a246c4650cee175434b87eb091a138c5cf448d8a6e138c03b9301158e09845b2427f8a764fa41b0858504fe123260ed35d1839419633d90649e1b0a5c7864bbd8d9648825b5c54d16d506260c48bbc9fc700a4b0242978a8a3f8a094c0610251031e14b80c6a1034a6c00d947f0d5e1ab401e803f2aad41beb938602a0db5954919506b8d8e5e720bac1750ffd41a62e69672a0cf05dcb5f4af58bb62bd2832c5cd3021418e30897b69ca701ac94144f982e213e2716c1711ca517d620a8e2c8b8b17142fa505b8c1657a22d8c60f0b614166aee95dea09f5774af94aa79e062a9c73a504d89b62c42823d11f224e0df489944a3abe261ac2518a8293ab275424f9530a08b18442b75043803e020c026950aa07b566caca503b9dca058281cc5372ae211cc3254de59bca126c2508d50a06f35bc26e8dc2a06b270c26d8d4492df135427089e092d725ac27284d712dd25ae5d384db12d52f1e5d584dd178d2efeabe84dd177d357eaff8d5e92e72eac2728972a06731a4272898ea063288c2728932a05f40bc4f184d9137940be26d84e71a4540b631f9864887f1acc3358a8f087d1d563aa8848a0530b64424502789c6344a5a3cb4709ba2c9a80dc6b7048d3fe625786d09fef3fe42738ff683bb08940ee46d18d961b425dac6cb037617c25d4d01b176a2ea280dc49f09322e926b0c9b50e671ccc27384db1a092b3e24a8d9693d72b3c24f8ac8937726ec26e84e513d526ee6b084e11395234e80d88d313754096812895709c62552812c4e509ce2c3a624cc49139a138c4de4c4989ca139c6864733936a31243995023893e54b2810cb9f09ce25ca80fc61d1ba11f9e0c487e6a03b19a432e93a930ad33dea828cf6976b12545da4d679ace127caad4e17826e385c26886692c6d385e09b84d29a1355ac68484d91aa934a664984dd18dd26e64dc8e1699eb51e4a75495f92be33d46944e179c2e272280dc8d313954036c2398249b8f35d424f8dc693fb27f42728d74a01755345935003ab8a56d2800cba309c62ec269bcb7309c62dc25cecd3709c635ba5cbcb9d09be13745cb4d119a22274427189c09a2313942738d109fff54cc27284e313153fee4b284e516e525c64b88ba909c225aa4dcc4e509c626e24b4c969172e) (q (ReplayFast.packedGroup 6 0x10e40518f62a0df08a48374fada41e4e1c1aa82891f5945e69268244a2e7062c0535163802e3ce4a2885430d1e45cc1598d2b12823ffc1a4835127ba163c8b190ed85ea43b48ba51638a865d8433795d922c626128bad0b1041e432a8b1c26f22c545ce00b860b0a863ffc8b8c94122df0f4c9ee98052f9610b4c2a516d887a495217fc2ff09c6119468d4ad980f201fc7e58ad89f673ecc16751698d76059c0d786cca2c7514469598009443288453e92d7147145861d89450a2bf1b2c80f515da8a20ec479c497d89ce25f28acd68d239208cc05293aea2af234c68885c51891441e30891069a6b36b426c8d34a2ab112420751539dfe26128a8d2a7038d453e08a96e0a29b24f4271893aa2970f3405347b38f664cc28a4c3490df1451e2e68d6ca287286c5219817148144fe1df8f9c98f7177463d4f9da6e63e74abc4f9f8b7614dcb3b8f9e9ffb46ec2984bbb8cca18024f7c9ef17761a045e949ef8d061a146cc42c18c16082469582c093d305ec7fe49db93de273c24889da92df25bc4f4512b889e5efa88cc10d081527fe6bb84e513fd44262289802a20f0c7c2b9510586a215ca844c6030c0a153c1ee431f863e503a6abc70f211200b256ccc0b00d61c3c56c802c9a43355c26b84e31a41440e29a8582a1e710e4c0249f193e260824e8c9d109ca43ca880c641154b10f455249419282139426d8a80a1ff139c6024941927a135c4a04c1789c6305a5bccb79193543f610c811f2fe143e627590f78c321b9a87ad707014d43ce26b89e6a1e30b34bcd82faa1db609c2729084841b029410649d389ae13944e950e196e20b645ef50a5aa2e1032850d35d0512133a56fc3450c1a0f4456f5093814a54221c7c38f0c3a52f2848c54f21135c147c25083aca2593a5bacc8516ea0b645f1438fa96235e205ac22f1f090086010838f210645c41c1916a8043008405a916f070a45a2841c38906fe460a826d04d210635b25bfcb7f1ab6136c4e74aa981762aa2842cd8718ed3fc67f88d76982718347288c130c01420e19883351a69413619983351a1d40b6227860d081d408e36386a4915b1aac456501f8d5a1aea7fdc5930c053fc619b8d3e9fd7377c89f4df19be236ba7d6c3db2dc53e161e88e509e43186c80f4dbda446133a6d4c36d001a16ba6d0d7bf23be0eea6c1cd83288a60542768da09b3b0914126860f2fd12ec635686b30d560244b8f8bb09ac70f447014d5fa02a443c14090d29a9302dcb4f9622992f5b9c64b4d378e364b3c8e44d2b849e5f94b46457b9a5615ec2be91289a57433c2bc90da9a5344cc88f83f31f01341e79c96271c05325e22d842d24ba027c7d64c959e76180a63dc71b0b224722609c2530465302e301860500da1c3a5d9d2671b3a35dc2498cfe9763103c1f04bab8b2a5f4a192c32524025f4a5d3c259258d2e969ba9330973f10ac29647d78c3a1f5a5cdd02d235218f48ce4b99ae324b542954b7f89ca614a59dc0a525692c86084830e8f4f1e9c34949d193a2136c6ae4b19927a139c5384acd82663c24c2f82891dca01121b9c37309ce4132563cc0b09ce260a09dc029027528f651e84d71475255e563895909ae255a563c4e509b62c824b0c96109ca2cb2554c98d09b631aa4cec99d09ca31da552c7bb0f9a4e3459d869494532a946aa84db1391275e6a484e513ad2896134977b2bc925b693a8aa91ad1170e33b85c2891b1cc49b793db1e920734035804f06365abca56955529fd005e00b848d16fd259e30e8b9f2ba1161622794f2891b005c7fd848d0b0a005c2ea896712da005c50e496d835e02148e8816301a2037c07093091dfe1da434987eb0fd248d48d8896d09ae28945658bb325d604cc5b44a25892a119417f832d25c2077ca888ac292db2b245d28bb125d657445b384f302662e9a4b3c0171a6d1236246801716f520465668fea891b005c2ea848d144a1fac3dd97012661123624680170baa28a44088677174a13944b64811802e17542c2848d1452185429b86932ae2471c3f587e9065a00ec91a87cd2142139423e8335065e40e44a7881125d6259c1328b1914a928a63b48c128f8718543e1448d8b0a005c2ea8a29144a1fac3dd938d12d22eac2718477091a2e62514c53712d206bc5d584e309ae2b1c5cc8b9b0cee11943498f210fd61fc45b29301026609741698163200209043e14585802e31ec2c289eb177e25c40428561301a28a40f481e72c7e00b2514c73112e116162c2801713d728a4511458598f6005c2ea8585178e5dc44f545858d2e1fac3e687bb12e22f1c29b91c50b0a4e3263dc017172d28963498677144931e66de908294f329e42718a8898db252406a8a8898bb358c2718c5c90ef25242728a88802f005c43b8a5a958301ac033824890ef2b0400b89990cf20a1412f85d510ee4fe262ec4dd1a552b0600b86790baa317464b81af18da2b048e84c6d802e318c2718c7298bb005cafd4c4b83be5d3205dc4e50175304e34987eb0f9a1eec5db4be7865a030a5dbc5372ae216149984b9f9fe219025a2c4eb28e12c4e587849f16252cc65988c5709be31b2598c4dd09c6317254cca8d092a2a6258fcd6f092a365253acd5f2bfe2eda52acec32a0e3aea4f4cda309b627a24c7cc790942126c58f495597ea126c6094815aa5e341a3a1c61106964a74a1e453f965a) (ReplayFast.packedGroup 6 0x1b2cb178285173729ac752860f152212eca15824704a23ae417e8edd2e7d0b5630e82d4962f17ac7684acfac5e34ca543d62f1ad5288658b8337164d2836310935e92ab077406bc0d72ee21eae50684e31415035e06b8a8489175dc4812431d8522157c767900b1b8e1b643f5939108f62a1a148c28b03ca0a42119c11b208d07760ee854118f24b84309983b091619bc119824d00920c7412345c392aa125475742338466170cb1c4633980a13944bd45c398f208cc34785c30d9a3e922e1c63303ba31e4309983b0a824b849c3920f262a170c3348a212e0e2b6412645c383ba1aac2a08c7925c2184cc1d848b0d1619bc2e1463383ba150463c92e10c2660ec245868b0cde1abc13485c39cb20124126454789b2340a179c0990c663e9a0eec23305e61a3c0ee86cd0f550bceabd81dda0da2b3c30985c32136122c98481dd0a8e0bcc84d906d0b864c2424785d5069e338477f8fe3075a4cd42758b9a99c32b3c2e186131ea52b3e119909b05e6123c2e1906d0baa06bca2386930fe21fa437291b1159e13ac99a852d087a1adc67085730cca1514a9184cd0912348432086bd292533861d69334959f511c34987e923622b3c63b84e314f92b3e9fb93cb2ba22b3c1c74b9b8912536c69042f38b86426c24582f318f2184c5cd93150a8f3f8497085470cb2199c30980571dfe03c484c4b9b8b86426c31684af19c20eb45cd4ce18762170a63cc23314ef293c2718a4c85e7170c84d906d0466122c2ea8cf105e607760d782ff03ba4b8477f80e1229907763098269069e4db477f8fe103b90bfe134812f01be03c48de80ce85e733c41348c7927de04ccacb82d705e60bc4169801d2376601c06884af266a244427594ab295e0cb417f8c768b87170c309868f2a0241b434785c3035e184c67085e92c99170e119909b149e138c53e8a770c42316463185c3188533860708ce0a29b05840b3812f00fe3bfa63cc4890d2e1fa48d887eb0f9a3484ae78c78973f2e7c298509b8d1e3ce4a2891610bd1426684c82a8931303544c45099ac42091a841d80915f141b61198ffe9a5f0aac9a04ba184020aa23d5cfa51a3908ce24587ab05ce0bb469786130e6608cc5d08247076253823d5c48b1dda1eaa697c48b0f5629ac11985d5053234ba5d0c6131742091a7d6c6650cbe5fe214fd1f12a724c0c14f4f538ae60ec42b74ba1a5c2151cb1047338d1e1ccc5d088aa9a0f06d49c0493b92760a1214fd4cf053d244e26996cd099d1cce119848b0cde341c2a087ab0e66184c123824d25c201fc18ec68b270e0d5418e83192a425234b8685b28e671eac34789132a021adc39993409227341c11987ab091615043378a6b01ee1ccc0d6868b2d6a0c1c18786b112264bfc024863306aa0c7418c972c9227483c9c3868b02ce058c07096652cbe01a4921962705120a5418c84cd2e3216ca3d5cba1136d08e61358912846f1a2c3cc82370f5608e40528fa69a5f3bb416b8c5d294634ba695c2e72c41341e399868f174212d42ea909a9743122c53cc2ab05791e360dd82ab060d08ce79c9161046507fe0ff8c94846708cc30584988467122ca28868f0bd21a2c79c920f0a861aac337878d046609a418f478d89165144399868f0bd23ce490793870cde182ca28854314f21a2cbb081a70f1a06dc7e586012c0e3d4c1ec83708f1b3ce4183878d0086341a53cc68b0d5609a4173953928ba19ac2c984cb0c0129c630586ab282128860218fac8e670aac24542338a86182c2f4938722b218a431593af0466181a245c73309162e5a4b4c219252d1a36517962f1465122e399868d0916005c36581b50baa4004b178ba089171ccc5cb8733102225a424547338d1a19bc51086130e6629c400b965b1a564e4c68e47338e6617543468a2112d229c400b868f14f206b433c86930fd6308c9f880d102c2047c83692d71a5d41b634987e923621fc43728c5d1a5e574430e8641213214349694a798c26596c7d2978f02664534a8093870b3a0a248364a719e721a3451094510c26596c73149698d5a184c337939312d2005a510d57b0d1a122c53887330cf2175434987eb246a308c00b81b5268603440b0811f144229e427190ed151929c6346848b002e03dc53885d52106135c54690ed1511420e54f90ed154529c607b81b50266058c02288c715225a0c5de448b8d1e1a342a194511e725d84355866f22ba17a4907938700864934bc980af2c4e00b4683809723920c742c7848b02c51cce3468733002e29c48419002a29b3f8c99c81332d864b841a7834726da307482c95d9044a06441749430a107184cb2d866f272634ae32f92e11cc65ca2538d0030e661a342ea8017036a1b2c1428a0b09c624eeb178b2c8e671ccc347868d127645744c7493b8c1624ec4b4d15d093124ee15994511a5660e408890828e671aac305866f2726400a346c9690d1a26dc365893b229a139c39986ad269229c28a6c93b0d1a26dc365866f127a184c80f8732927726dc2ea86790d261fac91a90250d1a59f433784e3136a1ab4bc3893aa1db1b2c0dd962e96332c64272914ca0df17749a5468d802e51443478f391ffe0d242a19163292e5d84337906f0d560f4c9ee8f4d044e00b414484d3019626142c4868ca0df1a3c00b8f3928a2458c69582b30c16150c83790eca2f70f4c9ee91e7300a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c51081a100ee04b43ef855303da1a34225807b2436059c60f880b0c32043c18382d703120b1c3a98f7f005a586c7c297e52179202ea16880b250d1a365108077050e04b40d0887312760a1c510812d03421a34439c60d012e01ecbe58c95183e50b4405c23100591a362a9868f0bc601dc1438a21025a21ccb64855303da046c862820f21c5112e7e58872837b0bac183412d80ee2884143880b025a068c225868d1fc904b6405807714420a1c09685510342355c06f816102623f920d0c0e1169904b64058a21212201dc14385531fca06845248b3b05fa04b20d0c1bd10162884848855300ee0a1c7f293dd14923f2c0d0810f060d29261e9860d00f6059c9bf9109081506f603b95ed0d261fc43df87eb1846288430685531fca0f4c9ee8f4d300a186421c8219085a1344908811f065a06f476c91428bff199cac085510a9e3cdca5691bf0aa2153c333860d059a3cdc2ff840c940b0f4c784493b8fbe21cc30c830705ae1d4c32448738c1a4a1c30096ab22951f7e1e993dd28ea385c6d3468d8cca18341e98f1b2d9605642d0840a88970a1c0d881a300ee28847f2860d07a64f747a68c131f9634c4965801d300a30f426893a726f104b630683d327ba04b47e59804825b0f4c09684d0837b4e5c5a34077850e06d43658a2100ee021430a8163037a062c1289465273909460da808502c6062c30a932509924dbc25d8251223106f60da91d102223c4a03bca21050e154c03b848f177a113c25c84a110e62a3203bc287036a1b2c0de86970fd648d4611844b00ee28149718f2f0d1a0b64b0d444b837a288434786cb115a154c0f68bb50bd6079474641bd850e06d43658a210aa6520c0de8285127651f43ef41bda9061a443f886e5050e1b2c510860d037a473c2758a4909760b5c2254a498d96183490c82fd097528165228a051491112e9fa8d8d23fa2cb217ec19105fa094412c9286837b0a1c3658a210c1a48640da945f037a10f4227844b0c82186425d92870c02604cb768162944325540ef8a2114ca1da48e34a658c86191c9594a2192aa077ca4186930fd61eec2af91c70a6e0a143f886e50a664b6c54d848f0aa624c41438a2114ca06b45898553066e2c8cb0786191fea3f5c0f84a658c1e40c4a2d81b5177a3a947eb865303e207341168b2f0c0e325c532912a953725540ef8749153540c601594b2a01b2cbc71e4a9ba00625548a689550aa60a1c0da8fd703e207340e8802b264a077c49894830d264b6c54d87eb050a1eec3078ea51fea157c3038b2f0ca628842198fcb2e0e0f72797d2eb15a259ea5b0c1df05ae210c2ac4b279e5e52b2498c1ed12a91f7e5da84b88f8746cc87c92bc850f17243e187df1262425433c87c30d261fac91a80172e9a077ca15828692631f0c3ef8931002e40c4bcc87488fbf1f7c5cd87df0f862e0c5b08965112203545b947df8f86122ca4186930fd6308c3ef801715f22b5cc12900d164e047cbf747df8f862b0a090c1210fbd40368068af8a05308a48784f2f8462413a704c6730cf228ca3e1c5c90f85253e2a4860d1c76458c1e9977b27ce3cbc7a68227005a38247e58449239524c64a784e515911f0ebb887c2905f1aac30a934f27261954328896a8f87258436c8931105e1fc43e1848a926324c4517d771050920be8b889310db21fa48d887f10dca1fac3e687bb0ce640a415a8a2f0a6e4cc430e95bb10925844320817d038a105c97894c7105d28be49886d90fd648d4142909d145d40a636c87e9236219cc2728a89140a40a48184a058db21fac3dd94c7140945c649886d90fd61eec2a9862f266225228b1c083069a4dfa8b0c6192d0d38ee1e991e71c7619946c6496b84523b6cc3b92651c7924c649886d90fd648d44b8909d12b524c624586ab0c1a24c49c986510d96470c8ae86d90fd648d44b5909d12ad24c624589310a9245848b184e520622c9c51d5163891624cc5938934a2c31834be48653128245769ee8f1b0c325512593c6d90fd6308c99e971d0c32086494349318db21fac2458c23246a457449884e520622c9c9a1814f25ae28ea593cb272d7a2b6a8aec60d2f9219448b849318aa624cc498862f2e99456611496870c5643c28a6c1df0e9143d621e96b8a13309bc7c24a55877a2952836c5491ad1411e3108fe699970ccc6655025a79612049fd500b8162116a7f3c5bb302d3e162a898009c13006c7044f538c163d4a11cc54d047102d62a780b49eff153c7c24e7b8d621ab427f85310d56113c77c8091089a39ea15dd47f05750e061c0968a9e330ec478c4e0981363f9a647d35d191d36367048d8c9ea70294c3d4eaf813261826e3c26b2fb10626a7c818898f305ac946413b8276548a60ecb550bc65c225cdc1e52e992b3e7a9902492ab17544aa4a8789c635e24aaceaf12aa07745ce495598f25dc44aa81dd12bd255636c87eb0f7631e460e8a8712aa2b3c2718f7e959f5cdc0f2933118312a1e6e381b50d9607744aa8acf09c62a1a532d32514ca43d24aac9551736371a60eceaf03ba25546e38d09264a06d49e4813301c2187c60e84bb09f638f27d3d1e730ee0f727bfd73703ca4cc46064f5383ba5dc44dc4dc79b8e3abebb88c789b8f07744dc4d339d72058a63ccc790a7d340eb1b850698f3077434791af18f133867bf869498f3400c4aa9025036a) (ReplayFast.packedGroup 6 0x2fda2cfcc4719b62bfc46085b50baa173466e8cd70cda1b249b182ad0d0e1504a6086a1171216ac66f835f04be07dc127861d1e0a1d5416b82d917ee0b44166859f203a02941b88ea92692007c928963c8eab19fc3aa8282a2ff334c26b8cc2966b337c66e8cd70ba212e42f5827d0db21fc43728b350c32188430e8cd919b6152434585a90e363a0c3078a62966b175445f88bd0ea64fdc320817d082e4bb41e18b3505bd2e86334865b174145f60578e62a2f72c349718c0293b707a40f3802c93ab27544ed517180aa019420d9298a11b423452b516f9e3221aa8a6c5db2e51385e03b80169be3019c036840a99ef37c467b8d94940b28142514bcb8c1a45ec8b74a49a3ae199c8f34a058d5a18341e98a0528ea385c32986650a3e29225d7cbcb09ba2eba7a9ce031ea64b0a8a5c611294940a62a1985d0452525c7bf904f2bb2096481451438d963c1a121d7210486147a7c3c591259d07fe98181ff1f0d44ae1f884770685442670e86d5090e1084bcf940ca20357e48ff4df199ee37c21add85b06b543e60fd8946a1eb093c12250f3ac760b3a852d3a507b9408e34490228c6b10b431a4feb8c1638226c1c62d09fe360c7f54fc5a19e108486b4fc39f8e3f0c1be8fc48d47176c3515095844a08e2848c2d7012141b614b92411ff54096981961505993feeb20802d03d23c32581d6b5060e30941768b02815702ac7734feda49a10227d5c6ad1e9d3e3627584669f0b0f4c82d4f4b9c0e5b3c1ba832309993cde308854322dd3a8e2728d6c941b16fc5064e81ab8214349e54e098a8632526e5c3d32dc516861e785a09b93150c9ee4da78c424bea6c6c5490e423fea617c611185d35de1a483512bc9355e3108dd48b4311b4b0685a1099934ae173829f853e1a2c5b14d139aee13746e44ccb951603544a54cbb83ca2822324cd1d08761924ad28615010a079487a9376992f1d9492c94ca960701f40534a8383ca28524a1cb03150613944a14c3d83ca0a1261dc1e50a79283e0f28a0e88af429422b43e3a74a0f8a612c249049a0734695430f8d6e0c3a60fcdcb09ba35ea587c335161d307630e86c10b964aaa609c3d11ce92f360d780851e924cd42648162861711945e6410184d20b9c080830a969709a476d4b3f8e362cfc2064b3796962cdc5954bbf9a860cdc6bd4ba98aa632ec19b8cca96f33c6c9ee8f4d2d96412c0c58d3096bb372c26f8d42902b344c40a4b4787a648449bf8c13003a3d2a581c4dd2fe921ce581887296773f2c9434b238c3a0a12589c6ab20d91146113845095bf062c79a434d8d5630ea061c083069a030a562d621291a0a82556c3350666315a1acc61d2201009600c802506b2595a54dc7c510024092532d6552ece029a510c1af26990bee306819387a22b1208cd23518463cba07dc077002e183414386ab0d1e154c0c98119091e0bec510844f0bd61724bd191d501f528863988f4907a618345108085035e4cd4a2d81f102c63fd40e7818b2486391c76d4a218102528217dc07703260bec227924b02310bee0c98077002e046417d8adf25c90bee1438077002e064c08c848f266a4d3c0d781a10aa607b417d85c9050e123c99a84eb1c121a4c3f491b114410bee1638b272bb258dc01682fb04aa3e12510c077144212545469085247528865ba93f519091f7e040949e823301dc14387df02321a3c2a982b31442175489c4119850e1f7c042819300ee005c30686ab0d1e154c0d784af0232288453285c91da250523efc077155a064c34785530fbe113c2f585c92add1f7e0c98077002e18343ef83d115be493420547df850e01dc00b8193155a06bc9a7852b03421f7c34785530566172489c85e30a922c4c1638a9a96270bd488881db21092ab60c98287035e01dc28583e7028a1a3c2a984af0bd617245568519056607b483f913d217a05c40cc87250de251649268f80955b0a1c03b8017032612bc2a981af249a2992552c2271e052a6e5938e4710152996306840b081e3e340b34a498c1a102c3008e5100f634c249dc12f05a51f7e30683d309f613f4205807b014e61e4332870f02625b2a346d0f30c01064e2e4819287570f440164193850e064c1d5893b0fbe1a4a1d5c2870326021434780770566005c2a98a2122721a341e9937f1e920eac25a4a2196ba17aa346c28703262efc21d8f912a35064e0c9868d1fc924ee33c8ba890e753dc63547df8fd648d40d58fab17511a3603b8287002e128c0c487c31b0e13745bc44a3940a19943ef41198232044c8e84451aaaa323a225c451247910062d983a50b5501de2e48076863b187442487d7154a2002163c12f29b10a4630683cd085a101a0dec4011fd9064e2a98ba903560a44ba64077850e06b403b412da06248b203bc287144201dc2a980fba3a24dbc39881cd1d4501de03b81ad050d01de07d80772b5e04b416b90c3031358a4556412d80ee03ecad7868f144204b40c487eb0db23a020c4c5530f760a44998412d8a6e1a5c8e2812d0c3a586a096c7eb0f764e3419687f10dca1f3434a8641077a10f420386b7061903ee14381ad025a154c0f68a210c1a1aac143868f01f619442a485ff184a307207dca210c1a03ec717935081f70a1c5108077025a1f7c07d81890946064c02c844a8327154caf692a9063903ee175812b037a03ec27f81928313)) (q (ReplayFast.packedGroup 6 0x15161a48c1281bf037c318866f115a13bc2a286cc8c63037cbb0866f115a1aac27780850c2647542d8937904463b922a2c0df308260fc39840df810a184c2a293db081637c41a480df02ca1cc44ed812f026253fc9b740df8c2615149ed83491be2037c31845458a8a06bc042810902ca158404286130e625b5492789db0262418a2a2c2970692151438a92e08c63276c39844ef8e6213bc2b4871527b5161635794df248913be277806d0126027c9928f491cea0d2c22f44ef835a41b2156d38b05590efe2b8947284f3329c66b83bf156e13bc25d8dc504f230e41108cd505a113be1df827918722adc39b862d0b0a0254051812b034612ec6e289a51a76117422184ee8b0b161449389ef23763fe2224c61508921f7c84b4585877e09e461c8ab719fa1614051812b09760b446e2986f0452111431884ef956e09e461c83bf02560b441148d2f235612ec6e282cf0cd22f4c6ee8ddf21be456c140903f031e3c548d084ef1b6516161df827918722adc2c28dd90e6f183c76d82290cce32522c2cddd156e27bc0da87370b0a47424f7c3bf04f230e46e284d51b665a0409986691b791cde67e8d3b088209e461c86af156e1b2c9a48dcf1e7a2ea43b243bf84f230e43578ab71a5e2f4c16b82e905d6377433f87371b9e19bc30989ef1bb2603c4248801100a1f343728cd913f64e4c6e28b2f0432526cb088533077e53d467e43bf877a37644938b571a76583c1df85b51b663f8c34d4b2f84f230e4357866f156e184c9c98dc5124e2cbc0538cdd19b619a41698cd58266335266ec43109aa51cc6d94cdb84f230e47848cd496af11247a449ef8c2608a4704473784f230e417486af156e1cdc3078229192a19449c98cda8e6f37746978bd30cfe0b5c5ab8dd9109233cc40042799ae62adc13c86130cde135c6d9915f19bd09e613c8cdd1b6509e66b98b571bba358c4f78d2f17a619fc16c8d990ebe09e439b92d69b33201c36086c309c6186427586e71a7509e66e78d2f17a6099c3a781e504f127be6e78d2f1bb235cc5ab8d9913de14dcb3c87b9298d36662328d989ac713944fd4d2f9a5e1b2c66dccdb1b8934be6978cd699bf13746e24cdd89ae35ca66dc4dd1ae5336627084db1b8a457c6d94cd793f613946b94cd589aa36ca2c2ccd51bb203440da86cb010a335c6e7858526923e942f48de720c5335e5ab853703ca2d5c0da86cb19ae4c845e987c104be54ea66bc5532dfe4d147d18c3899ab06d436586ab1e0e2d5c6e78ab7010a20bc0b18c39023e07945c892b699a719f430e95b2999719bc2b986b30cd532ee61e938f1975330e7178fca8dbb15a41a9435b86b61b72659d133258244b439c8f80988f17ac0774bf789925b025d8d35300e513fe25b84fe971322ac25a982a96c705247c04a639996285a14fc1b1014d06de7eb81ea834f47c411782692b020b9c15581a716c6298c7768307053e06dc1ec80a696c70aac173945294c70b9c8f8823104d2298c81282ab1e8e4f5c34684cd166b3bb414f4a6385ce1a2c53182ab1dda2d8a57fcab103ca285a531c5490d1647c411782692b0254e4355813715fe0f6426580a70cd61ad45314aff85ce0aaca2982e7055609a4ac09539026e3a0c7e581b7060d298e0db8fa29347007c4b5c6af249a016c04c80b10fba2ec2460c68f2292077245fc191251122f6363935a8feb1a1cae64755a71608841129137021a425a38ec1df0df10ab62a194970cde38ec1148ee323ce358c82795d92eb2475c4b5979b22b21c7458941018d121b241568101245d13c627883688d471a1c35142f78a82176c34395bf05ee029412b837129810da61b48afe8e67077c4aa436994c61fd43aa836919b2337c3108c470e66335c45e872b2dae1abc9c2862d17ee118477482d9171122f662387f50d921ccc66b8fa519a6135466a47f58eaa337c66e836919b259d43f491b10fe21b9431085bd0ea60b5c6238e8109763352399cc4703ca154c66f836919b22cd449485e503f64f4c5c44369917a2fdc6238aff0e66335c3fa81e50b9a1b243368a6319be0da430c97b93032336c6598ba507d65ae245ecc4715fe1ccc66b87f503ca173453182612bd65ee466d47f5966a1cce46085b50bb6337439987db0fda268a399c3690c321ccc46085b50bb6337457f8a630c261fd47c385930d1609f42a088bf117a190466f91b927ee05f420b92ed07860b7c97181df09311fd63a787f513471b6466f48c18e661a2c2a08a630c265ca42b6800d1fa1003e3458541052e5df41a895bf2d8e003a399ca6317121ccc2ed8cdd2e361fac91a88c103be51ec57f48c197121ccc2ed8cdd2e361fac91a81dd15fe330cb3e873113451cce3098b890a820da4b94856d2c82077c57f859f19ba1a1ca878fd08b3f1754ba6436994c6167c66e83690e661754b438bf715fe23040ef91e519bd23062cf8cdd06d215240ee93dd22fd1cce59a859f86d2298cbdc8c468a1b41140ee4369988e336c57f859f14c60da45c4850d2bfa335a286cb890a1a337457f8c4b0e661cc43aacf651985143630985410d921a1ca6085db229a500435085ab05ee02947544369988e2bfc2bb88bf117a337c30e875519ae19bcbfe861319ba1b643a993f70fe205f43728641082e4a6494583691e0a14349c98cd48eab0794a6387b30f8208643a791f125c6) (q (ReplayFast.packedGroup 6 0xdec15d90d507120e0c8668975219d10ee7db821b21a10aee05890d301320aec22890d9071610ea228c2bb06f63e1c1abc35721b510ee75490cc86af02c431e90d285770dec05890d3219e02a40578055082a0df47b49073219a017c15d86f106ad10b602a80b121a61054057907301523da415d86f1015e41cc0548f6900be0d5e796816d0613041480342fd86364f041ef8357219217b42b4925b21550aee021828f07ce0fb444690d0851f395c0888fb6843705140a49051017e507a0c4ce131c221aea080c537010a4ddc21e8c9681a7494475684708147114405185970a8a086c080818909de10ec53a40a38576086c06985450202062405186b50556021430a8c250611028e15d821b01a61514ba286ad0202062415580a30cca199c32c873123fe2b149b740a3843615140c481010c2a021406982ab26725d1415d828f09de114417e80a501460f2c5ab8b89167e1a2c37142fd843615140c4810101a60aac15d93390c2a06b458142bb8436034c2a297450d5a04040c4808509de04c49bf9339093e0bf429e8f4d05761cc217ec6530ca22de215dc2272969034e08081890c2a086c2a282bb01a60f4c2518f492672127c216859f0ca61ad43288f1b1aa661e417e87c68b3f0f4c7a484a32672127c216808526fe04c435686150a7a3d34c028227242e1cc413992788a7b199c32c85510bf649e4781449f810a4dfc09883d30d5a18549ee8ff50c0a199433386510cb2088c93c8d9c8577151410d8101031213bc228859700ee29d2069c545043604040c484ef08a2034c81b8077183d034e228854501a601dc5d7867f1a26127c31382d90576047c96b875f100e212224fc21b02660aee10d8101031215140d689a4846b4b4474e8f4881a7151410d8101031213bc22894a9178e17542288545043604040c484ef295206b48e880d10ef6034a0c4c4510202151410d8fe50be2158411a849f13d601dc913818905b20aec2ea90c32b5d0aee6e486190575127e2a282ab0a7a151410d8451031217c42ea86d90fd6308c91a8fe50202158411a81ad1e5e0b5c183445188a204042a286c90cda086c7f286ad0e26489c5a482352d7656bc2e6853d04c230ecaf54451843604042a296bb1f5613bc53a85cd0c9104062a2957b02022e5c68e86ad0b3e1b249a4895f2f7231742e6849e82033474356859f0d924d244af97b918ba04049e984510b6a606c801459fab52175438087eb246a167c22890030e664b8a2cfcd1d04365d1403b8b9712be07740ef859f20051c06ad486930d2e19dc40a902709be351a34cc165043253ea1dfc13304520efa21dd771087518c667a94a88c4f306c26e8c308be32a2c26e8aaa8a8b1514b1a4131826211bcb654561894603da2a2c87304362cc499c80df0e6240c4a2d8545008200b22a2c21b16621cc40e6936e893f57f4801446b83ce07a48a9445188a2305c604445189ba11aa1f2c60f049a27e403f8450851f1cc4584936e846b28ec26e8a3e84370a3c11a88c5050e086c6b242bb8cfe0b64360880118465c7487e92d6846b277c35689b7132608d46b28f4f128508d64db89f113be08d430c861d1b9227b211ac9b70c2227c41478971093e0b644c083e513be4f7c275823513da17542a2895b2e9a1b640ef87eb0ae61f343328541057626ea2a2c9df136e27c41478971093e0b644c082d706920d4482c8942846b549c11a85431e9a08c41a88c8e893f0a3c4b889f10cfe26dc4ef83e52456212436084eb21ee27b21f2c28f12e2200c1e4c7ed2e350aee7e796c4854708d42a18f4d044e478c1a88288851f086c6b2828f05460aec462428f843635941e4828f11890f2634589b713be19bc308856129aa15044a19497144a26140f38498857727c44db89df137617144f6854317950a8e10d8d65051f5dc44ad421b9286277c35689b71e9e264a0d4c1e50b9a57aa0c0c6870d41033e24992308013197ca4b8613001215b41a5924d00b6025c10d82488013184c00480cf0ad208f438a840e819f198c32f86570cc2184c665834b09310026380861304921c5400480cf001a493408a94d5270a0c2414740cf8012060400686190d5a1aac2b48613080e481c03e80df0cbe198c32b86af0b660aec0678115249a03f472d82a50bc20e3c17a8ddf057a2c9424f8eca819f184c203861900fa037cb2b947f0cc6198412d80a70792276c07e8109019d002606f8613030201f438a8009061a06a4006828f8cc6195c35586af249a331ca6a85e1002e18b47ef8ee8835300340d440098ad2101c151800903520a3a151c2590c4d06a635686ab0ad2101c903865f0cae18642d982bb249a396c2f085f1071e18f46ef8b25093e3c420c0c6130ad21ab435580a3030200a41f28715080d060630985692cae037c4ed8715030206a435689de8353025472d85308303060c0c085450352195c35686630d5604541518017134653542f08d828a8b060c43d40df8cde021406f91d1134a02fc2a28631303247046179269014208ec9b74631a6de18c435880df23a2269405f854500d20214337873113b60d24c068e75274a0b2ca6f92808c631cc49b780df23a2269405f854500d202144ed8349301a39d431894df248518c606f91d1134a02fc03489db052e1a64042980d26de13bc09587550d9915162a28543292e5d844ed8aa50059) (ReplayFast.packedGroup 6 0x13249db90d0809b14ac83990cd21a643541c480331f6e11ec02689a10752436435485d5139d01360198fb7000205440a38f6920a200f4044969503f100ce019804d219e3a5474b80f321a6049c1d490d90b36038a093c04d219e028c08881090a5610d471240f3806600a402691d3219d00ce0938032809b03cc08890d5009a43341bf80a30486434c22780f9029103ce21682b921a2106c00081272ee63da402690cd07de00d4189811121aa0dfc051850b090a389c99587790efa12dc36f92030ede0cf4b7e84a920a20a1c05f97af01e6050215cc001024e5dcc7b4824321a60d7c08890d50146142c07c9007090a0ae47e2852120e60e6cb9a905087372b8cbc242b9824e044486a804d219a0dfc051850b090a389c3be92030ede5bf42549051159e02fca2541498292401a026c04d051f493c869404d809a433c121c11121aa03e4084900711ee41ca026c11121aa0c641ce80f9200e0a3cb7590d3009a0da20aed2df0e4504b625780a2824f0e6c051812d1ed2049c1fa90cd0486434c0ae907302b641440b5850b028a0664393872d0f2a4a2c391848f071214ac25182b9219e10ecbee42b98572477c22383e921a1128e0968f6902ba41cc0ad905102d6028c285814503321c9493f84b72df610b215cc4190826436c8688e0d2626547c86590c90bda3902093c3f5219a090c869812d1ed20574839815b20a205ac051850b028a066439687950e4a49fc39183e702224354295962b071217d422390cf0832436c70693132196432472082b90bda049c25b9206848704b47b4815b20a205140518001022243541218429074603e4803845b017a142c74a8e9707f61014868851f21ae1304241841d20cd090e08890d507ea43340968f6902b641440518e951d2e433c1bf824307f6113c20290d10a3e435c26884811cc1090e1fa90cd022243540968f6902ba41cc0ad905102d60514051850b00023a5474b81990e4e4a2cb5190d7048610ac22d83b72e110fd6927812d1ed20574839815b20a205ac03081450146142c86982fd219e015420a875885fb0004be2415787ce0ff417e8446825b04b41fa90d30146055c866811121aa051428581950a5611448678383082a10b40b697e7090a03a43914451873a37e21fac157074b433400083ad2f25055e0ab839b82224352165c42925e9055e2168035028a028c28582cb090a120c86790d70736055c83997e70e4a1bc403983e707de4e8c868439b886a00d40a280a30a1641440b980bd07360f9c03986ef0dea04fc39481252fce12dc37490728737414405e8173006a05141fa80730dde04fc09284b723be12f486842cb814600d40a2839b0efa1bd41658de300e6433c86983e7085200041d1845a87370514051850b24061ca4b7e97e720a2055c83942cb86260dfc01a850b2d425a8c1b190d321ae023c2908e6920e506ae0d58b3681d31b5470e8363002603a215dc43526f6062c28090d0851f120c6fa90d6809b00041c490cd009a016a0fcc1f90811086e28b850f20e6482486b4149890a0da2096c10920e5038e31c90da818f4c34096400387e65b72000c4a30002435c057907302e202c4869851300060672060c3f327fe378a001c00121ae05c405890d30a26017c20b872308a21e1402a90ce8003000c0579073051e02a47b48001029205448288fb7019600ce01f80e280070514000c001219a0a3c0579073018202c486980a91ed21ffc6f14001851e02bc83980c10162434c05480431ed2017c00090d528ce433c02a8415000604447db803125e5000e0a2814902a24144a438fb6800302a47b4828f015e41cc06082bb0162434c04a8517006605140a4821b20a24344bcb84130e720ad4165800100064bc4864403381523da414780af20e6030405890d31a961cb43ca80c700660c6418d90cf21a20fb42fa40c78162434c0579073051e030428b80a91cd23da2060c16f02da432c0639006806702a47b4828f0cba19a40498e951d2e00cc01890ab1f6e0304b33421b82a2086a1abc39b093d0bf620990d08437086c7db428f8162434c14790cf0c7a18fc86d90d907523e1a147c0a91ed2017c0579073051e435417e80b121a60d5c86683a507ce0fb4868831b2dea2fdc25b9051029205ac2a29697024a3edc05e842c8a8b105402a9256874b02c48698415015e41cc0548f69051e435417e82bb0bea1e4c3c8928b26521bc472b8fb7074a00141b1843b890a10b607c9006874b02a47b480af20e6395c7db809500e60e940a28149096e5ebc8284357815e41cc0548f690162434c1f985f50f264a2c3b896a12d26401c07c8fb6851f0bf41ab90cf01523da421690cd0162434c1f9828e885b0ebc1ab842d219d0a3e05790730162434c20a82bb2096142c22387910de20a3a1d2c0951cae01cc9ec843a86af0bf405890d31d2e3a5404c849f074a2eac70342fd86ae0bf2277d0d3093f18fc86c4357a1ae02c48698513093d0bf686b84ef219e02a47b4849f06ae017c02a80b121a6105c15d809902e238b4796878f254a111c1f383ed07e6434486680430c7e43641d882fc8a7b18f486d44ef88a2128e0548f6888a3114424fc0af20e5114602f80b121a6435c20b82bb08a238b4000849f0e72434224fc0590e35114615d80b121a61e3c22383f307da4334868839d0e350aee05890d30132)))) (q (q (ReplayFast.packedGroup 6 0x22404395d31db60ffc1108e371c9a32d200ac07121a643540378f690026435c21884c9276243341c480331f6e11ec01c818b000201b4053808b200e02dc5f687050e1a1cec36a87752d42433c8ef97bd07ce0cec00a808f308a056483985172ba9023e2f682b5045e087c864408b80de3da400990d72d2a056483984c924be031421893b1219a062c000806d014e01c486990d5007a022c1f383ff011e574c1178b271c6e302a047c38900663edc23d803906220c8419d90cf0ee21e4c2fa408b80de3da401e801321ae132492f80c50862062c036965107c24c7c7c7401380e2434c0378f6921aa0ef40198fb70a1e022c0fc815920e605c404781990e4e4a4c3d196a5200e061c062821d219a0ff4108801300da00040b480a6843b143c0b881990e4e1c2439180331f6e2fb4003800b1c5907e6045806f1ed201c486990d50a1e13ac0198fb71cf20ff4866847b138e47a44c6408b80de3da403890d3007a4354287841700da00cc7db8001028a39e41f383fd219a00e423d8389088e1e4c94592930ee21e8cb5196a506760d0c25590cf200e0c44143842f1cee2e04af28cb880e301bc7b483fb00e2051473c40718116132c74b8e95000201bc7b4807107f607e4b018e7883f300040378f6907f6497473c808b1d2e3a54000806f1ed201c486b83fb084e435403681592aaa41cc0b8808f02d30f7c2f6803d2ca200b411181c121920874a648196811f14440198fb706220c6c19090cd219e11ec1bf84812f85022e74b8e95000201bc7b4807121ae0fec21390d500663edcb4793b123be0f740ac90cd219e0c44839847b06fe5d22038c3fb0992062c5fb94950052007c2a792430116183c771851f259101be86a80331f6e01bc018808f20e60544038800321ae05a482884c90a06433423d81f9200e5754285937a83f3059cb4a4169811e41cc0198fb702a2000c06c870903f103663938168811f023c19091d3011e0bf4217806f21aa00cc7db90d30006053482880fd200e1c6c06c90d727465ef4264902d23e9036620b84830485023e04790cd02920362047d0cf21aa023c07e900700663edc0a080d904c71cf486b408fa1aa0dec06c8149076e433486c808f02ab03f4803408fa19e0c4c0198fb708f60154018805f000202dc242814121ae06140aa93b906ce023c2bd96231a921b6c69887110e32098c86486df0f4a071419f85b9094d055623d80310ef21df436f876f0676137c2524141ad4a4814b5140d980663edc0aa800280e300cc7db90d502e2054428880030332052439390cd25165a8c0a040138a1e43440198fb7085e433c24084790949000e86980331f6e00c403886f325160aec86c80030086036405c905100d202dc80380130002016c07e837b075e0e7483990d5219e145c734841506ca05bc0b8857b219638dc86b42bb8006000473140d980060004be290d30576000c18d80d907ce010c1cc835481b3434c86784150006036486a82bb042200cc7db803100e61bcc37b87090f2a036c223849106d20e661d8849e84230e0c10890ce8577036400190d300663edc018800121a20fb403986f30e12036c15d837b2f250aee00180331f6e00c486990d521a20fb403986f70f2a104c000844709224f54be290ce81b3000c86980331f6e010c1d7811720e6041480380d9219e105415d90d106360e640b694211bf90e66869850b0a26435c9bd9051088601440198fb700624a8215dc16d07da14546fe40d98006045c8398105200e05b486980331f6e519c86b83990a2643441f68dfc8007434c0198fb7006243346f186f30e12000c1c490d507ea11f406d4003a1a643346f186ef0ed61bcc38483f300663edc018806f07364354001847507ea036421690cf074e013438d836921a2102408b9405196e267c276815f0576435a216cde30de61dc494586ef07e6017c02a83132fba280419e86cf0d02078c2db826312450fd60198fb7016e0c22001cde30de61c2401880030026036a1cdcde30de61c2423d8bed0026000a1ccc3990e350d5e1fb82168487017c0198fb7016e05ec93e418f87ce0fdc1fd818f219a3da437a86f100be1ca41ab90512f9a090a1abc0331f6e02e4bc284d518f1090e121818b09924c8a15cd66b200d090e867805521ae3f140b88f2c842f109c00083b508b507e60198fb7028e02e486a8bed029243320c7c0331f6e0f9c1fd8e571ed105a60b5819682930c6c02183ad28110506be690ce824f5a8c5398bec81e702dca0640e38902121c18490d4809b0134869831901c656f429e40e386ae434a026c04d01c605a4866850b21a600cc7db83a70e364344032841307d2045c83981051bfa401c7b48051042e05143ac40e3809a045c86680331f6e11f48699073009a00cc7db90cd0072142c07190d702e20e9c38d90d107d237f47b48105200e57540a2821681c70134285830920e600cc7db90cd007257540a28151028e3da48288217086a3cd2026c0331f6e433401c90d321aa11ec1c4804d200e02dc07990730a5605b421a8f25028e41440c580e281e706bc07990cd21a643541c480331f6e11ec38d90d107d207e465840f3a19a434c86a838900663edc23d80390a160ea486c86a90baa12ac3d086df228e154c895404d81fa433486990d5071200cc7db847b007214ac21a818f009a0584071c509096e) (q (ReplayFast.packedGroup 6 0xcc7db8007024a4144093808f027e005425b94cf06d20e3486c81952872059a093c01321a2493c866800700663edc23d831506f60e8cba490ce802b493c866800721aa00cc7db847b0a22049c3cf814906f600542524149a1aa049c3cf80331f6e004c8688007249e43340929051083a11ec28883150002023c09f84f9094a1ebc1bf9329219e0f142149336827f061c27580131d2a3a5c2409215219e10a46d88377064649d4266940a824f004c868924f219a001c20e831500021b543b587ad2d460f1427c90cf07ce005496641258172051c2608bed018b1c7cb4b408b81c6001a00ac3a3076a433c24090d4800f435c00a801321a2001c20d90cf0826434c20f90db011643540198fb7074637e4866847b1c0e3e1c3c390d90baa333a047c033032a0472045d0d506f637e4866838d011d001e00a90d7000e031404590d2818b0e9406290db002a4354003837b06fe0e34867808f9f0e4362003c08f002a435486b801321a200cc7db8051000e015480390cf024e434c22890cd08f60fa4092412780aa433c86a80331f6e5a641d190cd08f622e2047c08f219605bc00a90d50026434403280331f6e000494c87850ee21c8c0938f69007a04fc0a2808907ce0674285851700b6434c3ab83ad219e5a4c866413f82de004c37e90d0824f05bc0198fb702a2065a062c1271ed2000c0198fb7018a433404790cb02de435c00990d100ca5a6486780551e5a1bc47454127818a433400a90d700023a5474b812706f6022c869842b0ff6100c09f4127818a433404790cb002a435486b80011d2a3a5c22890cf00aa049c869842b0ff6100c1d6813fa6ca147c22c412782de004c86880650002145cb8787590f2a03660a281571d4d031600a90d5002643440198fb708f60314028800700aa401c86780e51ed2036409283e921a60e8c45c41258026434418a80331f6e00e419d876d0ee61dac38583c501b612dc0a28147299e4142072c3ef0f05031600990d100ca023c865816f00663edc06280d91ed20fbc7398f2c81b30dec92640c5802a435404790cb00264344032816f062a00cc7db847b00724a6475987710e460cec1f383ef1ed24afc73c408f80663edc00a90d5018a433423d90d700264344000808f21b6383471b8f6900d20fbc3c180b920a1023e06290d703220004047842b2512004c86890c90bde433400080d9076e1c54855925b0e8a052c99b8f3e81b318ec86c40c5a49e023e0018f6921a6435c00080671c6e14f2045d0d506f60e241c190cd1bf2433a00ac0150116000c038408ba1ae0054000819a80e349347b4400380663edc0a88002802b0ed41dc84ee802700547b4807120e600cc7db81510006004c0c78216802b0054867818d00250056038907301160fec86980331f6e0054828806102d6051c20a80550a2a1d6200ac0c515be022c1fd90d3002a43341be841500e241cc1f390d70a26111c3c9928b011d031604583fb21a60054866837d082a01c483983e700663edc21883cb21ae03140b885130332111c0a281470f1e414488494cf200d022e0458071002600cc74a8e792ca2036428d8161069a132478540d99cf2022c038803326f60582045c07120e6022c86980331f6e435c0b8851302a6031600980c5031a433a062c015219a1c9c94590d7011f038cbee408b842e004a038c117002501361be8415281a121c38c877f1c4d005600980331f6e00547b4804d00060544037c11720e501361ab8012802b01240008013075e016a009c06f1ed200f40388013219a0ff41ce888c802701340a28071064210bc0099051002a435c0bb80331f6e02e40378f6921aa2fb43828e1d027e5a940929007096e0f741fd90d31e4a022a026c07100de3da401e801521ae004c82890d500663edc000808907f60ff486990cd0712143c23d808f094a12ac241868f009a401c4ea80fd028e41ca047c0331f6e02e43d0879f0e0e38745f696a5028e023a038c06f1ed200f400a90d721aa00cc7db8001219e1204038808907ce0fec1fe90d3219a5f74ba1969280e3005486b90d5219e12047e280331f6e004c82880b900de3da40a28127219a0ff40a490d30422143c1b49067076212dc86c984f0af616b499a8d88802b00540378f6907fa43341fd90d307ce43540198fb700e2433cb49876d0ee21b543c996a10bea023e803808b81fa41ca038c01500de3da4038808500663edc86a83fd219a11ec01c83fb21a60e241ff83e70026414405c8321011642ac0478bed13421c341d4877521b215541a1408fa1a600cc7db814720e6061404783a9276a14f2047c0331f6e051c83990ab21aa433423d800121b215d473385550baa35b2045c01500de3da41fd90d300020a9c24f407180de3da400a83fd219a000401e8087028a022c83983ff1d2a3a5c35d8523014500560378f692ca201bc7b4803d002a433421880331f6e004c82880b900de3da486a8001011205145f68705027e022c839807107c212dc092817302a9022e0198fb721aa004c82880b917da1c2406c40718c1e17b40a280e508624144036803300023a540b0834d25a206142918223219239048658e371b7a422200ac431002601bc7b4803300023a5497f96cd1d4e05841a681850a46141a009c06f1ed201b4000801321ae10c4264818b014e00540a2931724e6009c00d80290196) (ReplayFast.packedGroup 6 0x19021c6c6b70499066ebb0819a818b2814062436b8d5a16121b3d16f30750d96a2b90f486af172432042b98cb20ae21a1c26d11110d067a19030867f069ca9f433b8a9a26b2198c54122990c8e3148f32862319bc88343098c1e2b6217ec54b1b5108ce119802085d719bc8a942e184b22e6215dc10f16410ae63288fac854f0ec48bc428f8d8e098e76f84b12ce25b4c29683b71b7233bc00d946884930ac454842438d561ab44d1964281c709a4071951c80131ac4004421d8db21fc437286210ea65374ae084e10421086e10d81ad043a2e3a10fd4ed0145087606f8a1e84372e142718b86842f175436c41ad842e2e340d68cf903f359c405141ad99f617546268b0503f22ff444880d1288206b4926816683f3085c0fc8b8c842f332410b84eb04fa12e467c84e51352086c48c8cea843713c467d42179fb20054675827d042e0b5c62684b919f20ac47944217999200546758c4d036a2c1467d922b100248d408c8bfd2b164f2474941f984d23f640fc82e7189908460be84171d3507e6b408fd283e70864093406f8d3e1a1c3058fbf00dd078e1a3886a837f083c01b419b81c650aa0cbc5431e9a07347c281f3236e4dfa0cac2971ff5063e2e88b9a831b3d84667418187ce2b3a0bcc5db030105de93180a282df069c03b416b9fce24949f141698a821fcc0a58fdc827704ec72e4157804600649a381ea82ab258c13d415390aa204a0a5d62d0add05268308b6320fd051e1348fb2827f494475b9454826f0bac1864127997a55ca092d5612d66602a080c61d0c2a040206dc5491ea102b60b18045015a036a074c1912fd50396c1b81dc81c7150c8f381e703d25d8c1ed802c81bb088417482d081b319bc30897c92a7247c41738139026e088406c90590692168206cc611003e0d4404194971ff645542a085e8818b1844356866f01be15849c9801704d24f3c9f7408f8baa55c2045c453247901c630e940280df15042b68ea915e9012604286991e0500de33a87a70b0500ce5ea861b17b100a603f82488027423452b801314ba1d2450340158a16028a009ca5d0b92295a003c5cd13e9000e6b493a88003001c17e800321aa00048698007002643440198fb7219a00e418a838907d211ec19d93b70ee612dc3b78015075243642ea84ab0a16086a00ac0331f6e433400990d10002434c1f4800321aa11ec1c48fed1961000e001806e8003000c8398117249e000c839815521aa433400383a3000213a4855807100663edc05b80510026434418a8039000641cc03280290da61c4400a40298026434418a83ef00663edc23d8039006e0d0405b800320e6078c06e80290e0900de0198fb7000641cc3b680299c3a0056b528262800f000c83980fd219e000c8399007000e401c867801521ae05ec0198fb7016e004c868841b00ca49f200ad0cf0026434418b841b200e0054024836b00521c4499483c70bda00dc2bb862c806f433c00990d1062e106c803801500920dac014871126520f1c9ec871707865a6c1bd800121b64da431284e9215600dc25e9050806f015400990d100ca00cc7db80b7062e00dc36981c1000641cc0c2841b26520f1c2f693d9096e000403490cb02f2022c04781bf1c8a1474869838321a9023e0198fb7006e1bc40019073028a05640398f6881170b8415a81ad24e501a616496208053004c86890cf200e0054024969b06f60c5c20d80331f6e02dc02a806500025d54a0696fd2e8209f486b9051219613a4855803700520f1c3c486d7038a3ae48644029800201a471b8013005101260198fb7016e004c8688317083600043bc877d2652480c1e39755281a5bf4ba0827d21ae414486580691c6e00a675c9368802b401c00990d1219e0f9c00a90cd07de3da40198fb7016e004c868841b000641cc01e8e79284a045c0a2905121aa05cc1bf848517da03a43824015a00e0a3c1f3801321a2000c83983ed07d23da48668049284a41440b990cf0026434400a929322e100560b980331f6e433c00190732c46001e242811721a9000e00a80031ed24934003801521a6144c00990d1083a00cc7db837b0052433c04590cd00720c541f484470f260e9c3b8969121a9022e014839d219d00a61bd801500063da400390d30a2605c400990d100020c5c01490cd075e435424087b10efa4a2c394879301b2352a014c01321a20c5c003801521a6144c20e83e9088e1e4c045928b0f61005600a83b5002a493c866800702e2004c86880331f6e00a40478f6907de395c07186f309da4a4cb358308811f00540038171002643440198fb7018a433c0479170818b039400a40298052005400990d1249e433418a80331f6e001c20e8171024a3da407290cf22e203149459329078a0cc4045969a81cb000474a8e9701c9049618a83ef1cae4d4c1e240e59b62007c214941701b710149b288c6818b004c8688007083a05c403280551e5900a60198fb7249e433401c80070026434401490510172051c26080c501b500a600a80290611038e1f78dfc8053005407185250a1600cc7db924f219a00e400990d1000e10740b8806500023a5405b95d501ca49f40a28f69090e433c6d88029003e0c8cbed80893032021a071c015002643440198fb7000e10740b880650002117c21490cf00aa4a64047d293020a038c15c4015a1aa493c866801321a2))) (q (ReplayFast.packedGroup 6 0x3be47b68f730a520df425688c3116d01a6b6b81f50d8e0d740d9812900ca017cb6b81f529da08fc7b3866d0d8e47047c9836b1f2a14b429480b3034a4b2c7cc82cb1f1212041078f6b03a601a46f08f828597019402f82cb0c763e5a1b5c05f00ca06ccb6b81f529da08fc7b386c70252062c02f8065041e3dac0d78b9f0a6202c4b4e41b3adae07d4a76823f00c2017c1b581631eaa06cca46820f1ead13be77c952308da133a276c6c72dae07d41ae41b383660694b6b81f50d8e0884968925d09810daeb6b81f50cda1b1c8e0836b02663c2c77c84c186ba14a21b5d6d706d60f86264891886bb12b41ae436ba9be53fc92141f580ca017c03186af0d5a390c0fa8de906d637b20face4324d21ab4357808525ba07d4034823b012202941f041f59c8607d403280631c423ac43e898591d6912f6128883689731b1c0ac96d3173e39b2128c13904a10daea7f836a86bb5b5c336872b23820d7445d88f511da232c76183330b961eda1aec06500c6138c45b88d706ba236a254d47f1c85094647c825109ca209a128c84f014612a44958ea50ca623e427184d711ba242c1288f1a8957183c114900c895321a425282d700ca018c254891d1d861f4c3af946f11260b9c49788790cfe526a254c84f01461b2c7d280df1216136446e44a79d4a195476d44a58976028a251c80d09ca217a24fc5932b9511e62a982ef8d1e004a176c2ed05dd11de035806d013a027c99d445188a207c222fc67f0fad115e042845727b51166914824c88a300ac3078551044e10ea221c02d2bb25cba1d5c06d075510ee30198330c0d10ce6ff8e010d7510b60e5987487f738f416742b1849e091a09cc2b102710dd60298784861b0b6447f42fda726028a106cd33048904ee1ba83770056083209cc6c9014606ec131408f9c6e0c3201dc2fd0276028c347803b08662eca01dc48f014600ec047813b027237942278bcd15310bf609d808f014600ec23b84a1092a0da422782fd06965464a6a909f2d9e06bc3a095d302c203e40879011223641e447b911685fb0bf424a80a3091e00ec2ea8b1f1b221b643f887e90dca46c44b342fd891e028c01d813b092a12841b4844f011e175417e8bcd15290bf623c847726ae5274c33413b8baa04ec17e83fb09c6125468c93571a290fee24780a30076175417e86d90fd246c43f886e507f6259c14243fb891e028c01d85d505fa1b643f491b10fe21b9409d89672ee235aa17ec13b163e5dc4c33413b814600ec0d7808f0baa07740ef813b30ce5d3480082fd05fe125433b92b12a810bfe6a884e31a350bf6099826902c60b4c11e87ca827707740ef80a3007606bc04785d50db21fac91a8139050a09ec97180d108f24f2460c4139814600ec2ea86d90fd246c43f886e5027218745a295d0811f123c051803b0baa023c09d959320e210b434981af0fd61fc491a87cd0dca0fec17e844f12221d04362808505fe35f424a8d5485ff0d2ca8c843123f6539caf742fda0e2233468481dd2ad219bc0ef92e304ea09ec12e84791a0a305437f86af05fe34847eb896d0d16177417e847087f7175400b8bb51a1207744088c4b2ad104ee21d84d70baa0fec09d86770d261fa48d88cd309110fee047843b0272028c01d84d70baa113c3a084eb07f6085c798869287f710ec26b80a30fd61fa43e691b107f6574458f43fbaa3253541de83fb071e4dc221dc4d909ae028c3478bb31a1a10ce5da8c72811f00ec051868f011e2ecc21684d709b22a246868615010a113c3628740885b360424a8d58811f1754047847709ae564cab8408f811e1026bb895688277151c6a2408f8a6e00ec2ea813b081219dc349808f238e1fac19681df0f9a2a9a204c1011aa104ee53f85d50cee1a4c3f491b11532334c540403b807604ec10ec9d3206904ee01d80a3092a126c10e84e709b63f3409d8d04843b271426c8fcd136604ee5da8aa880771a3c01d8bb3007604e6051848f0baa37943398139002e1b2c36881bb087a3e3429641399bca18741e082d70f1a492a01dc1390cee125405185d5007634446bc86930fd604ec6b7977112c104ee3e6951929aa0ef49b989fc807704e424a80a30d5a175401d821d081226e430e842d042e04ec9fb87f111a612043df853b27f510b600b9789163104ee2a0866f0baa1a2c9fb84eb26ba04ec013801b04da2612204c495043a0dec204842d11da27244758210885b0deca6a88ef1396208c10844098baa189429d8408883f2ed400b44098cee085c9fb87f10902554210ec37b0baa35ac62488f311ea27341f394d5043a35c201dc139145e085c3f886e50fd61f343dd8677092a0dec25b85d5011e4cc401d861d19c104e61bd85d50272275c204841f13b213946a6441fa6ae270c47388e5042110264ee84e51aa104e605181390812455c435861316311026356844f17e24a74bc49032827704ec2ee9156827704ec2a091568273028c247834b159e312468885690aca187409c813b1036139c468413b8d362c6209cc34b159e15a42b5846f122604e409a85d527ee13ac7b1813b29c610cc2958115228110162e482788807150c3f297cb1dcd0ffe375828487f717541c793f71ae90fd614b903087bb04bc7bf870f0c1a413c3f38602874b1a1c912439981be0a8a108c5d50db218743f884e10ea64fdc27386e50422) (q (ReplayFast.packedGroup 6 0x28c23e92632a9636d2028cce9066a172c02881df154627443988d2680a319b4924805080e719b4c288051985a028c4e884890d8e3e2a017cd4f1bfd006619083290b6500169268019012a026405880af226601cc017811101f2002c83f901702da014489c85171f0203ac0a281492f5e1c6c25b912d08260fb479693290de20f14002807481d705b4734803512ea447a017c01900e602bc83f80b1249a3f2407580f3202e00bc08e40f39f023f2474586f50e5244cc08291390a2e352c0b8913d1bf21c6c88f8389196501ce8938019016244cc057907f249a01cc89c80f301f223dc80b40f3a0fe145c7c08fc901d63a2c37a8729033d01ce00c80af20fe041480b802f82da06ca00cd24d1f02016cbc9803f223e3f24039913d0032449c07986f3005e44e408b8e8b20fd00be189847b06fe0504ba4901701fa41fa00cc073227a016c01f802f00365e4c92681430032447c7e4913908f63e040a680fd202e5a9438893290e0e387c830817f027a1c6c25b912d07de0c5420e83c4829b3f2489c8f8120fe03ac0b885111cd1050e039913d00b600fc7e49793223e007c00e924d1f02045c07583710e36474c0f7912d2266050c830401980b6007c00c837080e7016c00f80731bea449a039c4e9249a5e4c02d801b003e00fc0a680731f92447c85e81e1226605cc89c8117169a578a0b9c47b06fe2bf40f28a61278e06b20a6cfc9223e3e040a280eb029a045c07e818520c244e480b813d262e12dc89683ef1bea449c1bf8485265501ce02d801f02e601cc1b8912680e7016cbc9911f005e006c9268f81062601cc830818b027a4c5c25b912d08360fbc5d883c480e7002c9268f8100b60074bc9911f007e3f240f0913303ea41fc189817309d242f401780b9030244e408295e3202e0f9c748807304fa1bbc0ba81c322264a140004181891e11ec1bf96a70f0606044d741f5822e5c0c89c4173886a10ac89381e12265006602d803f1f925e4c88f924d1f02051400c906102be02e408b80fd035e44e480b847b17da05cc9d68705096e3874685913d286622aa00cc145014a016c01f8fc92f26447c27490bd003200749268f8103de449c0f091330252109c89e912d07de03cc379945881e74a2c94996a322720414079901683c3002cbc9911f0626015402d803f1f9213a485e802f249a3e041f98de306fa1bcc1cd877122720cf4082900503c202dc36b41ef80161044052911f1f0210bc21b8435085244b48a0913d226634a418a8de30dde1d843b583c70bda512411d82c9056a444c0be82e506ea09f4127800083a71164c4341b3a49a04447c092c128263f220d2c23f03dd066e8a581dc82b71a24ad8415998de31dc8328c70825310ac8b940b3810a591a034c22917f501962dd952480c7034402440618a923d3202fc60d079a0a44300405d83365472005c00b00ba4cbc00586730cee241202ec05f00ba1fac0348065001601dc3f491b1184602cc43a891b124219e4030888b0452056403182d730e6129c042890f09be235a031c6c1292604a2030c06100c60b0a0acc82109ca23b2094c6192e76208a06cc229055a100a059c06901b25e240514065801601dc3e6806500c617dc49080b30d96245c26f88e301be138441540b381b24d22034c00b00ee1fac6118845106601a40ee8831107a51bc27284d7106a2024062884080d31fac91a81df28f620c202ec7eb0f9a017c02e8ec3184602cc0ac8129034e5d1403441298fd601743e68ec300161754611812902b6308ca3788830146308ca3784d7110e002c75286530ca222548ae84e310fd056e3f58c230f9a017476181290016175442f84d710c6028c75286530ca221b48ae84e310b9056602f805d09465dc40054129850a51bc44740d98d5607d425440b38016212c0b7883528de20c202ec7eb02b202cc02e87eb01660664142405d8fd6056433787a9184651bc0ad81a5034e518c425805d122a457c094405d834e002c347805d09be135446d80d912110696611946f111e066630586ab0cde0bf20adc895034e24b2059cc23016621b4a37889505ce23f427284d710564fbc486415998462194a37888b034e246c059892080bf017c41b40b3801601940318ec1042d017e0ac800b00ca018c0ad87eb0fd21f348d888b30bee22bc02f8b4b05ae0f04a4980b280bf056c3f58c2300bd056e00585d50d2619dc44f4159906e21bc005801700ba056c45483c90eba017c8148897033605620adc00b10de19e400b82870b9203ec34988970fd6308c02f83bf02b31364452412980c2019448484c31205002e0058251102e139444d40b3a2c2208a005c00b04a222c2005c00b01450236357866b059e4e94066847080d323d426b890880bf21f4a378858801719b40a2800b011a018403280630a161b1c25e96d703ea4704a76805f048201a482a815b02b23ef483b84ed097243ec29881990e4e0eb43848bed21dd01a6b6b81f50cda1b1c8e080691e163be429484ad016501a6b6b866d0d8e07d48e0951f29da090403080631fc601a426484fd2c4a3fcc829806300c202cc93184ad0c5a415c82e8485071e138c46740b3adda1e72034c6c72dae07d433691c100d2056427784c080d31b1c296852f095a5bb202fc66d0d8e5b5c0fa91c10e5601a47ac873507c21cd4a8f8f6f0d8e017c0318f0b2b46) (ReplayFast.packedGroup 6 0x4e4c5f0414f89b61a2c14887eb184648d4975814f2cf63b6416b8219047200b44c280f125de31aa0a9c1df262a20fa05dc4e5017620b405d815302be267205dc02305221fac91a815325d6175430887f10dca02ecbb08825251e37c205dc05103be054c05d815f82be1ab4004894082bf18442a0805103be15cc6bb80a300460d4433782910fd6308cbc489410d1626141008239043237cc16b8fda8177139405d86ad126e18442a0857306a2000c460866f1ad235dc148868b0fd246c4151898504020bcc02d415389ae13944bf86ad014624d4bc4897680a3008c14887eb246a4b8c345854100a207a413a825d0cde057c0f3827b02a62614bb6415f80a215040f4802305221fac91a92e30cde5db414887eb246a4b8c34587cd04ea09ec323825d02a62614100984904722d3c10c9611130d014601182910fd648d4971827504f60974028976d02a618442a0857306a2000c00785c30cde1a2c35689850cd6080411c823718f60f4c4c38ef5237213ac16b84d11cee2e82028c02305221fac91a92e3000609ec13a8647001e18442a087f10dca1f342ea856900a22d1c5a789872852187421e8eab0be5014601182910fd648d4971976c800701442a0819b00061774a6a80230d16057c357826924de0aac9288ead08e20a343e581331ffd0a36337905b1ca6550a0afc2910fd648d40ef82ab25c62f842718bde80a31a2c30983668047028c2a0868b0baa1a3c01182d7052a17744c7805103ba159c1618c7b05420b2c146815f1b190a8602882a12ad1014601182950bba263c16b866f0d16175430882b100a20b2406f939305ca0a14a51896085cb150463d91b915f10b2601182d7052a17744c782b10a821a2c2ea82c918f60b2e8dc8a1880a3175435586ad050a528c02842b180460a3430882950bba263c34782d70baa0ac40af8d8d05930a14a518a18856318440068498852b1504345850d05620a541fa800d2b7d0a5601182b1131e0b5c2ea829505870a14a51853e852b1504337868b0d56182c727814b1fa20a5472c42b180460b5c2a0868b0baa5354001828d0b5618643a9853e8047008c3d582b1004655a2158c02305431ab4bc4908a804753544c782b10586037c2a081e90cde1a2c4b082a1144a008c4c242a190c2139440740238d5a49bc34582910fd246c43f886e50baa008c1008ba107320a8414294292bc2585c07f887085870ac435686110cde4e4c50342b1a9aa263c30885410cde1a2c14887e9236217544ab80df001e0144158828514e231eca5393f71dea18646c691c904d20232158d5d10976294c2798a5080a3014459642918baa4cbc33b86d91672175436c932f0cee0a442ea86970db2379499786750cee366ca6a82fe85235dc46ca41e983d2525c0ee405189ae0142128c0a325c609ec06884e3035e09448e88bde84a34b8c51a423f836a4e4c0b09269036d002e00583748423002c108423b80165e9210bc00b0eb1080e005838083eb002c7a241ef801650720f0c00b24f9070e005966e8367002c369418580164c420c0c00b25f105fe00592ec82d3002c36b402f805e3b220a0d11b0ad242e2001c141001a17742a081690006393c2b686b70d465b642ea868b278a16ac1b7931928a629720b4c68b1e320506837839d0006211c83783470cde1504afa95e50bba05042ea94d50d160cec4c28d2480071774a6a85410cde1a2c769817f00060cec0b4814120de60ecafa9729068e21449b695e5151e10fc5318fc882d315042ee81850007002c00185dd1da61504337868b0aee09f41b685a50002580402981810c165d84a28881d0296276c6b48eb7226605a482d90e9098a132ca26913d0fde41820c0c3a7073a17743c3817f00065354a8f912d074644cc2d2836d06de1a2c9a5911f07d2010446f95e526320a82001c17f0bba3b4ca6a85410d1616aca218b6b0406000ca8f8181073e0e5c3c396d90f32512455d400386da15042ee85ab29aa19bc30597612392052c001828923bd06062ee91330a8216aca6a951f073a177489694d50a825b642b6911f0f321adc1f494490d4634fa0bfc17f030106160069644830317742a09645001a066a0bfc5dd02fe18642a08ed30cde1a2c1b785a52c02060401d860b2ec2393c315814b1b8e1a6ca1b831f2a8e0a8482d84c5109a0b5caba83c11acd06061d3913882ff15040cd85dd0d1600342d5415f801a17ac0bf81dd0df2057c049979282bf17ac0bf81dd0df20d442c688c10d5e09a434597510cd608040168985019a2a3c926917d02be25020bfc68b067e29720baca0922f6479451b4173a8ae0ac20a6d73904f105267cf828482875f441998b0e82831a8c35b96d081e703cc6aa411d8d261fac91a92e32ed503ce27289e080eb27942728d5a80e703cc03a8dba80a301440798dbb0d1201cc67485e12d5a028a079cb4315465dc46d78d5d01e61222039c0751b7617640398daf2e562d0a039c0751b76176403986970fd648d40a0811d03be51ec5a1411d80ea36ec08e81dc828305044f384e51ab9050603a8dbb0282077406f8aa2828301d46dd85d900e61a5c3f592351686077c9718c2d178a324409ec2ab05ce2cd208ecaa31aba03ce06f84e513cd03ae25880a280a301446d7407582723242039cd5d09263612028cd5d00a236ecbb88b4280a32d0c02881e500e6))))) (q (q (q (ReplayFast.packedGroup 6 0x32fa100c261035a039cbbb41198cfe0b6408c8b8a83e7289c5c984bb1a0219fc16b86af0d962c2c4648a6d269206b407388ff03ca587413c8cff09561524c3b41e98862193a0f3c96501aa2b0a0edc4e51305008e30585430d1e426c2f4802280d701ac0368e50837f09bc2fe41b783b60022067c4e5128e24fc0678938804b00942278df083630974156805c80f706c490d807b273505fea2d895482ef59f45424159a8f64b8c5b24153803e494414b964c829f05ec0f0413d8d5e087a093d1512899005663f8139166600546c781e504f200546c7807705221fac91a87bb0baa049a00aca93002a3624337861322be35fc0af84d91a2d049e97193311842069c6cb4051aae214dc16a4009801201bc63a8a4f00a231c4093808d18dd049e574806f2ee231d2028c0510c4231da028c00900a207e463a4121882e05fa028cc7700120f0416b805104d2293c76d82cd12d231ca028cbe118ee01442e28c7280a3014463785d515d247940ef8577213501be0fc800880a331dc2a9857700de01440ac406f8cf6188483492d880a318842db80510c8204843ec4051882e05f4004867b0c4216dc13e889902fe0f0c16f806f0e9a014488187c502431eec0328ae880a3083c028406f8cf618842db85350f6a1efca6240378c4216dc29a8037041e4b6a004c06f188a0484638804718ea19b40048c6f0a6a028c363812718ee1884b5b8c573032293a004c12118e22dcc0fd800918ae0484638806f188a31dc50687db0f7a2dcc34186210b7e161c6344009949e18440238c750012087a093c12118e231dc5b9830d17c1011e5b98ae904be01bc0908c710d1e011a090ca4f024231bc0378c45024e31d42e98b730cf203ec55692af03be0a1c63b86930fd246c400b813d09d60f94b1c412198ee049c63a8b730cf201bc62285d30d261fa48d88017113a293c574974d03be0774a15873107322f84842898d024231aa093c0a318ee1b1c0938c6f0cda053c63996d7149d053e5b9867f00de31142e585370c3a5adc62b8a4f0c2a6064842831c824f028c2ed868720d501be0938c7500de021e36380a280df049c63a80870bc231dc5b98c690d0a01bc05192632d5a31c432e865911fe11a416b9085029e201435f84f318d65a047ff414f8f7e55e46398edb149d01be0938c7518ee188403783a518e101be0938c75010e31dc30e862118e631c403786a2824f021c00b80e503be2dcc2ea974d15d1021e637808718ea385c63b812718e2152414380fb15d2293cb9b8be1077e08a47d3903113f104f69fb923b0c325a1c84241278b922dcc33c86930fe21efc8234087810e05dc638408798de2dcc9be8ae880a34b8c5744047ad1231bc62285c70aee31d42f4983d0fd648d413a81df0a1a51442998c730c3606fa011c14b1d6d003e88281dc80070144345808d027a20e404680030046053c00786110d1601440a986af0cde1504134866b05221fac3e692350baa028c0db894103ce077c2b48197299a09ec3238c6d010e2614023840f081a114c21383bd099607cc2fc40878d5e1a2c00e8201039a0bcc043840f081a109c265812683cf1abc33785410d1609a4335846f0c2215cc1a882eb040208e4115909905e6509c59f916726b24c6c88c41b78d160144357866f0a8209a433580c52a2606bc8de81b70621053e046868b00a204f453b414789c6293a09ec2ab067d0236345854103d2014471f866f04d2079c4c2861302a61abc2ea814f027a037c05191430542274404682d7046e0872046ce3f0d5e09a4335808d059e0b340a380cd236e240420642a181be09a471f814f0d5e19bc33585d5062203349dd82d7043a274411bd2bd0ea613cc11b84e5132108de30e8d5883cf079c84a413d846e1a2c2a081e900a238fc337826903ba079c4c2813d004607748db868b0a8207a40288e3f0cde09a40f3898503be184c14887eb246a3584357868f28c245a211bc68b0a8201441348e3f029e19bc35781e903ba079c4c283e30006184c33582d3019a0c9411b8295813213a211bd5890d1638cc00685b2829f1abc337814e82a7014413486af00061504337868b00765d84972814f845261dc8f382ad2a864292028c00300460a443f5923500a2053c2e192e303be077439892e4829f0a443f5802300a2053c0a986110a8248d497181df0ae6028c14680df23f201440a780df00460a443f581530c22150491a92e303be15cc051828d10720a443f5802300a2053c0a986110a8248d497181df0ae6028c11b828da46a4bac0688c232286591c0da83fd21223cba11bc051029e037c11b86ad14a508de0a786110a82008c14887eb246a054c97181df0ae635dc61180510006037c1a8800f0cde1a2c1468a53130a080411c8219046e3b6463d83d3023e552477a428d829e014406f8a5e82a7053c308805101be19bc0518a3d0d5a4e4c51a414f829e008c14887eb246a07740ef92e3180a2204028866f0d16135c13a8c0704ba25e42358a38829f008c14887eb246a07740ef92e30a8219bc34584e309b209d44428c1504ba1ab4335846d08de276c51d405180460a443f5923500a207740ef92e30c6602ee271897c80a3008c028800303be02ec0a988c1029d057e0049788829f18442a081df0ae635dc1a8866f0146057c0a7893d00124e4c4c6415f81461844337976d0d5a) (q (ReplayFast.packedGroup 6 0x193432885af073a194c08d80a92062547c9bd8da12c06330a02cc02f023608e40ab80250cde19b415081b100b20ea41ce8e8d1de611ecba98b2a80b308e40d88d4f004a20a40688157005e19bc35a866d0d72045408180591c362bfc6e0824d048e14c4227852d04a604a473c41b18542009411c882901a2055c017866f0cda1ae47448f1f076e0ea41d88f0f1df63bc457f824d048e02a408a810304a639bc718816d016e013478e8e370362164c72442a18542085474442a1854208e40ab8025005e0ac41d681031a9e034470d82af1dd6121471442b184720a842da80d102ae00bc1dd86b5229e06ac0818e1a854308e40ab802507460e7415082b1055e18fc74242b18c7e3bba157c66f0cda11ec2aa8d6c847300bc11c8296854318fc78741f39d423c7c328864d0cda3bec2d781f2852f046c14b423982ae00bc11c83b7022a043c10f81ab1bed08e601786b50d72043c6fb82150311055e35c974b09324934017810f0236055c0128167010e19b45458a631c16124c54b4157822a00ba012c02f022a08e421c82a102ae0094bbf42a184720a8406882af011e00bc15580590206186427585d527ee10e432686551c6e0aa412b80a703160584841408f80b200bc081811b0d6a19b4c1a9757011d0abe04385d90542021c151802f0cde19b408d8f1f0bce5d2c2c98e89041e3a82151c49b1a9d0a86017866f0d6a19b435c82a1010e043c2e985eb03110a862ea82a1005e043c705823909d6186435a86b903124fdc1db85311acd0a8608d802e852f043c7054239814600bc35a811b0a5900be01780a2835319bc3fc402f8cde06a4762802f010e08e41c583851d7a1fe475f4239805e19bc3368b16805f06a435a82391da20ee40178530847306a431f8ec4835319bc328864d0cda08dc1db83a31da206a411b83b71da2003410a8e7c846f19bc3368c4681df19b433780ee84570e24043414f816e053a10fc6b52699087678b863d1e55086e2db8404825310ac094903b08b908062db863083eb19bc328864d0cda16a4b7f4025a62a19bc33686b9004a4c24567885083e715f413c41b19c623c3c7508ee11df6382c1408415047506b629880a2805f03f41d483b90212388c75f8ec9090a00ba0d5c66f0cda06ac6e081e519ea364a0d4c5af2dfd001e337866d000d065630d8d5682873c846e6413d84461fda071c615010a0f3c1a2840c815b443404386dd22160df438a910e810f038c09c80a3015a038c043813d17b9021e07180870d0e028c36384b10d42021c0a180e301461b1c33685b50bb606b4c0d8c51069a292a043c087189d036623b938b01b1051e23b80d8810f021c15f80ad01c61ab410f413d8d5e53b2043c087015a038c09e89070d5a26aa09ecae5010f021c18680ad01c604f451b97ff149504f604380ad01c604f4671827d015a038c9be88ff035a0b5c7e080df0486241a043c087143e292cbca80ad01c6241c310857701c61ab49c28a6708c2292a043c6210aee02b4071866d010e051c1a686bb0c5a3b5c84082af12d5051e05680e30cda028c0a38fb10d5a4e4c5b74147ace2038a043c08701c502b6056814382862b92056c0ad035a18440a18c430d6e1acc9a48146815b02b40a18a4a815b183c30a80ad17e602b430a814303ca173462a8faf2d7102b630a80ad03e63302056c60f03620654056827d0352191430e81e50b9a1eccb0f961d02fa07220d8c6150286310a056c6150286310c07184b1036207d4071861509c6136445a8b87198a244448c81af085602b408c813317e907d60d88b9504be57dc66841f389c633420d8c60f032b138c66641758b9a606a0a1c13901c5048e03c807f169609a465e91d730ee04bc38740e38246038c2ea8195035a0a443f587bb0f9a05d41ff8b0d050a19cc9c68afd028613944a98bb7197505d60918175032b06c409180e3014606540f98c5505221fac91a81f503be077406f8a6e83eb06d4365827b22f60344adb93c9091107ce0d8812301c6028c0ca85d50db21fac91a81f303ba077c8f2827b04ea034432381f50d9606d4b17816117fe04cc90f41f58baa1b643f886e50fd61f34628861d285217cc1f58c4283e706c409180e3014619bc30880df1496175436581b5203e58bc67284d7199906c609180e3014639c44d385d50db21fc4372850b0c3a0f049fb9429082e06c440c81f50f1e61a422341b18422139445c419590b60a140ca895304222c320cac2850baa2b9436581b52c5e2c32071c0a30246038c0d685d5032a5dc45868037160e152450486ab0c1e4e4c3298afd1356457457d419595ca048c0718175aee206b2071c12303e6038c0ef80032135038e09180e303e60a443f592350baa05d40d38a4a81c7080409182910fd648d4071819503be0774a1580df19a2300cb3189b0832b5d8413a81b122f5038e0f9820102465d842a182910fd246c43f592350006426c2f481df2db24b8c071920f07320ab406f8bf881c75d840ca80e31eb9080609181f3161a000c091829115ca1fa48d8860b0cde2c1c1b486212b86028c8af8b0083e7048c2a9821b0baa06645728a4b2e9a1dec0ef81dd0e62262400441238246314a0c6c7cf100654f4be34123831a028c0f9820114e2048c2f580e714da1b2c1a682ab1da1080658581f318021b2c67f8a6d04023e940af8ce709b2) (ReplayFast.packedGroup 6 0x1ec529412980f6154c009812903be00fc39881e52ad104a603d8aed304603ca03dc0f3025201dc2a980730ce600fc09780870bd6055c03d816f050a05840f2938923e24abc0688221065a0ccc70a8d2282df0a443f587bb0baa4cc4080873282c30a14b9b8c2880f7001c07981290aa617ac0ab808700e619cc01f816f0c1e3a940b081df255e0cb4199807b16225cdc603407ba7b6115cc37807a82c31cc44aa4157800e17542a9893103da283c0b0860d1d1e0bf2097c0f3025204bc0ab816185221fac3dd85d5141e4cc454f4157800e03cc09485530d5624c430682fc825f04bc0b08157027f001c09f4161800e03cc09482910fd61eec03994c72e6e30a409fcea5014504be079812900ee0a443f587cd00e600fc0d38e3f23e20b9ca9c8219044a0884097812b2f8e112469184bb09be3692094c129033204a407980730baa04fc01f80a30d9606d4b178a9e827f03cc039803f01be07740ef81990baa055c8f2813e82af03cc03985d50db21fa48d88673007e0a144248b91014504fe07980730baa184c01f80a3000e1b2c0da93932c5e5d92094c00701e601cc01f81290d9606d454e8ea50baa58bc6d54129953a04a46138da301e601cc339932f0baa1fc43f486e52362055c0d3813f1781055e0798673007e36ac47d88492852574468f82d7087a13ac246413f967a03cc0398673265e1fac91a9529285504a659e8a9d01e601cc2ea80f3007e1b6444891e50fd603440ef8c23009240f202cc6d90fd6308c99e80592e3903ce0798d24803f150c3058e0308760c6c1eb801f027e3ce208ec269197a0b34167822f0256029a079c0f31b5a00fc06f8aa081e703cc2e680070fb201cc01f811d154218540808e750e624f6c6db83d1079a30fc21e83f90c8218640948ff50446385402583ab017e269429380a2823b0cb408e8c2b30a22d02066c0070d162c4c54780cd02c905360d194e882531864310814c823b2a84039803f010a0404c398db681e7036c5a040ef866a021a03ac1df033500fe554803f128101360039818807f013401f82ab1a5500fe051803f02be01d44ac84e7162101d603a8b7f0146057c56781df00e619cc2ea811c807f03cc00380a30d9601d45bf82910fe21b943f587bb00e617541a6803f0c2a0d649c9828513c630a4a3f86370ff9036e0f2878a80eb028cb38804d8272013403a40598c32036a026c94100b2028c0af804c80b30a1c079404d936a341427389c4807f2b3c7b8902e805f09f41438c7d132a2bc491c8046804b16f44334007809a00fc012848f000e19bc328864d0d6a19b40178115021e016429880ef0752178c2d981ab001a386a077c02f022a009424786b5021e0164298866f0cda03bc2e6863080b3013401f8025000e19bc35a866d0d720edc1d195592dfe3c0471c8efd0311013601f8025091e1ad402683b701fa06b2026c007007e19bc328864d0cda040c07e8ed101465bfc935821e807f00fc927866f0cda5d440738237021e021c012866f0d6a19b435c8ef303120dfc1518f01209a493459f403f810e0094337866d007e06a4ba880e71de60e2478b403f800e021c012866f0cda5d44aac8f3d1e020e0c78b40258cde19b401f85eb007e00941dc81031d9100fe003803f009a0ed4003821d000e0e9c0fa403f804a0414337866d02510096337866d007e009402c812981ce3c7a02cd751004b001c01f8f2300b20edc0124059807e001c026cf230c763c7a01fc03f000e19bc336804d00b2556404796ff01df001c10e408f8162146472a405987725d42026c03f000e19bc328864d0caa19b435c83a72832519c703871b010e146430084070236044415e80590b320a9400b804c80b300fc003864d175a0034926808e809b413475e403f807e001c35a804d0236045408782971e4638c478e8e6f0a5a02dc212875703de121c702403f800e00fc026866f0cda01641da83a302ae3c7a02cc0ef007f013405883b70e2a19bc35c924d00b6093401f808f0236045414b8e891bde0164737408f8d72093433786b51d9239f42198deb022e397c02cc1672e9d0136337866d011e013402c8129000e19bc33683a71e02055eaac96fe811f001c1af808f2ab2055c7918e311e3a3c7c24385790029055e0478129075e046c0038ed51c463b347688ebd02f6080a094c6b50cda12d408b852e811f19bc336804d00b30ee42f5404d800e3c8c012c63d1e1d001e01781570206046c087808f000e0edc1d483b11c0a009414b8e311e1e3bc478e80b700990096017811b021e040c0478157000e0ea470283b7022a1ad429680250cda39ac71a8d8a800f001c047802f0d72043c08d81030d6a062478f8e391c563c9a003c02f00b219bc0ab864d011e045408d86b50a5a003401286510cda16d400383a30b5e07cc1008278800f16d401780590cde07b40878115001a055c01286510c9a19b410f96ff228e46bc2d78437073a058409491d1000e03541098dfa82c3023c35c866f00b207b40208e8708b2101c0b08e78811f00bc35c80590cde07b40208e87021e116408180a9261a045400681570c9a195471b82a9011d058602c8041005e3a1c0e686b90ca2181c08a866f03da043c0b084590152516c98686550ca613349ac80a704b20a6a094c02f00b2045435c866f03da0104743810f08b239e40b08157001a))) (q (ReplayFast.packedGroup 6 0x34d210ecca11562289c08ccc331bae01bc6e981b516a204645358bd0840b4f2401f4203826608a41df82d10c3e3abc71e42019d4627d20fac4d9007d07ce2ea93f683c31abc0e1c0a3037b185405b40f3a1f224ca032c0a3038631f457581bd18b2294407986c7009a019207dc63d298503ce8198c83038631f42e88aeb11420024642952b0db229443f587e90f7648d461187cd09c646c462c80fb176e320403180f317c5018e97192eb03be018a0e1ca51037a316406f9032837b138c00441b18f9a1eec29b82d5271901960f28c8517c65cdc9718c830e9a1ed4c28800901460cd4032808724c60052003c007047d06b600391008023001c00840c7800e031a0d5c007069906a6003915e8337001c8b4418d800e4e920c4c0070b1505e6003901e82df001c456416d800e3e2a0b0c0071309055e00397f6822f001c5a44111800e5f4a082c0072f91032e00391c08193001c9ca40b7800e4e4a056c007186d025600391fe8123001c35d408f800e19aa006c031001a1bb44b5400d801e60fc0078031001a15a4002400d800e003434b87f10f02003c0ef80310d1e021c0478091020a44e488e856309d20df42f48095224616549cf950d0cd5024600781df0122567473f40918d1e003425a408f810e0e4c1af8091020a04440478fc90e2a3f0a048cb5b2271023e0688cec801b003c0ef8031010e032c08b810502221da434891e10fe21e04048800d087a023c38a8393227a405c83f8fc9084205c424380b703c1024634887f10f021fac91a81df065a15a41ca8391202e41fc7e4841502da51ec11d400d81960444082800f022e142c0068031010e02447e1823309d249345f880c9107602b40ab907d202a357cc1641578002014c0ab837d082a41e480882810385055e88b907b20263de4b6f975e8123032c08b8005001e00c427480910192005a065c00f00621a3c04391390ad21c5488e85e9225e0df489185910409032600386cb061e0c1c9ca87dc812331ec69b400f819600c400780a3000e005c0ee86112f924e4c0da915f0cc2195c32f8663007e332c6f381bd09ae3d04a2f8bbd01224c74a338ba7071e03242d940cb8062032c01f84d7014629c402340cb806207742a1800f140a4f7430c85d501960664842875318ed032e01881dd001e037c50285d5010e12840518a7114be5ec43e1400f8062055c06581dd2ec2150ca288611001e3ce41a495d902c20ab44a04161800e1aac5e5806127ba08c41448588819700c40ab80cb02c225042ea86970fd6308c2a181dd0c222f2c030821902de13945118a8d2e3a28ea0b7c94d1266016449a4161a5ca032e01881570a863ce40ee976128a218440078349019600fc26b803f0146136c0af898c8197001c5e5806127ba089c2c7802d0512261406596ca82af00c40ee815702c2005c27280a302be24ca0b0c031010e055c0b080a3000e07742ea84a1002e18440af97c909ca253413f893482af00c40ee801702ae028c0af8a2282af00ec01881dd02c2005c0b78157151905be00381dd0c22175413f80a302be5f2451d4161802e077443b815782be028a018c087025200c400483350942028c0ab95d7050e173c07d83530d22138c3f58b7118ce308c3cb81af18b2119423f80d127920bd45ef90e125ae442c8a2811f1db9055e0188151807e04d626b8008825300c40438129025f00bc4b94129802e002465184a1025e5ecca5791b509d604a2097c01709c6317c50280b28253186426b803f0dce429a018c68f01ce17ac01840b389ae00fa039c007036a3a9436586150166470404289a522be410c93481f1049901be0038ea4806301bc3478031023604a2018c68f025e01cc92696ef000a040c08a8030825f043c07381298bd6001203dc459005901ce0438007094201dc05186cb069a2a12037d24d0baa0014081810f022a046c01d80319f4241047f490a3006205440b68e1880a313f409a90a080931b2c051403f82520124037805116ee01ec043803f025e321c36384b112321e74039817909d610f433f8da7191504be0248129025d01be003807b010e04a4644804900de0cd40ab805116ee01cc33f803f0882111462d8c870d8e3e2c5f282d9183a32341a68a5282af04a46448129009201ec043803f00de0cd426e8c8712321e743ad842b08b62bb4094807300f6021c2e58765191a00fcc288be5286a294a094c139009101ee02481390146012403d85e1095a3ea4b1c407b80e6012401f81290146498c09c807b191504be26e806e8253012409c8c88824312b481140f38c1e08a45a5812316c2092a03dc79d123210f4275971480a3028cb38804980f604a46468073025e0124079803f01be07740ef807b0252005c14887e923621fc437287eb246a09f42ea86732ba22124a14805125c605f445182df07860482028c07b15d9012603d8c8901e601cc339804905221fc437287eb0f9a17540ab816100a22c420b0c04902520a120abc0f300e619cc024812f02520a443f587cd0f76175401f8bb70509012603d812901e6005c14887ed00e619cc0248c89191a2f9430e82690319012607980730ce601ec01f812f02520a443f886e50fd61f3461192350baa4b8c97581df01a23224646804900a2316a094c07b0252322401f812f01e60a443f5923501be4e2c0ee81df00f62bb49718be4825f) (q (ReplayFast.packedGroup 6 0x41c4f4904882e3018c001862d03be142c35685d500c202dc0d7821127ee463c85481710842015410b421180c6000c2ea86d90fd648d41c782511645018e1088063006e087c2728944843f00dc542421180c600dc4fb8063042200dc4f9803709ca35aa108c2110d5e0ad4051850b0baa1b643f491b10fe21b9433980632ba250a4424841702fa087c11882df21da00ba118c0370ece4a7c3ca8181088e139c40f421f8db21fa48d895d10ce621240be87f10dca50a420b803706f62bbc018827d05be4a7c0c088a7037a2352108c063014608440188037043e29e44ca421f806e018c05184e509b600fc3568009037a26e2108c21f006e2b1c56781df06f6175436c87eb246a00dc971895d006e139c46a8210843f0dec30a80b3035200dc4ca88a7042102ce01b8a2880c7018c05980a30baa06d408186cb2c5e00dc55740b380c600dc10f81030166370a10fc037156502ce01b941a80c71a3c009806300ef00dc578406381660a443f58c23246a018c03b821f0d1e02cc30a86af010a066a10fc0d11f2209ea0c7c037194502ce01b8b9d05221fa48d887f10dca00dc2ea8c9f18be23eca1495d115de324c21e84eb0e82021a03bc03717d101860998051af762f2201bc21f006e0a1c0308e170c1e11dc059823100a200dc03b818f16e108c601b807709c6011a01bc21f09c608cc1188037043e08dc030860f08ee08e40288bde8473018430782910fd246c43f587bb0baa01445a5822905ae210c26b803f04064d9c5674237846601843078477006e087c0288c1109ca2704059c203016508ce10f84d7007e0a443f587bb00a2175401b82310466155c239847d014601842ac81df159e0cbc19c84e30fd21f3491a9309046e19cc325825d17be018414887eb0f9a014409993ef05a60bc410c8225159a0ef475d8c62846f30446a088e1163a09a409993ef04ee0b4c1788265044a2954566423389c6014429b8c628463087c271805112aa01442ea82910fd61eec10f8231006e077c9988c0d09ae00fcba284e5137908c609f8060806f018411886ab0c1e049c10f82910fd648d4028803709c62c740f292e2806f087c271823100c2183c23b821f05221fa48d887eb184648d402880a309ae00fc7ff803718c208dc4fc82330432088c9ef86191d060f647728ae725d62b4476c423783be4b8c573423389d60f940304231843e0144118823309c6318c2ea82910fd619cc3f491b10f9a40e442482b72f8d08ce028821f0466138c6a0423380a2175414887eb0f76087c91a938d2eba11f49758b1c8463014414887eb246a1eec030823103be4b8c1ff423182fe2b3a10fc061043e028c0818008843f0144245413183924dfc04181f080a35dc402840e381c6089c098802c8327113c0c94161a2c60582028c051014507f6986931483ef0b6c56b40518462087c0fe806103ee01440e4c2272de501460308553268e072430a80510036088c65a423183fa0a443f587bb0baa018430a8553010a1cc40ef855f065a04f470a804b24e108be35581c2843f07f435581c300c107f62ea82910fd61eec142938d065a0ffc0ef87cd00c214dc55387f10dca18541ac896083ef00fc26d895080a30a4402887f10dca175430a802d0106255c03ec3d31b96102c332843d2cc24f72028d77b12ad006e00d861507a60a24028911900fa29920e4c0611c76255a030c47900ee0a443f491b10fd61f343dd85d504fa018429b93312c3619cc30e95bb2f8e212434a84eb02fa07241de864b08c612fc10e406188f201dc1558060824f02dc0514061824e586c01b8a8300c20716107800080c311e403b8127187a069c390855312621834b0d82910fd246c43f886e50baa5ce46c680610c321694874803f06ae4f7c89381c509ee105c02a9246824f154c23c8077126207b414887eb0f7617543478559217a14cc2f1868b067e049c00087210b264a1c1428abd2e6e2912093c47900ee154c34785d503da42f42f1868b0bd60a443f587bb0ab214e4299855f1c961fc4372827d03ee049c0fe90af0e5e4ca410f861926260d5cbea90b6843f24c40f6840121762ed414c41fd85221fac3dd8e4b04fa07f210ec4cd007d063e2a9818e840309f48708c66831f09f470b80770cf2174434780130d26183c3f587bb0402063c10e81df1c962bcc02c8af8843b09f43478077031e099c33c85d10d261fa43a882b305ea2be4a45828303ee45d2100c6790ba209f403b86930fd6036c56b41a588123422097c287025d067e16b8edb2f6505fe051810382061b2c92682bb2c8d040e0da84af1e2605fc12481030baa17340394103895e3c4c0da810302ff39ecbc44103820612bc78984eb1ff210f45da8a6b089a11540da824900de4c94100819f1c2e05fc4aa90311fae569c01681d1039e072c0d29599263a195c16b82e1032a52242d593f51ba106960da8fd709d601bc99286cb016e02b40d28a6902c612ec9d582d7011e4fd4338803b186a47845a9420183be255403981e51635067e0398bbf2d723fc2081c4af15223fe40da850b028a493c087805702060e8c6dc8fd5205645ac84791772e222f3c0cf41198926021a039c0730401025604a81f080e7328455894a9036a01bc03986cb023204dc6e98dd7123e087425d8bd10cfe2a44174821f1e262ef47fe84eb087a50fc233421fad06) (ReplayFast.packedGroup 6 0x18343ef82fb164d003e0018037000e1a3cbc6802f2d0e08a430c800f1c7600ec41792650c6233dc034942313ed00ee003854900365e3401796870c56003c8f383d11c76000c01b81290d5650ac8ac945b0cd2197413795d92d5e031c0618e1512dd00be003802f045e001c017803b0c1e06a4051403b806e000c7fb817f005f00ec0178003034900ee017801b000600dc00381290d561a3c05980cb0d9a021400283232f1a183c0618ee5032647444d280bf00f500be003978d000600dc00d81290a9200bc7a6916301c6253a017c003003600dcbd9802f0c320f040c7402f8036000c01d865b05ea00dcbd98059005e408202cc0070a92183c30083d907b61f94111978d000600dc00d812906f61a3c0a281790d9a142c77297072376029c03c97b527420acc885910f222a3dd420c80c08077001c2a4860f0c020f6400d87e5049e088c7fa8003006e5e3409486ab0b5616cc20083a1007604bc772852b098a06249de827280771a3c36681788037000c01d80d7000600ec0d280030146006c003978d0c1e00ec136826b04ba19a414887eb246a1aac05b807704ea077c56781ab2e0e0c2413a81df071900ee051801b0cd2175400180070a921aac01d81bd00b245740c74059800e006c01d86ab04d209b4334868b000601640428731018e555a02cc003016500ee00180070146183401d40478006035a00dc0030036035c05180070c1a006c001803b8d561a3c05b80128037001c051800f0d560014191978d0c1e1524345808f05221fc437285d500061a3c01d85eb02220cec02380b31c76006c144808300f9011e3988ee5034207c201dc6ab006e5e3430785490d16023c0c980c3007611c4514978d0a921aac04280cc807707240b0400f800e028c30780030d5600dc05b90be800b152403580970142088c59d400380060012006d251118100160518007001a1b2c0d580070c16003c002801180823ada002c0070c16003c2a48011010e1764006800503be5a3430c858f007604143b486930fd61fc491a86e526be0564505403b8c1615243558197020a3ab406981ad04e6023a002c1bb0d96001c3058e4f0296001401d815320b60d541fb811b0a6100ee0378006800b021c2ec8004801b004400680870942011a006c0070c16003c00880870bb21a3c15980050ad20034020924d1b722ba45f8801789c62b9a008c68f0bba028c0088017056617542579138802f028c53880068023028c00385490c1617740a581e329aa003cbb080112bb2017475b81eb045a04148784011800e182c00898670baa005c01d849500b22b2a01dc0591591005e56d849515b90046003860b001e077c0088769265e1fac91a8017092a51ec5b44017a8f62d9a008c0070c16003c3b481df2665003ec1d800e800f028c01d8007083e018c01d8611000e0d2cb2b80810896113c3f080710022297c25d945f08620bb2003c08100e200ec0318611011a005c00786cb0576001a046c071002202ac429808c815701c4031803b0c221a3c00185e900223ab4286865f016e297a046c68f00c6004403880030522286401d85e90fd648d430880811e1a077c13d80d1000e297a040c01100e201d64a684e5151901c601d801100c6037c0af899c8077018c01d800300c600ec0ee81df002201d414887f10dca1fac3e685d5150e1bfc2718d74807701c403186ad002e5e240ee81df00221754040803b0ed21a443f5923528f628ca040c07100c61ab400b978900222862038c011007e01c404080170206421a040c06303ba077c008800303ea01d614887eb0f9a48d46a08b1d1a7a4b8caf38c11043247c46334071807e004426c8a7c802301d40dd86cb00e2020458c80ab007e004427285d515121b643f491b10fe21b9404640ab8baa1b643f491b10fe21b9426d8949011b57448b694288103018c03a815f0c2606a4038902f00c601c4309807502be175436c81a9007e1b2cb1780ab0432571a03ac06300e2005c001800909ca08ca038c06300ea031403880870206005c2ea80810db21fc437285c515de02346304081802e175436c87f10dca318c506808d194901c606280630206005c040843d0076000c2ea80710db21fc437294bf0c8102060318075018a040c00b808d0102175436c87e9236207ccae894dd071e138c69c40c5818a01d403181dd0baa1b643f491b1019e296c54884bb05ae3994508923b078200942758619156a0ecca2f40cf80c6175436c87e9236219cc2e2884905ae12ec00b800314b1031603a85d50db21fa48d887f10dca19cc04380c510922bbc5c88a4c818b018c0ee81df0baa0a148f28a4500c246b203ac075028a018c06f80110c22175436c87eb0d1e06dc36581b5020a58bc522828523ca0a3438e4075828a018c06f8011007e53542278075010313ac3a0407583e6135c1c7401180c61ab40089143002d00460318611002254641a5943d089e01b45da84af0e864cd4062808109d6131426481f30686084477f80748023018c34780cf0df20d4430886ad000617a42b78e9f0cca1964b2a8f0d12f203c415c82ab04620b5c1548011012e016a067c0630c22142c25b85d50db21fa43cd868f0076000c7a585e90c5a05c43e48107071e085c11886bd019d08ce4cc85c5132d08c62ea86d90fd246c4bbc421785560012083d3f7235245048c78fef0842)))) (q (q (ReplayFast.packedGroup 6 0x19743338269025e00441de951f00e6391cac182550b66031a055c08b01e208a452481ab05a201b409384ab0d99022e03d80190006173404594350202008a034c0dd0c3e01a4a9c812f0022547c98d95a7086200ac2a595671a0501ee03d80c280fb02140a680f1134a037430f8235014e04a401f407b822e078436640198032037c01b407385a60b440c891f2803301f4678938b00461abc078807b269213ac36681110236148c022816300f2029c110807305a60b4422186690cba5c6412a812f077a0064063956d017d01f6357810300fa03c403d953926925e040558431025e19a407280e3059e276c221830300fe0832055c07b020603c406e861f2f02029c1fd8e3d0c9e0534334866704e209bc1688045047a04bcb1392e080fb040c06f808a80f703c401f800f002201b433283270c26110c4ed859d0ae500fe078803e80ef03c4030c1af134900de26c84d70155004e009802908561b2c5108bbd1522044c0a540139c6e064427586cb05da38f40148037176a05bc2d380d9228607b400980c480ab0394097403781ce12ec16b87dd0176047c02a803700f64bdc03e405580ee1d2c3a380612b0e015203bc07704ed039e07381390051039e06881512c8e12bc92640c581ce17ac06290c682a3591c5de81030296113cb28414ba49a591a045c4d509b2022a0a3c37b088d05161bd8362810f0e0c0434143870e021a09fc37f010d04f61b08086826f125c0434133893a021a098c5d7010d00fe268803e825f134c01f4129879600fa093c3d9007d048e1ed803e823b0f5401f411b89f600fa088c4fd007d041e264803e820b131c01f40f1826600fa072c46d007d038e237803e81b31ab401f40d7834e36fa069c60b01b103060d181368177040c68340818052028c08180808107028c26b81a9007d00a606086ad0176028c06984e5005206f404140d380ea06f400440cf8b96021a066caf3193a2facc0d8ca480430eec010808680ef098412f805480e709c449d405f80c6138c02f4023804601da001c00300e5031e0018278818b000c57f40c380062d72060c00316fd02fe0018cae8177000c4df40b58006377a059c00317dd02ae0018d0e811f000c53d408d80063192045c0031a59020e001894a8103000c57b407d80062b8203dc00315a501de0018caa80eb000c545407180062972037c003157d01ae001885080c7000c6a140618006310202fc0031af501760018c0e80b3000c523405580062db2025c003183500de0018b5e805f000c51840298006266a012c003142d008e00189ff02fe000c55d401f80060764adb807280375974053401780062f5c30e8bda8027000c55d861d157d0046267803e801f555401f400d832a050a003c0d109ae0812001c00d0006001c0518a710011003605180030022003c06f800714e2005c14887eb246a003c001801101be07740ef800714e216c411e860f0d561a3ca30819a8007003401b800f0022001c00185d52aa61fac91a801b00ee004c00f803f173a003401b8be9001e00440018007006e4b8c0ef8c9d29ba13ac1f2401f806e136462f4013810a1cc4009945b03e2013c02581312aad006e007817f0021004e30785511fea089c09e8f3a8023001c355868f0022004c06b860d024d004600381990baa1a3c00880032aa61fac91a80072136077c160800d056600040128a1503f6280a008c01101ae001c30680110d561a3c093801280230034003800321360044007860b03be175475b968d1c1209647768a3514be47945034011800e000c020909a801b003c003800d00360394051938b00c2008c008801e80474e2c0288a710a86182cbb0834b00be022c227943d023a47dc8db83dc8037000c007801b00621a3c2f18023001a001c01481ed01ae18340ab84772e120c041828057058e2c9c01785ff101602d431a4031849e08245aa972480531a3c0098023800e08a4307800f08ee080ca15936f0052114200dc00f000e38fc02a801a801b003c003800d006238fc0118055824661ca011c00d0062006e00381a705dd00360078003000e1a3c30585432716003401185e91c125a340a58259209d003e003800f0c1e000c02a814700b22b3c0ef801b00ba1754aa987eb246a4b8c05d897a80bb000ca238007001e183c02a814700b2006c56781df265e1fac91a92e304f6035487f4059800e01542a1800f0006028c0af8bcb02a1015602a8007027e003a02ac03700b201544fb4059806e00240ed829100121fac91a801b006e598c4ca4055800e04bc0078b4b05ae08a430783c10c323fd465a4047a49a074a00dc0370036257400780070d5601dc27381c31629006e007801b000e183c023837303525612023c00f003608bc003401b800e150c001801b15ce139c4a8403ba8f64b8c0aa4025a8f64b8c50d400f806e003c509800f000e2c64001854300372f2c4ab400f80ea003c2ea80032aa61fac91a803700360094317803b02ee28aa01dc037000e069c5209663043d00962ea8007006e4794ba68a2b034e290200dcb1900ea003c2ea80032aa61fc43df87eb246a001c2a1909b1796077c01f91e52e9a09d4323801b145a069c521401b8baa0094a6e93fb02fa13d402a82df253e0602007c0030d1e004c0038b191e6e2502001c003001e011a001c0a3000600dc00d8129001e1a3c5da8012805f) (q (ReplayFast.packedGroup 6 0x1e601f8af280ef00fc5784075807e2be2039c03f193901c62ed800280df177c001406d807e2872035c03f16f501a62f0800280cb1a7c00140638d4a000a030c03f140d017e01f8a5680af00fc5264053807e2e0a023c03f1945010e01f8ca8807300fc64d4035807e2b5a019c03f146900b60018e63012e010c55c820b0bb623a2009c03f1585003e01f948a800b000c01f800f0026178400290b9005a00cc0f28ca2806700fc57c802d8006003c00985df000a42e401a8033226a18b4307820f005a000201ac003007e003c00985e1000a423485c4033800a42e401981e5164618647fa80350006003c00985df041258541038047053a5642019c033000600fc89a800f002617842ef8621193900ce001803f001e004c2f085df000a42e4316820f14ae0004307802d893e5b240eb81fe802744cc01680058006003cad58003001e004c89985e128b600147638033030e4854b128689007244c427f8041020a025201cc003001e12cc8978013226600e424083a9224100e601f80648067000c00780132266178401c94570002405481881ed000a12cc897804103e207340e880532262383c3bb9121090a00cc316860f0d19014e8738001202a05ec24180330c5a17b430781c71e761cfc12c92931abe03b2019c015226a1f940fd80330c3a2ee201cc0031d8e1a24020809503e2072ca2740138006003c2da86a7001e0d04002921528ae40540008003001e18ec89a84b32f5244bc890857d00250016001800f096656ac002913302b600e4a2b8213000100e60029133005b085485c4005800600fc00785e1005a42e4002908c806b01a40004005805a42e40e28003005a003cad58fe1000600b485c800f0bc212ccad586b70c1e1854352862d0cb61a2489a8209001a00ac0f2801916460014142402d807e000c00785e1261a516c8188057005a072c0008053039a439c0e081ed088612cc897905f07620ea488d91210626017c01a816903661cfc3bc87d52d46443c89882f505f259c414e40358006417c007805f096644bc01a80391efa3f1c07c8109202a41f424286fb0dc207bc88791310846383489a405f817a02e480a80f91f8d015e02b800e808f0484001400f800603ac001805f0d0e1fd435286b7249a011c1268003007e017c3fa86870d4a1adc02390b9117a44bc007828a808f011c0f6405f80be0184000806300d3083c85c406380be0a541bb4061800616640ad813a80bf44848978143027e446cbc9803f2266446c04b97cb0bca44d40a08569041e000498182a71fd6297c30e8a5a80bb00acbb44059800600fcaec957f21e1015601f8a5e809718840b5404983f2000a004c03f001101160779850807f04e4001402981e20b3a013c20b0412028401380f4804b5b3c10e40239b3e376c1858dd4803f34f40fd8ba28027121400a400f826e2942002cad516b244fc58e40038006009404080038052000c0bf80048007004c0078023000a01640ba80750006138c0418611011d003e002800f01ce028a007c005001e01240b7400f800a00fc051800f036a29c4975804500061d1c00f805f2ff646c425d84eb0c8653ba01fc11f000a028c0078b910e9500de99f801a802f119433e864a800b00a40048005006d003e02584e300b9001603880170c1a11dc007808101be06ac13080030d9a1cc40ef92e327a21d1c06392b90646001477289a5023e3d7c76c4017801e008c03880810c2a037c04282610006028c00b81df0499005eaf5855d17ce033a007c0b3002e003a01bc4e3011900be65a81cb2035006609795a70021003e00784d70031006e00d852c803f06d40b188c728bd006e5cf85a6802f1adc00b860d003d004e00b8071002e028c35780b70026183404784e300e9004e051801b0976028c5de945f1522005c174806b01ae028c0098edd013203a200dc023002e01ac06b802f01461b2c060843d094a0b5c174806f237604c422f4019802e01d2007c0f10d5e003c03680930136027404f8cf1007e02dc282400f801e1abc05b801700e1003e3578091002e03dc00c800f024e00fc097843917750066b5582d305a2199cbad400f802e03dc00c81bf00360114a5695d9005a0b4c007904b117d006e36681a3053d00660728123025d005e00b801901e2040c09a4019802e018401b8017260e005c0818cf100fe01e4031811b0032044400d4019802e040c678807f00c6046c03c8191003232f402a986280c7003c00880e5088500661de8017020633c400c8069000615c408d95a72e320644011951f197a22fc19480a70a6e236403982550cba018c2d9821b016a532c1f888f080d301dc00bc08b002e185408b86cd158201f200bc019000602ac0118537011603c403d80bb2a721c0c05f82d700d200fc09784eb08c619a498282d304325264040825f002d01a605f82d7011603c405d80dd0c3e54e4055802300f60ef4036951f2636560c71e80c7023a10c4034800f0cb6199422193c30b6502fe05d80ab0046022c078807b2bba0b3c334812f002201a41de84eb2ada031a05dc08b01e21b3406480bb05a20b3c120866902c604bc0f48010817702ac04580f100f61abc16b8073044a0904162816302ca43cc0c180bf007e04bc28380e501c602ea05fc023077a560c063868b031a569c1ef800f01770384900407385ae008c07882d30cd2) (ReplayFast.packedGroup 6 0x2e2007c023000100360008049001a0b5c09d800f004701040f58eb72e49003e00080a3001a0b5c024813b003e000c32c865d059a073402796da8003003c000401d813e0532000c023003a0014024800100d623fc03940018012000409885c12fbe00862718082803b00040078023003a002416b8847009204c42e0812d01ce5f7c1a7834701ba020caec84e509b200a4048401d8b8201ca007c5cd0003012405180990002003c004813b09c602140268060801f0004006c0a30006025c02480050017004c47f80788003002c00080a30006025c04f80050092003407080dd01ee079406d853515364312006c00b05ae000405180030cba02640069315009a0b3c1668221001e007404f80110299007604f818b003a046c21584352de21d8c010401d813e026405381b91ffa402c298400f81d602dc014812b00b9003600080a3001a0044016965102ce00040518b19001b027c008802d018a033c02d8b4d0012000c04b809f0092004401680c5019e016c00e8209001a03547dc820f1f690036024800f01e642b2005c0010146027c04c8049001a00e403d804d002200b401b8205001500e600186570132032c029400d8002028c0018659012e00e403190c103ca003410790dc801b012412796c90fca00348b24063813e0264024807b018e03e4008802d029a00dc45f8205306100e601c8053009201ec00880030cb2197404b809f013214c45cf814d01622f0c0c888bf01821ddc3044053a182079402f40398006195c30b80ba8003028c04f80990002040a011c0970006028a002c075014601540048005008e014c0028003012e035c12f81e50b9a57f4011400580aa001400fc0030cae03a2002c05500c600e400284dd0b8235d2002c055007259040248063041200144f880df2aee0124032849121c6137c00f406589be346a031c6130092044c07180bd0632042404b836680a70124029405d8856169a02cc55b28f5013e02794808003453c0004043b052000201ec0b5000100be07f8000805b043c000402b81360002013c10b0001006603280008017002c03e4011822a0002007c1e500fd002e272800880030004002c09f01450006002800101460edc0594005814600140058043001e009c09e812e801f002c08f800100865c2c89291230132018c32d81390056120c27980112025001600085210239000602180a3001e000406684e88003003c0058139000260e408f812f02a2052a000c005001e0064043822b0002445c7038142800302cc0078139041e00b40004019a176021c11590b524a642ca007c0a3016601a400c800e804f002c08f4019813213ac294400f8016017c005802b20ca04ba005c1390146026403186570016185405d400b81460264285802f02020edc00283b1075201a400c803d048a14c4c3e8529015e34c402c800b01fa019a005c005005e009c000802b001e4b442d18f77028e002c3c7400f804e0004021802b0442037400780e103ca15fa02cc0f9117d002e00582dd011900f604c80a9007a28840444019820204dc01783b700820ea41d880a31442142c03186570cb601a40f881cd03a2073c0e0800528b640c40fe80ad0a6261f4294805d01fa13ac02c85a700320ad4169904f020e2ca47bb85a3028e1e449528cad0c7a43aa00cc043005601ecb54801900ce048c83280dc80cf444404e910c80b3196c0fe80a5086210e402c8f7700cd02767ba910b0526403a033c07b024e607202ec615081d00be02180a3013202cc2f286130282045a013c02f0272093c0138097020a018c216901a804f00bc09c824f00ce00ac1048b5528ae0544b648027003a3fd480d805d013a055c0a9913b217605548884157805644a485a910d02ab2c8c0f280e100d249320a9c02b02aa2c8c0ab90b103ca054c92641578c4203720aad11502ae4062017c139049e0d9404b810500c61adc017402b8056010e04b813700c500ae021802b020302cc051402b8202055412a80a50272082401581d5003a095c98182cd06f2009c6dc80050c7a44a488a90192276055e24280f682ab040409c820a820300040fd80a30202014a0a9c0690019004690a801082a30824105802b1f35053604c852c829704f48914143813214a20a0c0af013202cc031917d09d23bda09fc4e501c904ee00780748273040405140cd819a02c409a41378132028a067c453019d049e09380f5174504d606780a2819b06e4051403f807e0332097c03f14b104a601f81f6824f00fc1004123807e067a090c03f03cd047e01f8a50800741ac001411d851e000a08bc2630005044e198800282130bdc00141058fea000a081c2e300050406811800281f300fc84940f7807e2dd207ac03f21c103b601f899c81d71e7400140e98e56000a073c32b0005039601f982681c72bd400140e1807e5eca06ec03f16f9036601f97b081af5b5c00140cfada6000a063c03f107503168ec8002818700fc6c340c1807e236205fc03f1ffd02f6a008002817753b400140b9807e52fa05bc919000502d6962800281671aa400140ab807e215a04fc4b1000502768f5800281371a7400140998d8e000a04bc6870005025601f8964812700fc64f4091807e265a047c03f17bd023601f8b70811700fc4c54085807e2b9a041c03f18c1020601f8c5e80ff00fc4ca407d807e24da03dc03f05e9))) (q (ReplayFast.packedGroup 5 0x3bc00181e5008a004400a808f09ca022c00085b50abe1f043a7800704f500360008009000a01bc010400b808e04dc008804900d619fc00085b50032028c00e853109d610f42338093001a017a002c049000a003c005857700d607ec00b86af0d6600f407081731d31005e09b80050016003c0658081002b138c0044005809204dc007801501be00149a4803d0485005609b8009001e005413e80170c26139407680c901ca23fa00bc00b0012139403f401580121394009c0490129003e02a800f009201b2007c00b00be04dc47f827d00120364adb84e300ad002e00480490006004c06a800f012a000401585770aa6002c00780a309c602dc51084eb089e41945d140139ef6000a007c0030a6a16ec0f280591eb607ec0f285bb04be11d4311400b8bca0002002c0690001000e030800300ea001403c8011000216d400c802b00de002c0d582848017002403b80ef0eca10f409a4005800a01da001c00100e2000a002c0010b8215dc2a985e500ea001433d8621006a41a496c8129001e002c1424003800a0124001400f80c20036000802b0355002e310867b20d2524c832853501560184004800b082e06143bf800d001e1f142c080fb1c961ecc5d287b9056e0c5c00b8144801f18840d896770c2a0212006c5350fb21f6c3dd87bd01f63b3a005c0091932190404287d90c2a59da002c0050092004a002c07500f218840308009000200642da827d03f600c4005807700d2034c002862d050a009c01790e51f3a04947dd9009023210740a7400b83f601843108009009624a419b81df010a50ac30a8148800b09f403c88ff05ba00c40fd86210156002400080190b6a1794069862d050a439483a8f9d024a04cc0ae819c800701d409d800a8003028c0078099001a001400081df003e000c02680be8007000c33880970cb6027c024807b0036005200fc0030cae026405681af005a059a00ac09900761d1c8d886c3292613ac00a804306b613cc012401b8092030c09f8003012e012406e86210186195c04c801f01d6032c070843d193203d2007c0030cae003400081df009207b4007801b001200ec05d860b09ca0394011401b8092003c03d80010006025c0208eb7261e07b4a2b809f013203ac0d780b7173e006c08880290eee3d4c316825b021a3ff48054029805a1f8a00dc001016e06bc006800f0006025c0208eb703da027c04c81df000a012400d80a103163fac3f180d104f6008c26b80c2801f027c04c8001001e00a40d78051006e03c2014c00103da000c04b80411d6e012407c8bc32d1a0b5c00681df0012008ca3d812104f5008e3388097000a1d1c8d886c11092) (q (ReplayFast.packedGroup 2 0x1c0048005000603bc037800f02da00fc0d5812e801f00040058009000603bc0378005001b139404840038006002c00380010b6a07942af87c10e9e004400681e50012427413d80d101aa4744009400d826e002c00085b5000607942af87c10e9e6144003800904f60354019816d00f9001e0058009001a) (ReplayFast.packedGroup 1 0x6000403880050012001c0068003000201c400280df025d001e001800100e200140108008800704dc00085b50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38881 : (runProg 6 (evenMask 217) (s38881,get4 s38881 0) p38881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h64 h68 h76 h84 h90 h94 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s38881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,Z7200,(R u1 Z3 1)⟩,⟨Z958,(R Z5053 u127 127),Z958,Z958⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨Z2766,(R Z6132 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z291,Z4380,Z7453,Z291⟩,⟨Z1358,(R (R Z5269 u22 22) u106 106),Z1358,Z1358⟩,⟨Z2194,(R (R Z5621 u32 32) u107 107),Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z6374,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4603 u107 107),Z7680,(R u76 Z579 76)⟩,⟨Z1639,(R Z5355 u90 90),Z1639,Z1639⟩,⟨(R Z2449 u107 107),(R Z5707 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3388,Z6646,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4972,Z7824,(R u71 Z736 71)⟩,⟨Z1821,(R Z5441 u32 32),Z1821,Z1821⟩,⟨Z2634,(R Z5792 u107 107),Z2634,Z2634⟩,⟨Z3656,(R Z6999 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4099,Z7261,(R u65 Z28 65)⟩,⟨Z1051,(R Z5211 u22 22),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z5554 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2830 56),Z6188,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4436 u32 32) u107 107),Z7482,(R u71 Z330 71)⟩,⟨Z1389,(R Z5290 u22 22),Z1389,Z1389⟩,⟨Z2256,(R Z5641 u32 32),Z2256,Z2256⟩,⟨Z3118,Z6434,Z3118,Z3118⟩⟩,⟨⟨Z609,(R Z4691 u127 127),(R Z7749 u28 28),Z609⟩,⟨(R u65 Z1698 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z5727,Z2489,Z2489⟩,⟨Z3446,Z6696,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z785 76),(R Z4992 u106 106),Z7847,(R u76 Z785 76)⟩,⟨Z1850,Z5460,Z1850,Z1850⟩,⟨Z2656,(R (R Z5816 u107 107) u127 127),Z2656,Z2656⟩,⟨Z3726,Z7032,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4223 u22 22),Z7288,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1112,(R Z5229 u22 22),Z1112,Z1112⟩,⟨(R u56 Z2042 56),(R Z5586 u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6240,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4480 u107 107),Z7537,(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5313 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z5662 u127 127),Z2310,Z2310⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6544 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z650,(R Z4929 u22 22),(R Z7768 u28 28),Z650⟩,⟨Z1737,(R Z5395 u90 90),Z1737,Z1737⟩,⟨(R u121 Z2535 121),(R Z5749 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z6894,Z3522,Z3522⟩⟩,⟨⟨Z811,(R Z5011 u127 127),Z811,Z811⟩,⟨Z1885,Z5482,Z1885,Z1885⟩,⟨(R u56 (R u20 Z2673 20) 56),Z5841,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3783,Z7116,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4276 u90 90) u106 106),(R Z7360 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5248 u22 22) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),(R Z5603 u32 32),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2959 121),(R Z6312 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4549 u127 127),Z7627,(R u76 Z477 76)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5338 u90 90),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5681,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3328,Z6586,Z3328,Z3328⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4951 u90 90) u127 127),Z7793,(R (R Z701 u94 94) u110 110)⟩,⟨Z1773,(R Z5418 u32 32),Z1773,Z1773⟩,⟨Z2589,(R Z5769 u106 106),Z2589,Z2589⟩,⟨Z3606,Z6941,Z3606,Z3606⟩⟩,⟨⟨(R u20 Z868 20),Z5030,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1921,(R (R Z5511 u32 32) u106 106),Z1921,Z1921⟩,⟨Z2706,Z6030,Z2706,Z2706⟩,⟨Z3833,Z7162,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4055 u22 22),Z7226,(R u1 Z11 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5196 u22 22) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1972 u110 110),Z5535,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2771,Z6152,Z2771,Z2771⟩⟩,⟨⟨Z295,Z4393,Z7463,Z295⟩,⟨Z1367,(R (R Z5273 u22 22) u106 106),Z1367,Z1367⟩,⟨Z2210,(R Z5626 u32 32),Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z6386,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4635,Z7686,(R u76 (R u68 Z583 68) 76)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5359 u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5711 u106 106),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3415,Z6660,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R Z4979 u32 32),Z7829,(R u71 Z745 71)⟩,⟨Z1829,(R Z5445 u107 107),Z1829,Z1829⟩,⟨Z2640,(R Z5797 u107 107),Z2640,Z2640⟩,⟨Z3665,Z7016,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,Z7267,(R u65 Z32 65)⟩,⟨Z1058,(R Z5215 u22 22),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z5562,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z6202,Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4447 u32 32),Z7488,(R u71 (R u68 Z361 68) 71)⟩,⟨Z1393,(R Z5294 u22 22),Z1393,Z1393⟩,⟨(R Z2267 u12 12),(R (R Z5646 u32 32) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3123,Z6448,Z3123,Z3123⟩⟩,⟨⟨Z625,(R Z4707 u127 127),(R Z7753 u28 28),Z625⟩,⟨(R u65 Z1704 65),(R (R Z5378 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u110 110),Z5732,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3472,Z6708,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z791 76),Z4996,Z7851,(R u76 Z791 76)⟩,⟨(R u68 Z1854 68),(R Z5466 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,(R Z5822 u127 127),Z2660,Z2660⟩,⟨Z3735,Z7051,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4235 u22 22),Z7292,(R u65 Z68 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5234 u22 22) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2057,(R Z5590 u32 32),Z2057,Z2057⟩,⟨(R u57 Z2947 57),Z6260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4508,(R Z7568 u28 28),(R u65 Z428 65)⟩,⟨Z1487,(R (R Z5317 u90 90) u106 106),Z1487,Z1487⟩,⟨Z2336,(R Z5666 u106 106),Z2336,Z2336⟩,⟨(R u126 Z3303 126),(R Z6554 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z654,(R Z4933 u22 22),Z7777,Z654⟩,⟨Z1744,(R Z5399 u90 90),Z1744,Z1744⟩,⟨(R u121 Z2544 121),(R (R Z5755 u106 106) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,Z6898,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z828 1),(R Z5015 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1898,Z5490,Z1898,Z1898⟩,⟨(R u56 Z2677 56),Z5848,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3789,(R Z7135 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),Z7382,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5252 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R (R (R Z5608 u32 32) u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6328,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4560 u106 106),(R Z7650 u28 28),(R Z515 u12 12)⟩,⟨Z1581,(R (R (R Z5342 u32 32) u90 90) u106 106),Z1581,Z1581⟩,⟨(R u46 Z2370 46),(R Z5686 u127 127),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3337,Z6600,Z3337,Z3337⟩⟩,⟨⟨Z705,Z4955,Z7799,Z705⟩,⟨Z1790,(R Z5422 u107 107),Z1790,Z1790⟩,⟨Z2602,(R Z5774 u106 106),Z2602,Z2602⟩,⟨Z3613,(R Z6961 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z909,Z5036,Z909,Z909⟩,⟨Z1925,(R Z5515 u32 32),Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),Z6056,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3858,Z7168,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4061,(R Z7249 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z974 20),(R (R Z5201 u22 22) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1977,(R Z5541 u127 127),Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6162,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4408,Z7467,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1375,(R (R Z5278 u22 22) u107 107),Z1375,Z1375⟩,⟨Z2243,(R (R Z5631 u32 32) u127 127),Z2243,Z2243⟩,⟨(R (R Z3092 u58 58) u64 64),Z6400,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4652,(R Z7737 u28 28),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1659,(R Z5365 u90 90),Z1659,Z1659⟩,⟨Z2461,(R (R Z5716 u106 106) u127 127),Z2461,Z2461⟩,⟨Z3424,Z6676,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R Z4983 u32 32),Z7834,(R u71 Z751 71)⟩,⟨(R Z1842 u4 4),Z5450,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2645,(R Z5803 u107 107),Z2645,Z2645⟩,⟨Z3690,Z7021,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4191 u22 22) u90 90),Z7274,(R u1 Z40 1)⟩,⟨Z1067,(R Z5220 u22 22),Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z5570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2874 u120 120),Z6218,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4463 u32 32),(R Z7522 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u76 Z1439 76),(R Z5301 u22 22),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),(R Z5653 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),Z6472,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z632,(R (R Z4921 u22 22) u90 90),(R Z7760 u28 28),Z632⟩,⟨Z1723,(R (R Z5383 u90 90) u107 107),Z1723,Z1723⟩,⟨(R Z2506 u110 110),Z5738,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z5001 u127 127),Z798,Z798⟩,⟨(R u68 Z1860 68),(R (R Z5472 u106 106) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2664,Z5828,Z2664,Z2664⟩,⟨Z3754,Z7075,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4248 u22 22),(R Z7322 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2069,(R Z5594 u32 32),Z2069,Z2069⟩,⟨(R u121 Z2951 121),Z6280,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4520 u107 107),(R Z7591 u28 28),Z440⟩,⟨(R Z1497 u94 94),(R Z5323 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2345 u110 110),(R (R Z5671 u106 106) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3318,(R Z6562 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z663,(R (R Z4939 u32 32) u90 90),Z7781,Z663⟩,⟨Z1757,(R Z5406 u90 90),Z1757,Z1757⟩,⟨(R u121 Z2551 121),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6915,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5020 u106 106) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z5497,Z1903,Z1903⟩,⟨(R u20 Z2681 20),(R Z5856 u127 127),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3806,Z7145,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),Z4321,Z7394,(R (R Z268 u8 8) u22 22)⟩,⟨(R u121 Z1280 121),(R (R Z5258 u22 22) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5612 u32 32) u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3018,Z6336,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z522 76),(R Z4571 u106 106),Z7666,(R u76 Z522 76)⟩,⟨Z1590,(R (R Z5346 u32 32) u90 90),Z1590,Z1590⟩,⟨Z2407,Z5691,Z2407,Z2407⟩,⟨Z3373,Z6614,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4959,Z7810,(R u7 Z714 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5432 u32 32),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2610,(R Z5779 u106 106),Z2610,Z2610⟩,⟨Z3635,Z6976,Z3635,Z3635⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5041 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u46 Z1935 46),(R (R Z5520 u32 32) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2738,Z6104,Z2738,Z2738⟩,⟨Z3862,Z7173,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4073,(R Z7256 u28 28),(R u65 Z20 65)⟩,⟨Z1023,(R (R (R Z5207 u22 22) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5547 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z6176,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4429 u32 32) u106 106),Z7472,(R u71 Z322 71)⟩,⟨Z1381,(R (R (R Z5284 u22 22) u107 107) u127 127),Z1381,Z1381⟩,⟨Z2248,(R Z5636 u32 32),Z2248,Z2248⟩,⟨Z3102,Z6416,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z591 76),Z4675,(R Z7742 u28 28),(R u76 Z591 76)⟩,⟨(R u65 Z1689 65),(R Z5369 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R Z5721 u107 107),Z2485,Z2485⟩,⟨Z3430,Z6684,Z3430,Z3430⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4987 u32 32),Z7839,(R (R Z780 u8 8) u12 12)⟩,⟨Z1846,(R Z5455 u107 107),Z1846,Z1846⟩,⟨Z2649,(R Z5809 u107 107),Z2649,Z2649⟩,⟨Z3713,Z7026,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4204 u22 22) u32 32),Z7283,(R u1 Z44 1)⟩,⟨Z1074,(R Z5224 u22 22),Z1074,Z1074⟩,⟨(R u71 Z2023 71),Z5579,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2884 56),Z6226,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4473 u106 106),(R Z7526 u28 28),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5306 u22 22) u127 127),Z1461,Z1461⟩,⟨(R u46 Z2297 46),Z5657,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3204 126),Z6492,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,(R Z4925 u22 22),(R Z7764 u28 28),Z644⟩,⟨Z1732,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1732,Z1732⟩,⟨(R u57 Z2516 57),Z5743,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3515,Z6889,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z802 76),Z5006,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u68 Z1864 68),(R Z5477 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,(R Z5834 u127 127),Z2668,Z2668⟩,⟨Z3775,Z7105,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z4263 u32 32) u90 90),Z7340,(R u76 (R u68 Z185 68) 76)⟩,⟨(R u71 Z1175 71),(R (R Z5242 u22 22) u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,(R (R Z5599 u32 32) u107 107),Z2078,Z2078⟩,⟨(R u121 Z2955 121),Z6296,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4535,(R Z7595 u28 28),(R Z461 u12 12)⟩,⟨Z1566,(R Z5328 u90 90),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5675 u107 107),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3322,Z6572,Z3322,Z3322⟩⟩,⟨⟨Z680,(R Z4944 u90 90),Z7789,Z680⟩,⟨(R Z1762 u106 106),(R (R Z5411 u90 90) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5764 u106 106),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R Z5025 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,(R Z5505 u127 127),Z1911,Z1911⟩,⟨(R u20 Z2686 20),Z5864,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3827,Z7154,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,Z4363,(R Z7445 u28 28),Z287⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5264 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2149 46),(R (R Z5617 u32 32) u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3022 57),Z6348,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4583 u106 106),Z7673,(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1603 u127 127),(R (R (R Z5351 u32 32) u90 90) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2423,Z5696,Z2423,Z2423⟩,⟨Z3382,Z6636,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),Z4967,Z7818,(R u7 Z722 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5436 u32 32),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2619,(R (R Z5785 u106 106) u127 127),Z2619,Z2619⟩,⟨Z3644,(R Z6994 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z919 20),Z5047,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1953,Z5524,Z1953,Z1953⟩,⟨(R (R Z2744 u54 54) u61 61),Z6116,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,Z7186,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,Z7201,(R u1 Z6 1)⟩,⟨Z961,(R (R Z5193 u22 22) u90 90),Z961,Z961⟩,⟨Z1963,(R Z5531 u127 127),Z1963,Z1963⟩,⟨Z2767,Z6136,Z2767,Z2767⟩⟩,⟨⟨Z292,(R Z4383 u106 106),Z7454,Z292⟩,⟨(R Z1363 u28 28),(R (R Z5270 u22 22) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R (R Z5623 u32 32) u107 107),Z2196,Z2196⟩,⟨(R u57 Z3033 57),Z6380,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4607 u107 107),Z7681,(R u76 (R u68 Z580 68) 76)⟩,⟨Z1642,(R Z5356 u90 90),Z1642,Z1642⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5708 u106 106) u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3390,Z6648,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),Z4973,Z7825,(R u71 Z739 71)⟩,⟨Z1823,(R (R Z5442 u32 32) u127 127),Z1823,Z1823⟩,⟨Z2635,(R Z5794 u107 107),Z2635,Z2635⟩,⟨Z3658,Z7003,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4103,Z7262,(R u65 Z29 65)⟩,⟨Z1053,(R (R Z5212 u22 22) u106 106),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5555 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2833 56),(R Z6194 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4437 u32 32),Z7484,(R u71 Z331 71)⟩,⟨Z1390,(R (R Z5291 u22 22) u127 127),Z1390,Z1390⟩,⟨Z2259,(R (R Z5642 u32 32) u127 127),Z2259,Z2259⟩,⟨Z3119,Z6436,Z3119,Z3119⟩⟩,⟨⟨Z620,Z4695,(R Z7750 u28 28),Z620⟩,⟨(R u65 Z1700 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2490,Z5728,Z2490,Z2490⟩,⟨Z3469,Z6698,Z3469,Z3469⟩⟩,⟨⟨Z787,(R Z4993 u107 107),Z7848,Z787⟩,⟨(R u68 Z1851 68),(R Z5463 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2657,Z5817,Z2657,Z2657⟩,⟨Z3727,Z7033,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4228 u22 22),Z7289,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R Z5230 u22 22),Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R Z5587 u32 32),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4491,Z7561,(R u65 Z422 65)⟩,⟨(R Z1473 u61 61),(R (R Z5314 u32 32) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2321 u61 61),(R (R Z5663 u106 106) u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6548 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z651,(R Z4930 u22 22),Z7771,Z651⟩,⟨Z1738,(R (R Z5396 u90 90) u127 127),Z1738,Z1738⟩,⟨(R u121 Z2538 121),(R Z5752 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5012 u106 106) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5484,Z1888,Z1888⟩,⟨Z2674,(R Z5842 u127 127),Z2674,Z2674⟩,⟨Z3784,(R Z7129 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4283 u90 90),Z7372,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5249 u22 22) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z5604 u32 32),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6316,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4551 u127 127),Z7628,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5339 u90 90) u127 127),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5682,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3331,Z6588,Z3331,Z3331⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4952,Z7795,(R (R Z702 u94 94) u110 110)⟩,⟨Z1787,Z5419,Z1787,Z1787⟩,⟨Z2590,(R Z5770 u106 106),Z2590,Z2590⟩,⟨Z3610,Z6943,Z3610,Z3610⟩⟩,⟨⟨Z873,Z5032,Z873,Z873⟩,⟨Z1922,(R (R Z5512 u32 32) u107 107),Z1922,Z1922⟩,⟨(R (R Z2714 u84 84) u120 120),Z6032,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3835,Z7163,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4056 u22 22),Z7233,(R u1 Z12 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5197 u22 22) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1974 u110 110),Z5536,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2803 126),Z6154,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z296,Z4399,Z7464,Z296⟩,⟨Z1369,(R (R Z5275 u22 22) u106 106),Z1369,Z1369⟩,⟨Z2212,(R Z5627 u32 32),Z2212,Z2212⟩,⟨(R u121 Z3059 121),Z6392,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4643,(R Z7733 u28 28),(R u76 Z584 76)⟩,⟨(R Z1655 u94 94),(R Z5361 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R Z5712 u106 106),Z2454,Z2454⟩,⟨Z3417,Z6664,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),(R Z4980 u32 32),Z7830,(R u71 Z746 71)⟩,⟨Z1830,Z5446,Z1830,Z1830⟩,⟨Z2642,(R Z5800 u107 107),Z2642,Z2642⟩,⟨Z3666,Z7017,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4119 u127 127),Z7270,(R u65 Z33 65)⟩,⟨Z1060,(R Z5216 u22 22),Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z5564,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,Z6206,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),(R Z4451 u32 32),(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨(R u76 Z1426 76),(R Z5296 u22 22),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2268 u12 12),(R Z5648 u32 32),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z628,Z4715,(R Z7754 u28 28),Z628⟩,⟨Z1706,(R (R Z5380 u90 90) u106 106),Z1706,Z1706⟩,⟨(R Z2502 u110 110),Z5734,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3473,Z6710,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z795 76),Z4997,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1855,(R Z5467 u106 106),Z1855,Z1855⟩,⟨Z2661,Z5824,Z2661,Z2661⟩,⟨Z3742,Z7052,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4239 u22 22),Z7298,(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R (R Z5235 u22 22) u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,(R Z5591 u32 32),Z2058,Z2058⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6268,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4515 u106 106),(R Z7588 u28 28),(R u65 Z430 65)⟩,⟨Z1490,(R (R Z5318 u90 90) u107 107),Z1490,Z1490⟩,⟨Z2339,(R Z5667 u106 106),Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R Z6556 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4935 u22 22),Z7778,(R u46 Z656 46)⟩,⟨Z1750,(R Z5401 u90 90),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z6899,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z5016 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨(R u56 Z2678 56),(R Z5852 u127 127),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3801,Z7140,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),Z7383,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5254 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),(R (R Z5609 u32 32) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2964 121),Z6330,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4565 u106 106),(R Z7651 u28 28),(R Z517 u12 12)⟩,⟨Z1582,(R (R (R Z5343 u32 32) u90 90) u107 107),Z1582,Z1582⟩,⟨Z2401,Z5687,Z2401,Z2401⟩,⟨Z3339,Z6602,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4956 u106 106),Z7801,(R u7 Z707 7)⟩,⟨Z1791,Z5427,Z1791,Z1791⟩,⟨Z2605,(R Z5775 u106 106),Z2605,Z2605⟩,⟨Z3620,Z6965,Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u46 Z1926 46),(R Z5516 u32 32),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6062 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3859,Z7169,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R Z7250 u28 28),(R u1 Z16 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5202 u22 22) u90 90),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u7 Z1981 7),(R (R Z5542 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6164,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4415,Z7469,(R u71 Z318 71)⟩,⟨Z1376,(R (R Z5280 u22 22) u107 107),Z1376,Z1376⟩,⟨Z2244,(R Z5632 u32 32),Z2244,Z2244⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6404,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4655,(R Z7739 u28 28),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),(R Z5366 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z5718 u107 107),Z2463,Z2463⟩,⟨Z3425,Z6678,Z3425,Z3425⟩⟩,⟨⟨Z754,(R Z4984 u32 32),Z7835,Z754⟩,⟨(R Z1843 u4 4),Z5452,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2646,(R Z5805 u107 107),Z2646,Z2646⟩,⟨Z3691,Z7023,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4195 u22 22),Z7276,(R u1 Z41 1)⟩,⟨Z1070,(R (R Z5221 u22 22) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z5575,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6220,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4467 u32 32) u127 127),(R Z7523 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5302 u22 22) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2288 76),(R Z5654 u107 107),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),Z6476,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z635,(R Z4922 u22 22),(R Z7761 u28 28),Z635⟩,⟨Z1724,(R (R Z5385 u90 90) u107 107),Z1724,Z1724⟩,⟨Z2507,Z5739,Z2507,Z2507⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨Z799,(R Z5002 u106 106),Z799,Z799⟩,⟨Z1861,(R Z5473 u107 107),Z1861,Z1861⟩,⟨Z2665,Z5830,Z2665,Z2665⟩,⟨Z3756,Z7077,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4252 u22 22) u127 127),Z7336,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5239 u22 22) u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,(R Z5596 u32 32),Z2071,Z2071⟩,⟨(R u121 Z2952 121),Z6284,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4524,(R Z7592 u28 28),Z450⟩,⟨(R Z1498 u94 94),(R Z5325 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2346 u110 110),(R Z5672 u107 107),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3319,(R Z6564 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u46 Z665 46),(R Z4940 u90 90),Z7782,(R u46 Z665 46)⟩,⟨(R Z1759 u106 106),(R (R Z5407 u90 90) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2560,(R Z5761 u106 106),Z2560,Z2560⟩,⟨Z3574,Z6916,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R Z5021 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,Z5501,Z1905,Z1905⟩,⟨(R u56 Z2683 56),Z5858,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3809,Z7148,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4323,(R Z7413 u28 28),(R Z269 u8 8)⟩,⟨(R Z1282 u90 90),(R Z5261 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2141 46),(R (R Z5613 u32 32) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3019 57),Z6338,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4573 u106 106),Z7668,(R u76 Z525 76)⟩,⟨Z1591,(R (R Z5347 u32 32) u90 90),Z1591,Z1591⟩,⟨Z2413,(R Z5692 u127 127),Z2413,Z2413⟩,⟨Z3375,Z6622,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4960,Z7811,(R u7 Z716 7)⟩,⟨(R Z1814 u67 67),(R (R Z5433 u32 32) u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2611,(R Z5781 u106 106),Z2611,Z2611⟩,⟨Z3637,Z6977,Z3637,Z3637⟩⟩,⟨⟨(R Z915 u90 90),Z5043,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z5521,Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),Z6108,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,Z7176,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u106 106),Z7257,(R u65 Z21 65)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z5208 u22 22),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u7 Z1990 7),(R Z5549 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2826 56),Z6178,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4431 u32 32) u106 106),Z7473,(R u71 Z324 71)⟩,⟨Z1384,(R Z5285 u22 22),Z1384,Z1384⟩,⟨Z2250,(R (R Z5637 u32 32) u127 127),Z2250,Z2250⟩,⟨Z3114,Z6424,Z3114,Z3114⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4679,(R Z7743 u28 28),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u65 Z1692 65),(R Z5371 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,(R (R Z5724 u107 107) u127 127),Z2486,Z2486⟩,⟨Z3441,Z6688,Z3441,Z3441⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z4989 u32 32),Z7843,(R (R Z782 u8 8) u32 32)⟩,⟨Z1847,Z5456,Z1847,Z1847⟩,⟨Z2651,(R (R Z5810 u107 107) u127 127),Z2651,Z2651⟩,⟨Z3716,Z7027,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4213 u22 22) u106 106),Z7284,(R u1 Z45 1)⟩,⟨Z1075,(R (R Z5225 u22 22) u106 106),Z1075,Z1075⟩,⟨Z2024,(R Z5580 u127 127),Z2024,Z2024⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6228,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4475 u106 106),(R Z7527 u28 28),(R u1 Z396 1)⟩,⟨Z1464,(R Z5308 u22 22),Z1464,Z1464⟩,⟨(R u46 Z2299 46),Z5658,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6536 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z646,(R Z4926 u22 22),(R Z7765 u28 28),Z646⟩,⟨Z1734,(R Z5390 u90 90),Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z5745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z6891 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z803 76),Z5007,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1865,(R Z5479 u107 107),Z1865,Z1865⟩,⟨(R u20 Z2670 20),(R Z5837 u127 127),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3776,Z7106,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4265 u90 90),Z7341,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1177 u88 88),(R (R Z5243 u22 22) u32 32),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2079 u120 120),(R Z5600 u32 32),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2956 121),Z6300,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4539,(R Z7596 u28 28),(R Z462 u12 12)⟩,⟨Z1569,(R (R Z5330 u90 90) u106 106),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5676 u107 107),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3323,Z6576,Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4945 u90 90),Z7790,Z683⟩,⟨(R Z1763 u106 106),(R Z5413 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2584 u58 58),(R Z5766 u106 106),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,Z6926,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),(R Z5027 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R Z5508 u127 127),Z1914,Z1914⟩,⟨Z2694,(R Z5865 u127 127),Z2694,Z2694⟩,⟨Z3828,Z7156,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z288,(R Z4369 u32 32),(R Z7446 u28 28),Z288⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5266 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2151,(R (R Z5618 u32 32) u107 107),Z2151,Z2151⟩,⟨(R u57 Z3029 57),Z6352,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4584 u106 106),Z7674,(R u76 Z575 76)⟩,⟨(R Z1604 u127 127),(R Z5352 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2429,(R Z5697 u127 127),Z2429,Z2429⟩,⟨Z3384,Z6638,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),Z4968,Z7821,(R u7 Z723 7)⟩,⟨Z1818,(R Z5437 u32 32),Z1818,Z1818⟩,⟨Z2620,(R (R Z5788 u106 106) u127 127),Z2620,Z2620⟩,⟨Z3645,(R Z6995 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z926 20),Z5049,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1954,Z5525,Z1954,Z1954⟩,⟨Z2758,Z6118,Z2758,Z2758⟩,⟨Z3875,(R Z7192 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R Z7205 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5194 u22 22) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1966,(R Z5532 u106 106),Z1966,Z1966⟩,⟨Z2769,Z6142,Z2769,Z2769⟩⟩,⟨⟨Z293,(R Z4384 u106 106),Z7456,Z293⟩,⟨(R Z1364 u28 28),(R (R Z5271 u22 22) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R (R (R Z5624 u32 32) u107 107) u127 127),Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z6382,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z4619 u107 107) u127 127),Z7683,(R u76 (R u68 Z581 68) 76)⟩,⟨Z1651,(R Z5357 u90 90),Z1651,Z1651⟩,⟨(R Z2451 u127 127),(R Z5709 u106 106),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),Z4975,Z7826,(R u71 Z740 71)⟩,⟨Z1824,Z5443,Z1824,Z1824⟩,⟨Z2637,(R (R Z5795 u107 107) u127 127),Z2637,Z2637⟩,⟨Z3661,Z7007,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4108,Z7263,(R u65 Z30 65)⟩,⟨Z1054,(R (R Z5213 u22 22) u107 107),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5559,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,(R Z6196 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4439 u32 32),Z7485,(R u71 Z332 71)⟩,⟨Z1391,(R Z5292 u22 22),Z1391,Z1391⟩,⟨(R Z2264 u12 12),(R Z5643 u32 32),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3120,Z6440,Z3120,Z3120⟩⟩,⟨⟨Z621,Z4703,(R Z7751 u28 28),Z621⟩,⟨(R u65 Z1701 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2497,Z5730,Z2497,Z2497⟩,⟨Z3470,Z6700,Z3470,Z3470⟩⟩,⟨⟨Z788,Z4994,Z7849,Z788⟩,⟨Z1852,(R (R Z5464 u106 106) u107 107),Z1852,Z1852⟩,⟨Z2658,Z5819,Z2658,Z2658⟩,⟨Z3729,Z7044,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4231 u22 22),Z7290,(R u65 Z66 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5231 u22 22),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u56 Z2047 56),(R (R Z5588 u32 32) u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2941 57),Z6248,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4492,Z7562,(R u65 Z424 65)⟩,⟨Z1484,(R Z5315 u90 90),Z1484,Z1484⟩,⟨Z2332,(R Z5664 u106 106),Z2332,Z2332⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6550 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,(R Z4931 u22 22),Z7772,Z652⟩,⟨Z1739,(R Z5397 u90 90),Z1739,Z1739⟩,⟨(R u121 Z2541 121),(R (R Z5753 u106 106) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z6896,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z817 1),(R Z5013 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5487 u127 127),Z1893,Z1893⟩,⟨(R u20 Z2675 20),Z5845,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3786,(R Z7130 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),Z7378,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5250 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),(R Z5606 u32 32),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z4553 u106 106) u107 107),Z7629,Z493⟩,⟨(R Z1579 u23 23),(R (R Z5340 u32 32) u90 90),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5683,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3333,Z6592,Z3333,Z3333⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4953 u32 32),Z7796,(R (R Z703 u94 94) u110 110)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨Z2596,(R Z5772 u106 106),Z2596,Z2596⟩,⟨Z3611,Z6945,Z3611,Z3611⟩⟩,⟨⟨(R u20 Z879 20),Z5034,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1923,(R Z5513 u32 32),Z1923,Z1923⟩,⟨(R (R Z2715 u84 84) u120 120),Z6040,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3837,Z7165,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),Z7237,(R u1 Z13 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5198 u22 22) u90 90) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1975 u110 110),Z5538,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2806 126),Z6156,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4403,Z7465,(R u7 Z308 7)⟩,⟨Z1372,(R (R (R Z5276 u22 22) u106 106) u127 127),Z1372,Z1372⟩,⟨Z2213,(R Z5628 u32 32),Z2213,Z2213⟩,⟨(R (R Z3069 u107 107) u127 127),Z6394,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4647 u127 127),(R Z7734 u28 28),(R u76 Z585 76)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5362 u90 90) u127 127),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u46 Z2456 46),(R Z5713 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3420,Z6672,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4981 u32 32) u106 106),Z7831,(R u71 Z748 71)⟩,⟨Z1832,Z5448,Z1832,Z1832⟩,⟨Z2643,(R (R Z5801 u107 107) u127 127),Z2643,Z2643⟩,⟨Z3670,Z7018,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4120 u127 127),Z7271,(R (R u65 Z34 65) u67 67)⟩,⟨Z1062,(R Z5217 u22 22),Z1062,Z1062⟩,⟨(R u71 Z2013 71),(R Z5565 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6208,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4453 u32 32),Z7499,(R u71 Z364 71)⟩,⟨Z1427,(R (R Z5297 u22 22) u127 127),Z1427,Z1427⟩,⟨Z2285,(R (R Z5649 u32 32) u127 127),Z2285,Z2285⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6460,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,(R Z4719 u127 127),(R Z7757 u28 28),Z629⟩,⟨Z1712,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1712,Z1712⟩,⟨(R Z2503 u110 110),Z5736,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3475,Z6712,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z796 76),Z4998,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u68 Z1857 68),(R Z5469 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2662,Z5826,Z2662,Z2662⟩,⟨Z3750,Z7066,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u22 22),Z7302,(R u65 Z70 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5236 u22 22) u32 32),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2061,(R Z5592 u32 32),Z2061,Z2061⟩,⟨(R u121 Z2949 121),Z6272,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4516 u106 106),(R Z7589 u28 28),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),(R Z5319 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2342 u110 110),(R Z5668 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6558 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z657,(R (R Z4936 u22 22) u127 127),Z7779,Z657⟩,⟨Z1751,(R (R Z5402 u90 90) u127 127),Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R (R Z5757 u106 106) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,Z6900,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R Z5017 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,(R Z5493 u127 127),Z1900,Z1900⟩,⟨(R u56 (R u20 Z2679 20) 56),Z5853,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3803,Z7143,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4311 u90 90) u127 127),Z7388,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5256 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R (R Z5610 u32 32) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6332,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4567 u106 106),Z7655,(R Z518 u12 12)⟩,⟨Z1584,(R (R Z5344 u32 32) u90 90),Z1584,Z1584⟩,⟨Z2402,Z5688,Z2402,Z2402⟩,⟨Z3341,Z6608,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z4957 u107 107),Z7802,(R u7 Z710 7)⟩,⟨Z1794,Z5429,Z1794,Z1794⟩,⟨Z2607,(R Z5777 u106 106),Z2607,Z2607⟩,⟨Z3632,Z6974,Z3632,Z3632⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5038,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R Z5517 u32 32),Z1928,Z1928⟩,⟨Z2719,Z6080,Z2719,Z2719⟩,⟨Z3860,Z7171,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4069 u32 32),(R Z7252 u28 28),(R u1 Z17 1)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5203 u22 22) u90 90),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u7 Z1984 7),(R Z5543 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6168,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4419 u127 127),Z7470,(R u71 Z320 71)⟩,⟨Z1378,(R (R Z5281 u22 22) u107 107),Z1378,Z1378⟩,⟨Z2245,(R Z5633 u32 32),Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6410 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4659,(R Z7740 u28 28),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u1 Z1666 1),(R Z5367 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2469 46),(R Z5719 u107 107),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3427,Z6680,Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4985 u32 32),Z7836,Z758⟩,⟨(R Z1844 u4 4),(R Z5453 u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2647,(R (R Z5806 u107 107) u127 127),Z2647,Z2647⟩,⟨Z3696,Z7024,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4199 u22 22),Z7277,(R u1 Z42 1)⟩,⟨Z1072,(R (R Z5222 u22 22) u32 32),Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R Z5576 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6222,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4469,(R Z7524 u28 28),Z387⟩,⟨Z1447,(R Z5303 u22 22),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u107 107),Z5655,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3200 126),Z6484,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z638,(R Z4923 u22 22),(R Z7762 u28 28),Z638⟩,⟨Z1726,(R (R Z5386 u90 90) u107 107),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z5741,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,Z6887,Z3509,Z3509⟩⟩,⟨⟨Z800,Z5004,Z800,Z800⟩,⟨(R u68 Z1862 68),(R Z5474 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,(R Z5831 u127 127),Z2666,Z2666⟩,⟨Z3757,Z7093,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4260 u90 90),Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5240 u22 22) u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,(R (R Z5597 u32 32) u127 127),Z2074,Z2074⟩,⟨(R u121 Z2953 121),Z6288,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4529,(R Z7593 u28 28),Z459⟩,⟨Z1499,(R (R Z5326 u90 90) u127 127),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5673 u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3320,(R Z6566 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u46 Z670 46),(R Z4941 u90 90),Z7785,(R u46 Z670 46)⟩,⟨(R Z1760 u106 106),(R Z5408 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,(R Z5762 u106 106),Z2576,Z2576⟩,⟨Z3575,Z6918,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z5022 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,(R Z5502 u127 127),Z1908,Z1908⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z5859 u127 127),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3823,Z7150,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z4347,Z7422,(R (R Z270 u8 8) u22 22)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5262 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2145,(R (R Z5615 u32 32) u106 106),Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z6340,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4575 u106 106),Z7671,(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1601 u127 127),(R (R Z5348 u32 32) u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2415,Z5693,Z2415,Z2415⟩,⟨Z3376,Z6628,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4962,Z7812,(R u7 Z719 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5434 u32 32) u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2612,(R (R Z5782 u106 106) u127 127),Z2612,Z2612⟩,⟨Z3641,(R Z6992 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5045,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z1942 46),(R Z5522 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6112,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,Z7179,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),Z7258,(R u65 Z22 65)⟩,⟨(R (R Z1046 u22 22) u23 23),(R (R Z5209 u22 22) u32 32),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u7 Z1992 7),(R (R Z5550 u106 106) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2827 56),Z6180,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4432 u32 32) u106 106),Z7479,(R u71 Z325 71)⟩,⟨Z1387,(R Z5286 u22 22),Z1387,Z1387⟩,⟨Z2253,(R Z5638 u32 32),Z2253,Z2253⟩,⟨Z3115,Z6428,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z595 76),Z4687,(R Z7744 u28 28),(R u76 Z595 76)⟩,⟨(R u65 Z1694 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z5725,Z2487,Z2487⟩,⟨Z3443,Z6690,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R (R Z4990 u32 32) u127 127),Z7844,(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨(R u68 Z1848 68),Z5457,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2652,(R Z5812 u107 107),Z2652,Z2652⟩,⟨Z3719,Z7028,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4215 u22 22) u106 106),Z7285,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R Z5227 u22 22),Z1108,Z1108⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6232,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4477 u107 107),(R Z7529 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5309 u22 22) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5659,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3231,(R Z6538 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z647,(R (R Z4927 u22 22) u106 106),(R Z7766 u28 28),Z647⟩,⟨Z1735,(R Z5391 u90 90),Z1735,Z1735⟩,⟨(R u57 Z2524 57),(R Z5746 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨Z804,Z5008,Z804,Z804⟩,⟨Z1871,(R (R Z5480 u107 107) u127 127),Z1871,Z1871⟩,⟨(R u56 Z2671 56),Z5838,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3778,Z7112,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,(R Z4271 u90 90),Z7342,Z194⟩,⟨Z1235,(R (R Z5245 u22 22) u32 32),Z1235,Z1235⟩,⟨(R Z2080 u120 120),(R Z5601 u32 32),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2957 121),Z6304,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4547,Z7603,(R Z464 u12 12)⟩,⟨Z1572,(R (R Z5331 u90 90) u107 107),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5678 u107 107),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z4946 u90 90),Z7791,Z689⟩,⟨(R Z1764 u106 106),(R (R Z5414 u90 90) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5767 u106 106) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3593,Z6927,Z3593,Z3593⟩⟩,⟨⟨Z859,(R (R Z5028 u107 107) u127 127),Z859,Z859⟩,⟨Z1919,(R Z5509 u32 32),Z1919,Z1919⟩,⟨Z2695,(R Z5868 u127 127),Z2695,Z2695⟩,⟨Z3829,Z7157,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z289,(R Z4371 u32 32),(R Z7448 u28 28),Z289⟩,⟨Z1341,(R (R Z5267 u22 22) u127 127),Z1341,Z1341⟩,⟨(R u46 Z2154 46),(R (R Z5619 u32 32) u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3030 57),(R Z6362 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z4587 u106 106) u127 127),Z7676,(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1605 u127 127),(R (R Z5353 u90 90) u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2431,Z5700,Z2431,Z2431⟩,⟨Z3385,Z6642,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R Z4969 u106 106),Z7822,(R u7 Z725 7)⟩,⟨Z1819,(R Z5438 u32 32),Z1819,Z1819⟩,⟨Z2623,(R Z5790 u107 107),Z2623,Z2623⟩,⟨Z3647,(R Z6996 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z943 u23 23),(R Z5050 u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨Z2761,Z6120,Z2761,Z2761⟩,⟨Z3880,Z7193,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R Z7217 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5195 u22 22) u32 32) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1971 u110 110),Z5534,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2770,Z6148,Z2770,Z2770⟩⟩,⟨⟨Z294,Z4391,Z7459,Z294⟩,⟨(R Z1365 u28 28),(R (R Z5272 u22 22) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z5625 u32 32),Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6384,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4631,Z7684,(R u76 Z582 76)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5358 u90 90),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5710 u106 106),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3413,Z6656,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R Z4978 u127 127),Z7828,(R u71 Z742 71)⟩,⟨Z1826,(R Z5444 u106 106),Z1826,Z1826⟩,⟨Z2638,(R Z5796 u107 107),Z2638,Z2638⟩,⟨Z3663,Z7012,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4115,Z7264,(R u65 Z31 65)⟩,⟨Z1056,(R Z5214 u22 22),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z5560,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2839,Z6200,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4445 u32 32),Z7487,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1392,(R Z5293 u22 22),Z1392,Z1392⟩,⟨(R Z2266 u12 12),(R Z5645 u32 32),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3121,Z6444,Z3121,Z3121⟩⟩,⟨⟨Z623,Z4704,(R Z7752 u28 28),Z623⟩,⟨(R u65 Z1703 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R Z5731 u127 127),Z2500,Z2500⟩,⟨Z3471,Z6702,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z790 76),Z4995,Z7850,(R u76 Z790 76)⟩,⟨(R u68 Z1853 68),(R Z5465 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z5821,Z2659,Z2659⟩,⟨Z3732,Z7048,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4232 u22 22),Z7291,(R u65 Z67 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5233 u22 22),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2052 u8 8),(R (R Z5589 u32 32) u107 107),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z2946 57),(R Z6256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4495,Z7566,(R u65 Z427 65)⟩,⟨Z1485,(R Z5316 u90 90),Z1485,Z1485⟩,⟨Z2334,(R Z5665 u106 106),Z2334,Z2334⟩,⟨(R u126 Z3302 126),(R Z6552 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z653,(R Z4932 u22 22),Z7775,Z653⟩,⟨Z1741,(R Z5398 u90 90),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R (R Z5754 u106 106) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z6897,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R Z5014 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z5488,Z1894,Z1894⟩,⟨(R u20 Z2676 20),(R Z5846 u127 127),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3787,(R Z7132 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4300 u90 90),Z7381,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5251 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z5607 u32 32) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6324,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4555 u106 106) u107 107),(R Z7647 u28 28),(R Z514 u12 12)⟩,⟨Z1580,(R (R Z5341 u32 32) u90 90),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5685,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3335,Z6596,Z3335,Z3335⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4954,Z7798,(R (R Z704 u94 94) u110 110)⟩,⟨Z1789,(R Z5421 u106 106),Z1789,Z1789⟩,⟨Z2599,(R (R Z5773 u106 106) u127 127),Z2599,Z2599⟩,⟨Z3612,Z6953,Z3612,Z3612⟩⟩,⟨⟨Z897,(R Z5035 u127 127),Z897,Z897⟩,⟨Z1924,(R Z5514 u32 32),Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z6044,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3854,Z7166,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R Z7248 u28 28),(R u1 Z14 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R (R Z5200 u22 22) u90 90),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z1976 u110 110),Z5540,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2807 126),Z6160,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4407,Z7466,(R u7 Z315 7)⟩,⟨Z1373,(R (R Z5277 u22 22) u107 107),Z1373,Z1373⟩,⟨Z2242,(R Z5630 u32 32),Z2242,Z2242⟩,⟨Z3071,Z6396,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4651,(R Z7736 u28 28),(R u76 (R u68 Z586 68) 76)⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R Z5363 u90 90) u106 106),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2459,(R Z5715 u106 106),Z2459,Z2459⟩,⟨Z3422,Z6674,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4982 u32 32) u107 107),Z7832,(R u71 Z749 71)⟩,⟨Z1835,Z5449,Z1835,Z1835⟩,⟨Z2644,(R Z5802 u107 107),Z2644,Z2644⟩,⟨Z3689,Z7020,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4189 u22 22) u90 90),Z7273,Z35⟩,⟨Z1064,(R Z5218 u22 22),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z5568,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6212,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4455 u32 32),(R Z7502 u28 28),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u76 Z1430 76),(R Z5299 u22 22),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2286 76),(R (R Z5652 u32 32) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6468,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,(R Z4731 u127 127),(R Z7759 u28 28),Z631⟩,⟨Z1720,(R (R Z5382 u90 90) u107 107),Z1720,Z1720⟩,⟨(R Z2504 u110 110),(R Z5737 u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z797 76),Z5000,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u68 Z1859 68),(R Z5471 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,(R Z5827 u127 127),Z2663,Z2663⟩,⟨Z3752,Z7074,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4247 u22 22),Z7306,(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5237 u22 22) u32 32) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,(R Z5593 u32 32),Z2067,Z2067⟩,⟨(R u121 Z2950 121),Z6276,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,(R Z4519 u107 107),(R Z7590 u28 28),Z436⟩,⟨(R Z1496 u94 94),(R Z5320 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2344 u110 110),(R Z5670 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3317,(R Z6560 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z659 46),(R Z4937 u90 90),Z7780,(R u46 Z659 46)⟩,⟨Z1754,(R Z5404 u90 90),Z1754,Z1754⟩,⟨(R u121 Z2550 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z6912,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R Z5019 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5495,Z1902,Z1902⟩,⟨Z2680,Z5855,Z2680,Z2680⟩,⟨Z3805,Z7144,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z247,(R Z4319 u32 32),Z7393,Z247⟩,⟨(R u121 Z1279 121),(R (R Z5257 u22 22) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R (R Z5611 u32 32) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6334,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,(R Z4569 u106 106),Z7661,Z519⟩,⟨Z1585,(R (R Z5345 u32 32) u90 90),Z1585,Z1585⟩,⟨Z2404,Z5689,Z2404,Z2404⟩,⟨Z3372,Z6610,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4958,Z7808,(R u7 Z713 7)⟩,⟨Z1797,(R Z5431 u32 32),Z1797,Z1797⟩,⟨Z2608,(R (R Z5778 u106 106) u127 127),Z2608,Z2608⟩,⟨Z3633,Z6975,Z3633,Z3633⟩⟩,⟨⟨(R Z913 u84 84),Z5040,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z5519 u32 32),Z1931,Z1931⟩,⟨Z2735,Z6086,Z2735,Z2735⟩,⟨Z3861,Z7172,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4071 u32 32),(R Z7255 u28 28),(R u1 Z18 1)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z5206 u22 22) u90 90),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u7 Z1986 7),(R Z5544 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u120 120),Z6172,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4427 u32 32),Z7471,(R u71 Z321 71)⟩,⟨Z1379,(R (R Z5283 u22 22) u107 107),Z1379,Z1379⟩,⟨Z2247,(R Z5634 u32 32),Z2247,Z2247⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6412 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4671 u127 127),(R Z7741 u28 28),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u1 Z1672 1),(R Z5368 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z5720 u107 107),Z2472,Z2472⟩,⟨Z3428,Z6682,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R Z4986 u32 32),Z7838,(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨Z1845,(R Z5454 u106 106),Z1845,Z1845⟩,⟨Z2648,(R Z5807 u107 107),Z2648,Z2648⟩,⟨Z3708,Z7025,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4203 u22 22) u32 32),Z7281,(R u1 Z43 1)⟩,⟨Z1073,(R Z5223 u22 22),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z5577,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u127 127),Z6224,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4471,(R Z7525 u28 28),(R u1 Z389 1)⟩,⟨Z1458,(R Z5305 u22 22),Z1458,Z1458⟩,⟨Z2295,Z5656,Z2295,Z2295⟩,⟨(R u126 Z3201 126),Z6488,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,(R (R Z4924 u22 22) u32 32),(R Z7763 u28 28),Z641⟩,⟨Z1729,(R (R Z5388 u90 90) u107 107),Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z5742 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,Z6888,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z801 76),Z5005,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u68 Z1863 68),(R Z5475 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2667 56),Z5833,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3763,(R Z7097 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z4261 u32 32) u90 90),Z7339,(R u76 (R u68 Z182 68) 76)⟩,⟨(R u71 Z1174 71),(R (R Z5241 u22 22) u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),(R (R Z5598 u32 32) u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2954 121),Z6292,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z460,Z4531,(R Z7594 u28 28),Z460⟩,⟨Z1553,(R (R Z5327 u32 32) u90 90),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5674 u107 107),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3321,(R Z6568 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z679,(R (R Z4942 u90 90) u106 106),Z7787,Z679⟩,⟨Z1761,(R Z5410 u90 90),Z1761,Z1761⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5763 u106 106),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3579,Z6919,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),(R Z5023 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1909,Z5504,Z1909,Z1909⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z5862 u127 127),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3826,Z7153,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),Z4356,Z7428,(R (R Z271 u8 8) u22 22)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5263 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),(R (R (R Z5616 u32 32) u106 106) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3021 57),Z6344,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4576 u106 106),Z7672,(R u76 Z573 76)⟩,⟨(R Z1602 u127 127),(R (R Z5350 u32 32) u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2417,Z5694,Z2417,Z2417⟩,⟨Z3380,Z6632,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R Z4966 u32 32),Z7813,(R u7 Z720 7)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5435 u32 32),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2613,(R Z5784 u106 106),Z2613,Z2613⟩,⟨Z3642,(R Z6993 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z5046 u127 127),Z917,Z917⟩,⟨Z1951,(R Z5523 u107 107),Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z6114,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3866,Z7183,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4097,Z7260,(R u65 Z23 65)⟩,⟨(R Z1049 u23 23),(R Z5210 u22 22),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1993 7),(R Z5552 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2828 56),Z6184,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4435 u32 32) u107 107),Z7480,(R u71 Z326 71)⟩,⟨Z1388,(R Z5288 u22 22),Z1388,Z1388⟩,⟨Z2254,(R Z5639 u32 32),Z2254,Z2254⟩,⟨Z3117,Z6432,Z3117,Z3117⟩⟩,⟨⟨Z599,Z4688,(R Z7746 u28 28),Z599⟩,⟨(R u65 Z1695 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,Z5726,Z2488,Z2488⟩,⟨Z3445,Z6694,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z4991,Z7845,(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1849,Z5458,Z1849,Z1849⟩,⟨Z2655,(R (R Z5813 u107 107) u127 127),Z2655,Z2655⟩,⟨Z3725,Z7030,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4216 u22 22) u106 106),Z7286,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1109,(R Z5228 u22 22),Z1109,Z1109⟩,⟨(R u56 Z2036 56),(R Z5583 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6236,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4479 u107 107),(R Z7530 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5312 u22 22) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2306,Z5661,Z2306,Z2306⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6542 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4928 u22 22) u107 107),(R Z7767 u28 28),Z649⟩,⟨Z1736,(R Z5393 u90 90),Z1736,Z1736⟩,⟨(R u57 Z2525 57),Z5748,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩,⟨⟨Z808,Z5010,Z808,Z808⟩,⟨Z1879,Z5481,Z1879,Z1879⟩,⟨(R u56 Z2672 56),Z5839,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3780,Z7113,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4275 u90 90) u106 106),(R Z7357 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),(R Z5602 u32 32),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2958 121),(R Z6310 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4548,Z7626,(R u76 Z467 76)⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5336 u90 90),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5679 u107 107) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3325,Z6584,Z3325,Z3325⟩⟩,⟨⟨(R Z700 u110 110),(R Z4948 u90 90),Z7792,(R Z700 u110 110)⟩,⟨Z1765,(R (R Z5417 u90 90) u127 127),Z1765,Z1765⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5768 u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3596,Z6930,Z3596,Z3596⟩⟩,⟨⟨Z864,Z5029,Z864,Z864⟩,⟨Z1920,(R Z5510 u32 32),Z1920,Z1920⟩,⟨Z2700,(R Z5871 u127 127),Z2700,Z2700⟩,⟨Z3830,Z7158,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z290,Z4379,(R Z7451 u28 28),Z290⟩,⟨Z1355,(R (R (R Z5268 u22 22) u106 106) u107 107),Z1355,Z1355⟩,⟨(R Z2160 u58 58),(R (R Z5620 u32 32) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3031 57),(R Z6364 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4595 u107 107),Z7678,(R u76 Z578 76)⟩,⟨Z1638,(R (R Z5354 u90 90) u107 107),Z1638,Z1638⟩,⟨(R (R Z2448 u107 107) u127 127),Z5703,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3386,Z6644,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4971,Z7823,(R u71 Z733 71)⟩,⟨Z1820,(R Z5439 u32 32),Z1820,Z1820⟩,⟨Z2632,(R Z5791 u107 107),Z2632,Z2632⟩,⟨Z3651,(R Z6997 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z954,Z5052,Z954,Z954⟩,⟨Z1960,Z5528,Z1960,Z1960⟩,⟨Z2764,(R Z6130 u28 28),Z2764,Z2764⟩,⟨Z3881,Z7197,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38881 ok38881)
