import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s13004 : Store4 := (node (node (node (node (node (lf 155653) (lf 34638307581975) (lf 8523800679) (lf 8412634131997808754742)) (node (lf 1302673) (lf 13624729795) (lf 3375405) (lf 5534653800828964536328)) (node (lf 1286173) (lf 16040845519) (lf 3408255) (lf 936849889374634032)) (node (lf 1400875) (lf 129757741613220) (lf 1026906485001322524) (lf 1400875))) (node (node (lf 2483101701) (lf 102816351084699) (lf 2105581) (lf 105561572573248)) (node (lf 2214731785) (lf 44535120453701) (lf 3309887) (lf 7305586267904576503816)) (node (lf 4228112407) (lf 14698569923) (lf 94566053412875) (lf 4228112407)) (node (lf 97318390292621) (lf 16040878251) (lf 105561169854504) (lf 97318390292621))) (node (node (lf 1368199) (lf 69823216705591) (lf 3211529) (lf 126451891093576)) (node (lf 14161240211) (lf 13758980291) (lf 3490125) (lf 7674755336560062316552)) (node (lf 10805813393) (lf 120410617757850) (lf 112159246516300) (lf 10805813393)) (node (lf 11745452199) (lf 15906676941) (lf 8456699944) (lf 11745452199))) (node (node (lf 80999653353768227677749252) (lf 106115691421857) (lf 3211543) (lf 891789700288266252)) (node (lf 1515681) (lf 1062963875027697804) (lf 3252619) (lf 7305649331493499338784)) (node (lf 125905692565667) (lf 14966964382) (lf 981870486713860124) (lf 125905692565667)) (node (lf 97318457409680) (lf 974899) (lf 105561169854516) (lf 97318457409680)))) (node (node (node (lf 1106053) (lf 9076653869361651925158) (lf 7986667575) (lf 1026920777310273590)) (node (lf 1433739) (lf 125907840311491) (lf 3522861) (lf 6493884492663606050824)) (node (lf 10478164982626875817996) (lf 6510223433) (lf 9060401163) (lf 891820490707484740)) (node (lf 11611234467) (lf 1108016365720846502) (lf 94564442800168) (lf 11611234467))) (node (node (lf 11074117765) (lf 846779546229620890) (lf 14093884496544902529118) (lf 105561572966464)) (node (lf 10805715085) (lf 44535120453641) (lf 3440961) (lf 7674539163777948139528)) (node (lf 12819095707) (lf 52232641372183) (lf 8053489675) (lf 12819095707)) (node (lf 103915460010125) (lf 130857723052202) (lf 8053653544) (lf 103915460010125))) (node (node (lf 1138699) (lf 106115691405487) (lf 3195149) (lf 1026932871938179148)) (node (lf 10537312403) (lf 8043708269824413548682) (lf 3391835) (lf 7305631306099873546252)) (node (lf 2617548835) (lf 6510321741) (lf 112159515148364) (lf 2617548835)) (node (lf 16040452263) (lf 8523735143) (lf 837764096744439852) (lf 16040452263))) (node (node (lf 95118293049477) (lf 141300197744801) (lf 3162395) (lf 936831194120192022)) (node (lf 50031738724379) (lf 5302214727) (lf 3539321) (lf 891813892027105312)) (node (lf 125355869642884) (lf 1585320401323032608) (lf 85769960456220) (lf 125355869642884)) (node (lf 1466419) (lf 2023635) (lf 1026932871938015284) (lf 1466419)))) (node (node (node (lf 1204359) (lf 12886417590) (lf 1040507) (lf 102261024423994)) (node (lf 1695879) (lf 125907840311429) (lf 3473717) (lf 6124985639985762959368)) (node (lf 846764701413228692) (lf 114912791199888) (lf 85771236081692) (lf 1071971072872398928)) (node (lf 6862972516324592599178) (lf 843849) (lf 6442876968) (lf 6862972516324592599178))) (node (node (lf 13221798021) (lf 12685107357) (lf 3162371) (lf 8053768264)) (node (lf 11879587985) (lf 4899512329) (lf 3211591) (lf 7674593206973476683784)) (node (lf 1318945) (lf 104576584825608357357961242) (lf 105561169854475) (lf 1318945)) (node (lf 8707709974640019669132) (lf 893005) (lf 8053768232) (lf 8707709974640019669132))) (node (node (lf 614411) (lf 864796144299327646) (lf 3244303) (lf 8053850198)) (node (lf 10537312389) (lf 100344827939107644646129676) (lf 3318163) (lf 7674737328758622568468)) (node (lf 12013838499) (lf 53332690034775) (lf 119854821228555) (lf 12013838499)) (node (lf 3288703017) (lf 16040911023) (lf 918828890037256236) (lf 3288703017))) (node (node (lf 6346382602072256233604) (lf 7121298999747529801888) (lf 3490077) (lf 114361558278224)) (node (lf 102814874558611) (lf 7449862223) (lf 3391869) (lf 8191291205416773091360)) (node (lf 127005875298467) (lf 15369789603) (lf 85769960620060) (lf 127005875298467)) (node (lf 12550856883) (lf 1728691) (lf 125351037239348) (lf 12550856883)))) (node (node (node (lf 1597587) (lf 11585104751532957843482) (lf 1007709) (lf 102262635151418)) (node (lf 7600842271574581133446) (lf 47834058006599) (lf 3391803) (lf 7674512142180183867400)) (node (lf 2214846487) (lf 6107619411) (lf 8053391371) (lf 2214846487)) (node (lf 11068532859376786292748) (lf 991305) (lf 1026920777309929512) (lf 11068532859376786292748))) (node (node (lf 319495) (lf 1564735) (lf 3482023) (lf 8053850184)) (node (lf 1812127763) (lf 12175202411205714526218) (lf 3342667) (lf 936849886690279432)) (node (lf 10625612834976808796176) (lf 122610245001371) (lf 8456306695) (lf 10625612834976808796176)) (node (lf 4228243495) (lf 7315497005) (lf 8053850152) (lf 4228243495))) (node (node (lf 1663115) (lf 175926223028272) (lf 3178773) (lf 693631316683603980)) (node (lf 1237141) (lf 112713566560397) (lf 3490145) (lf 7305703369191469744150)) (node (lf 29140078370853) (lf 14967062734) (lf 125352379449355) (lf 29140078370853)) (node (lf 106114751783085) (lf 893009) (lf 1026915281094344748) (lf 106114751783085))) (node (node (lf 647215) (lf 5033746499) (lf 3244321) (lf 936857582399258694)) (node (lf 6862900449933387776138) (lf 14966972619) (lf 3506557) (lf 936849888703545382)) (node (lf 26940786663461) (lf 130307497435301) (lf 85769960734748) (lf 26940786663461)) (node (lf 12550824083) (lf 958517) (lf 837769594302578742) (lf 12550824083))))) (node (node (node (node (lf 286725) (lf 11437512784544503578662) (lf 8523800663) (lf 918834387595395126)) (node (lf 1433745) (lf 8338874188302428700867) (lf 3440941) (lf 5682227753418909384712)) (node (lf 18143888236565) (lf 53331750395977) (lf 3441023) (lf 7305766433879904206896)) (node (lf 90067113590792198824411146) (lf 6912794663) (lf 1035913684256079900) (lf 90067113590792198824411146))) (node (node (lf 1409392645) (lf 855787295844221098) (lf 2105533) (lf 918839885153534016)) (node (lf 3288473609) (lf 4899528773) (lf 3350935) (lf 7453160220494521352200)) (node (lf 6375596055) (lf 14698569875) (lf 94567329103916) (lf 6375596055)) (node (lf 95119232770189) (lf 16040681643) (lf 5771952168) (lf 95119232770189))) (node (node (lf 1630343) (lf 69823216705567) (lf 3227913) (lf 8456699976)) (node (lf 1220629) (lf 14698520779) (lf 3539277) (lf 8191291192222633558024)) (node (lf 12953329821) (lf 6510321755) (lf 112159514951756) (lf 12953329821)) (node (lf 12819226795) (lf 15906676909) (lf 94564442865708) (lf 12819226795))) (node (node (lf 81000833945388945089052676) (lf 106115691389105) (lf 3227927) (lf 936825696159399948)) (node (lf 1515657) (lf 1062962225558880396) (lf 3408249) (lf 7305658338692754096160)) (node (lf 125905692565637) (lf 1585320401457348688) (lf 85768349745180) (lf 125905692565637)) (node (lf 864788446912544912) (lf 1007667) (lf 6443040820) (lf 864788446912544912)))) (node (node (node (lf 1204357) (lf 9076653869361651925142) (lf 16577781943) (lf 100063611977782)) (node (lf 1695883) (lf 15369543875) (lf 3375413) (lf 7674476113383164837896)) (node (lf 10478164980977407000588) (lf 14027440332) (lf 9060483083) (lf 936856486981271620)) (node (lf 12550774955) (lf 1108012517094375590) (lf 1026915279751708712) (lf 12550774955))) (node (node (lf 13221601413) (lf 855786745484361882) (lf 14093884496544902529086) (lf 1035940071326974024)) (node (lf 11879456909) (lf 4899528713) (lf 3506497) (lf 6125039683181291503624)) (node (lf 14966579355) (lf 12618104422856248672278) (lf 9329115188) (lf 14966579355)) (node (lf 130303739076749) (lf 129757540335786) (lf 1026932871938015272) (lf 130303739076749))) (node (node (lf 106507) (lf 106115691405471) (lf 3244301) (lf 112158239883340)) (node (lf 10537312389) (lf 1679437) (lf 3440987) (lf 8191120057635816423436)) (node (lf 2886000675) (lf 6510321693) (lf 8053768203) (lf 2886000675)) (node (lf 16040583343) (lf 8523735119) (lf 864785694508711980) (lf 16040583343))) (node (node (lf 112710479093893) (lf 106115557171377) (lf 3195163) (lf 936833392740794394)) (node (lf 85232590831888008332066826) (lf 6375989323) (lf 3187075) (lf 7305766425083811184672)) (node (lf 30239724199971) (lf 15504023779) (lf 819740902141902876) (lf 30239724199971)) (node (lf 3691421747) (lf 2023603) (lf 112158239719476) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 1531963) (lf 1007707) (lf 102262635036730)) (node (lf 1433759) (lf 15369543813) (lf 3522869) (lf 7231790284410349322248)) (node (lf 846764701413228684) (lf 14027440272) (lf 3489988619) (lf 7674737351848366751806)) (node (lf 1417261) (lf 991333) (lf 125351036878888) (lf 1417261))) (node (node (lf 1105927) (lf 12953559213) (lf 3227907) (lf 8456421448)) (node (lf 14027202705) (lf 5436416009) (lf 3162443) (lf 7674638242969750470664)) (node (lf 53328528793629) (lf 104576584825608357357895706) (lf 9060679752) (lf 53328528793629)) (node (lf 8707709976289488437388) (lf 892973) (lf 119853210615848) (lf 8707709976289488437388))) (node (node (lf 1155211) (lf 864796144299262110) (lf 3260687) (lf 8456699990)) (node (lf 10256632915856606773254) (lf 100344827939109294114897932) (lf 3375457) (lf 8191291198819703324692)) (node (lf 15235063971) (lf 69825498701915) (lf 125351037239307) (lf 15235063971)) (node (lf 4362477613) (lf 131407076245678) (lf 94566053756972) (lf 4362477613))) (node (node (lf 7526974222789667537028) (lf 9445602264933595545776) (lf 3522845) (lf 114361558327376)) (node (lf 120407060603027) (lf 14966989007) (lf 3416479) (lf 936849888569327652)) (node (lf 819750800901554310) (lf 1892579) (lf 85770363273244) (lf 819750800901554310)) (node (lf 12282388643) (lf 135255098540210) (lf 8053850164) (lf 12282388643)))) (node (node (node (lf 1597603) (lf 11585104749883086422042) (lf 958557) (lf 102262635233338)) (node (lf 1187857) (lf 98531217821735768159698950) (lf 3440955) (lf 8191020976244990836744)) (node (lf 6375612447) (lf 1794259) (lf 9329115176) (lf 6375612447)) (node (lf 11068532857727317475340) (lf 991273) (lf 102261024309288) (lf 11068532857727317475340))) (node (node (lf 581639) (lf 35738356244535) (lf 3514795) (lf 8456503368)) (node (lf 10403094675) (lf 12175256455500754599946) (lf 3375437) (lf 7305793433487435923464)) (node (lf 10625756950164884652048) (lf 122060489244874) (lf 8456306699) (lf 10625756950164884652048)) (node (lf 7449600047) (lf 1941733) (lf 125352379449384) (lf 7449600047))) (node (node (lf 1155085) (lf 175926223028256) (lf 3195157) (lf 792710508485935116)) (node (lf 1515671) (lf 114912724033677) (lf 3514795) (lf 7674737329858134196246)) (node (lf 55528357437477) (lf 122610177917086) (lf 125353654681700) (lf 55528357437477)) (node (lf 106114751766673) (lf 1657385143260282928) (lf 94566456688684) (lf 106114751766673))) (node (node (lf 81605370723245044590002182) (lf 13624713411) (lf 3309863) (lf 936859781019861066)) (node (lf 8043492070650799079562) (lf 16040714443) (lf 3539325) (lf 7674737338654227218470)) (node (lf 22542605918217) (lf 129757741859012) (lf 981870488727535644) (lf 22542605918217)) (node (lf 1387172460461703204) (lf 8523817079) (lf 864791192066850870) (lf 1387172460461703204))))) (node (node (node (node (lf 286739) (lf 135802102669463) (lf 8523800631) (lf 100063611895862)) (node (lf 1695889) (lf 1613893) (lf 3457325) (lf 5903588682303826657288)) (node (lf 15944730714125) (lf 5436448841) (lf 3506559) (lf 7674737344151785357360)) (node (lf 11745468587) (lf 61029808136231) (lf 85770363666460) (lf 11745468587))) (node (node (lf 13221568645) (lf 855787295844221082) (lf 1941693) (lf 105561170034752)) (node (lf 3288604689) (lf 40136939708425) (lf 3375425) (lf 7674521149379438624776)) (node (lf 14966595743) (lf 1613973) (lf 94566456066059) (lf 14966595743)) (node (lf 97318390243469) (lf 130857723248842) (lf 125351037042728) (lf 97318390243469))) (node (node (lf 9740061023700435124228) (lf 96111964126363120197550110) (lf 3293449) (lf 112158239801420)) (node (lf 1243008891726479364) (lf 14698537163) (lf 3424599) (lf 6272586616372495335436)) (node (lf 106113677893777) (lf 6241869901) (lf 1026932871938015243) (lf 106113677893777)) (node (lf 16040452267) (lf 15906480301) (lf 94566053478444) (lf 16040452267))) (node (node (lf 95118293082253) (lf 141300197744825) (lf 3277079) (lf 1071933685383413772)) (node (lf 828750302433935496) (lf 1062963875027648652) (lf 3424633) (lf 7305676353091263610912)) (node (lf 94569074278532) (lf 1585320401457348640) (lf 85769960357916) (lf 94569074278532)) (node (lf 105564995960976) (lf 679987) (lf 8053653556) (lf 105564995960976)))) (node (node (node (lf 1335429) (lf 9076653869361651826838) (lf 16577773750) (lf 100064014827574)) (node (lf 1302663) (lf 15369609413) (lf 3391797) (lf 8190984947447971807240)) (node (lf 86322065875085) (lf 114912791199888) (lf 85770967646236) (lf 936857586492899398)) (node (lf 12550791339) (lf 9076870067985174806694) (lf 94566053412904) (lf 12550791339))) (node (node (lf 11074183301) (lf 12953559227) (lf 14093884496544902398014) (lf 112158239719496)) (node (lf 14026940557) (lf 5436416069) (lf 3522881) (lf 7305631303900850290696)) (node (lf 14966579351) (lf 1794139) (lf 100063611633675) (lf 14966579351)) (node (lf 8707709976289488486564) (lf 1941613) (lf 112158239719464) (lf 8707709976289488486564))) (node (node (lf 221195) (lf 106115691372703) (lf 3162383) (lf 1026932873280389196)) (node (lf 1286293) (lf 100344827939109294114947140) (lf 3490139) (lf 7674737324360576057356)) (node (lf 11208532131) (lf 6241755165) (lf 119853210615819) (lf 11208532131)) (node (lf 1450033) (lf 8523735087) (lf 94566053642284) (lf 1450033))) (node (node (lf 112711552835717) (lf 141300197695665) (lf 3375389) (lf 101165808181280)) (node (lf 85232590957989897410068490) (lf 6375989319) (lf 3219847) (lf 7305793446681575456800)) (node (lf 88858040197222780681601030) (lf 1876195) (lf 837755300651417628) (lf 88858040197222780681601030)) (node (lf 3959857203) (lf 1859795) (lf 8053768244) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 11585104751532957909034) (lf 1007675) (lf 102263037689914)) (node (lf 1695903) (lf 1026932878448541828) (lf 3424567) (lf 7305577260705321746440)) (node (lf 846763051944411276) (lf 14027423888) (lf 9060286504) (lf 846763051944411276)) (node (lf 26941055131661) (lf 827465) (lf 8053489704) (lf 26941055131661))) (node (node (lf 73735) (lf 12953559197) (lf 3285391) (lf 119854821228616)) (node (lf 1204243) (lf 1663051) (lf 3195211) (lf 882806691161735176)) (node (lf 53328528777233) (lf 104576584816600607743361050) (lf 8053653515) (lf 53328528777233)) (node (lf 3288719399) (lf 7315693645) (lf 119854821228584) (lf 3288719399))) (node (node (lf 1269899) (lf 864796144030826654) (lf 3293455) (lf 119854821277786)) (node (lf 10256777031044682629126) (lf 114912724082885) (lf 3408225) (lf 7305631311597431685142)) (node (lf 11476983971) (lf 69825498701911) (lf 9060679776) (lf 11476983971)) (node (lf 4362477609) (lf 909421) (lf 1026915279752134700) (lf 4362477609))) (node (node (lf 7527046280383705464964) (lf 9445602264933595545760) (lf 3178785) (lf 936853183950094398)) (node (lf 120409073885339) (lf 16040730831) (lf 3441021) (lf 7674737337554715590692)) (node (lf 1035923583015338118) (lf 1859779) (lf 8412634117704157593628) (lf 1035923583015338118)) (node (lf 12282388627) (lf 991349) (lf 125352379449396) (lf 12282388627)))) (node (node (node (lf 7158066364012550996100) (lf 103916399583387) (lf 893021) (lf 102263038083130)) (node (lf 1140957193) (lf 113263053914246) (lf 3473723) (lf 5903633718300100444168)) (node (lf 2080595991) (lf 1728707) (lf 918828887084204043) (lf 2080595991)) (node (lf 11068532859376786243596) (lf 598057) (lf 1026922976333217832) (lf 11068532859376786243596))) (node (node (lf 1122439) (lf 69823350956091) (lf 3383707) (lf 125352379449416)) (node (lf 10403111059) (lf 13893214411) (lf 3391821) (lf 7674728314962298044424)) (node (lf 106113677910173) (lf 122060489244826) (lf 9329164360) (lf 106113677910173)) (node (lf 11879702699) (lf 1941709) (lf 125352782102568) (lf 11879702699))) (node (node (lf 42333143965709) (lf 175926222913568) (lf 3227925) (lf 101164466003980)) (node (lf 1220745) (lf 130305886822541) (lf 3457393) (lf 7305631313796454940698)) (node (lf 55528894308389) (lf 14967062686) (lf 125352782102539) (lf 55528894308389)) (node (lf 864788446912544912) (lf 958547) (lf 100063611633716) (lf 864788446912544912))) (node (node (lf 1187979) (lf 14161584323) (lf 3162411) (lf 999913474338046032)) (node (lf 8043618172539944263818) (lf 14966972615) (lf 3359103) (lf 7305703380186586021930)) (node (lf 26940786663433) (lf 129757741858980) (lf 1026906483659112476) (lf 26940786663433)) (node (lf 1387172460461703188) (lf 8121147479) (lf 100063611781174) (lf 1387172460461703188))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7010591510958326464662) (lf 7986798679) (lf 981884782378696758)) (node (lf 1302667) (lf 13758931139) (lf 3506477) (lf 6124949611188743929864)) (node (lf 18143888187405) (lf 6510223437) (lf 3539327) (lf 936853188446388286)) (node (lf 102815948431523) (lf 135805726941383) (lf 918828887084204072) (lf 102815948431523))) (node (node (lf 10000375941) (lf 855787295844155546) (lf 17181802684) (lf 105561170116672)) (node (lf 5436088337) (lf 5436416071) (lf 3408193) (lf 5903651732698609958920)) (node (lf 10671579287) (lf 14094467220) (lf 125351036878859) (lf 10671579287)) (node (lf 130304007577741) (lf 130857723248810) (lf 126450682888232) (lf 130304007577741))) (node (node (lf 79174032212100) (lf 106115691405495) (lf 3178765) (lf 981896877006602316)) (node (lf 1220755) (lf 14698504387) (lf 3359067) (lf 7305604284502109274124)) (node (lf 12953329809) (lf 6241869853) (lf 112158239719435) (lf 12953329809)) (node (lf 12819226791) (lf 1957999) (lf 819749698234925100) (lf 12819226791))) (node (node (lf 112711552868493) (lf 141300197744817) (lf 3293463) (lf 936831193717538838)) (node (lf 1269787) (lf 5436465223) (lf 3449251) (lf 7305703374689027883040)) (node (lf 125355869642914) (lf 12986944728738600452128) (lf 774704905868115996) (lf 125355869642914)) (node (lf 105564995944592) (lf 2023651) (lf 8456306740) (lf 105564995944592)))) (node (node (node (lf 1597573) (lf 12953526455) (lf 206716307161204) (lf 864793391090106426)) (node (lf 1433735) (lf 13758931077) (lf 3424565) (lf 5534689829625983565832)) (node (lf 720662262378037388) (lf 114912791199888) (lf 85769960259595) (lf 999913478834339920)) (node (lf 12550758563) (lf 991335) (lf 4832264232) (lf 12550758563))) (node (node (lf 13221666949) (lf 12685107373) (lf 2105536) (lf 112158642372680)) (node (lf 11879456905) (lf 44535120437257) (lf 3547567) (lf 7674566185375712411656)) (node (lf 14966841503) (lf 104576584825608357357961290) (lf 102262634921995) (lf 14966841503)) (node (lf 8707709976289488486540) (lf 893029) (lf 125351037157416) (lf 8707709976289488486540))) (node (node (lf 352267) (lf 864796144299327662) (lf 3211535) (lf 112158642733132)) (node (lf 1220741) (lf 100344827939109294114947084) (lf 3539291) (lf 7305793440084505690132)) (node (lf 11476967587) (lf 1826911) (lf 119856096346202) (lf 11476967587)) (node (lf 35737416605737) (lf 16040911055) (lf 94566456295468) (lf 35737416605737))) (node (node (lf 112711552966797) (lf 141300197630113) (lf 3391773) (lf 936836691275677728)) (node (lf 102815008792731) (lf 7449731143) (lf 3375485) (lf 7674737335355692335136)) (node (lf 88859811084653856798556166) (lf 15369789635) (lf 864776898415689756) (lf 88859811084653856798556166)) (node (lf 3959873587) (lf 1859763) (lf 119854821228596) (lf 3959873587)))) (node (node (node (lf 1335443) (lf 11585104751532957909018) (lf 1007725) (lf 918836586618650682)) (node (lf 1695919) (lf 47833655337027) (lf 3359035) (lf 7453151213295266594824)) (node (lf 846764701413179532) (lf 1728595) (lf 125353654517800) (lf 846764701413179532)) (node (lf 11068532859376786292772) (lf 827433) (lf 100060390408232) (lf 11068532859376786292772))) (node (node (lf 188423) (lf 12684992669) (lf 3318163) (lf 119855223881800)) (node (lf 1543675923) (lf 99739700883462732043010058) (lf 3244363) (lf 891813890416492552)) (node (lf 53330676293661) (lf 122610245066907) (lf 9329115208) (lf 53330676293661)) (node (lf 3154468903) (lf 7315693613) (lf 125351037239336) (lf 3154468903))) (node (node (lf 1400971) (lf 1581121) (lf 3326223) (lf 8456700000)) (node (lf 819742003734659206) (lf 130305886871749) (lf 3440993) (lf 7305658333195195957270)) (node (lf 1351717) (lf 69825364451415) (lf 8053850123) (lf 1351717)) (node (lf 4362477585) (lf 909393) (lf 94566053838892) (lf 4362477585))) (node (node (lf 7527046286980775231620) (lf 9445602264933327044768) (lf 3211553) (lf 936857581996605510)) (node (lf 120409073868947) (lf 13893198023) (lf 3473789) (lf 7674638259462424887334)) (node (lf 1035927981061849222) (lf 1859747) (lf 918820093944234012) (lf 1035927981061849222)) (node (lf 12550824099) (lf 958565) (lf 8456699956) (lf 12550824099)))) (node (node (node (lf 1409359877) (lf 105015911211163) (lf 1711434936395595868) (lf 105561169920064)) (node (lf 2214731789) (lf 1035941177349128326) (lf 3522875) (lf 7231799291609604079624)) (node (lf 4228112411) (lf 1728659) (lf 94564442800139) (lf 4228112411)) (node (lf 97318390292645) (lf 8120770601) (lf 102262634922024) (lf 97318390292645))) (node (node (lf 1237127) (lf 69823350956087) (lf 3178761) (lf 125352782102600)) (node (lf 12013756563) (lf 120410282221763) (lf 3457357) (lf 7674737322161552801800)) (node (lf 12953329823) (lf 122060489179290) (lf 981896878281670732) (lf 12953329823)) (node (lf 16040468655) (lf 1941677) (lf 126451891093544) (lf 16040468655))) (node (node (lf 42334217805837) (lf 106115691421873) (lf 3162391) (lf 855760903269236748)) (node (lf 1515669) (lf 1062963875027697860) (lf 3482023) (lf 7674737332057157451802)) (node (lf 55528894341157) (lf 122610177917086) (lf 8456699915) (lf 55528894341157)) (node (lf 105564995961004) (lf 1007735) (lf 102262634922036) (lf 105564995961004))) (node (node (lf 1187975) (lf 15235326147) (lf 3244331) (lf 999913474740699216)) (node (lf 8043618171440365453450) (lf 16040714439) (lf 3383707) (lf 7674737340853250474026)) (node (lf 2751782921) (lf 1062975421309026468) (lf 85769960816668) (lf 2751782921)) (node (lf 1387172460461588500) (lf 8121147447) (lf 100064014434358) (lf 1387172460461588500))))))
set_option maxRecDepth 524288 in
private def p13004 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe43c7451780b2015c1c9839b01fa145a3c9c05900aa0cfa3c8c1fd092613a4207478f82a612d227bc4f70751146e02c805509fd10e61cb851a87b7115421c83da8f1b0c4c170478b838205540ba4789805601d2188c36101020c423c3c129043e03e2200c401085506460de81e0829f053c0c8478583a61cb23c1c74306611e0626c84d08387015c0e1809880f700dc03d416982d2060a0cac1950eff052c0c1477d80620072033c1db04660f1403381ae81af049c05e80d68ef708e40c0822283cf069c055807483bf079c04181de89531cd42544779848e07c4111477780de045a3bac5930b2a0e5c2fa459387360e4c2c9436586ca1dce26c85048ee302ec07c476f8786109a3b6c3bf084d1dae1fc84548ed307ac24981fa8ecf0c6c193449b89361cd4252476583161cc23b1c36d07491d86161833a8ebf13541b143d787ae10a2199c35306651d761fd840e8eb70c1c1d882ce8eb30dc41b7801c8e4b0d2c392475786360cea3aac0f50ea70c6c19e475183a606623a7c18b074d1d2e20f83df081d086e12881ed09fa086a3a3c22d084d1d060c582228e7f07b410d472f80a2012c39747378e8e103a397c307059d1c96026804b026e0422272c4e5081d1c7e1b983a48e370f141714337866e1212279c1210402034a07ec3bb09e5030607c80fd01820cea23dc37708f50d6e196835a89ff0c6c1a0425f84be099c213426b84d6109a27cc3bd0755094e1298255046213e227dc343086513e60f882288497092c04c435d825e0d7227bc3d306e60eaa23bc13b00c6112423b44f5860213c21aec1cb06b913ce1b683aa835707b410a41a9835606a421344f183960f4a228c46b08a113b6097835a8027004c0b244eb8146139e00f844089c30ebc25c44df889611ae22e80c484ff09fc13e83f2841b072c12a420789a213641b14039840e0fac106400580720012175c41108d50a6e175829a888b046422244dd882a13fa26dc4150e6d0116208873e806b00d4022433388260cca197c413065d03ae02680ea81db013407640618096018215cc0510571035601b80d481a700dc06942b780a20ada031c04b00c507f61fc81fc83ff0fe40ff41fb87f207ea15dc051057510a62088428842b105410a433588260cd2198c41306611316209871e8437105410d4219882a086210bc415042d10ae208842a897b139c262449589ce125225cc4f3097112ce27984bc88df13cc237400789c2001a22ec4e108b900862758020886313ac21844af89d612ca256c4af0959127e257849e892712bc2494489895e1222239c4af08e5136626d84d8899b136c26644c189b61302238c4db08e112fe26f84be883f13ec20f44d189f2107a25cc4f1083d115627b841e886713d420f40078866001a218c431000d02e605c803708a912d61fc87408947104c3a5442d882210b2164c059059101de029807680eb014c03a4173808205ca0bbc04102ed05d602081748323015c0c844a180ae1c9206bc03f01ad01ce029807280e3014c0384047807a011a242c0550e3503ee02a80fa81f3015407c40ff80aa03fa22dc2810e5d110622084ed08b6031223dc37500390c3e16d830e88d3124422bc4df0909028e05184dc853f010c14f4125824a0d8213bc4d1094109c613b842304e1114e25184b8889b13ac2344445816e034a0b7c055025602cc179809882db13b425a407b80f6114c06a4097810a025c0f04001840200020b4c44308fd059e22b807a8043113403d400582ce05ba001c03502f600840224001806a0004268847b02da00140018168800300d4222846700011d360c981dc889f113c03d474b86860c641a883308307013c0c14749847a096224cc50108cb13cc24c4139806a028408c813901a6118c23c41a580a602ac0d284648e8f107c27184f309e11d16146837e8e871404264c4f30991139627384e4894b0fe40f681fc892f129424b442d88060d54216474183da07ea39bc1ef0482085a27fc3f903da13fa23ec4eb08f9110e270844289bb00e40be84dc89ff07ec255821689fb13fc24b44dd803e0112224c4ed089111ae21e842c88cb00a4038445188a201ea14dc27906520a6a21ac0b908690006022800101a510d621a807a88c71384231445388c613842284435886a114a22fc4eb08bd10d621a846501a5115608e80d2886f01ec23584ed089d03f602a80fc82d3034c022845f09d610fa0b3c47b00f610dc22a400d82ce00340b444398872137200dc00f00360592277c42b087b13f421e825189de107a127c2510126093a255c737092d1236279848c8877136421d84ab04b505460a8801c894b10f4252473f880a10b239ec13704b505060a0873b819a044239cc41108591cde27f848a891f07f40a9c41f02a6123a207c3f5081d131e27f84c68e6b139c2474733877a0b0c16f431586c6139427384d686170c2c04283148407101411f82028e6308bc114429d80860a720a9c4e709e905460a8815307e51cbe02182f705390d76180809886b306fc1e9409586ba02541ac472d883e096427884f3094d1cae1e28729846e109a393c32f083e131c27f84ee8e4b05540c84723832e1c8620f848509be13da38fc34306611c7627f84fc8e37030407d431f87ea0ffc207431d863a0c7c00e47198686104c1a88319065d1c5e0e983b3032d1c5618283090c95) (ReplayFast.packedGroup 6 0x244046803d006606d403d808f065205b401086c28083010401e86b1006a1a1a003c009002a0a5416580b7008200f4011800709621aaa003c009002a0a54165809100fe00f4019800706261aba009c0e1016e010401e80330026012c01180610d821ac435782e904f20464083809f018a027422c845f086205ac2224061851a018203cc78106d1001e011804b016e046404f800700c5004e3d2801280430d6c15b401381c200f4357868b00261acc004828d03ce09b2009c03d0d820ba402880410d6202dc0da807b06521ec436140118142007c02180e1053602dc00080c3012201fc020803d002a00240518011059201e435886af023200843598013036a0294345807500e608dc08883390d860bb4194850880f30c14184854080430024050801500220a541dd80208027008c19680b70d5e046408380c508b2117c226801301d61b0c19c86a88023028402182d704da0042003c44b0892118c04780d500f20a5c003402184da010a008c0a105b2028c00f803d0022012c34583090a15004605080a3003e010c070803d00221ab4357401181420b6416580a3003e010c070829b016e00040468041007a00cc008811901a61a2c343868905ce029c18481b500f60084194813b0d1a04043418105867203ea069c119003e0a6c05b8001008200f40198023020e027c26f847708920c2404786b1036a1aca051c2d500c101ee08c80a500f502863d280a0811f1184047844e8143007c151409d816e1142010c47908ea118c010808f85320352030c09100fe0c32021c03d003e1e943dd86b8800f008c02580b70232018c04f844b088e118c003802102d6034a01ac09100fe0c3a00fc2ab0001004e091832901a9000615480430002024403f82b306261c32000c0e10001000e0e9825c80030aa414d804301421ba405186e700021b740d3826c8003010c01f86d5016e0104371801f0d9202740008035089601840c980130dc2110400140358002010c01f86d5016e007c235400180861b2404e803f0daa02dc02086e3003e023c046807f0022040408280f9042604e4375812103720804279800108ce05ec13b86e1048a095c0ee8193033e00d437241398022023407c8213011e01fc02182630f0e1b943a680358082010c371814b036e02740c1847f088605fc01a40a38536010c01f80a10daa02dc02086e30552023400880a3036a10fc23e845f09e61bac09c810102d21b24082878701f21b94109819482d30a6c15480a1008604e4080807f001201cc15982b10dde0b6c3764139808600fc36a80b7008213ac37140a18552010c01f87a502d204e4050811905661b6a050c2a90536010c020803f01421bec36d870502fa028a050c2a90536028400f8043008200fc184813b08f2110c22e84e70146069436b44e7808600fc36c81a5816e031209cc2a9056605a43d282a90536010c020803f0e1a1bec36d80b70f52095c13186bd027105f605b84e682d31e94154829b0142023403f8043008200fc00880090202041c081868f0df61b6c36686df023201c407c8193042605f40d281a10dea1bfc0018149036e05a20bec011011a03e4109803f00861b6c02086fb0e0a1554051817d000210fc389847d0f0e1dfc37f468f85660aa22aac043002206d40dc81b70e061e1c37e40138012004a031c10700c5137e0118063813e018a23bc10708ed12c604f84de8553024403f831305510abe1bd82ad87da0c9a154c03d00861afc18483990aa90a6e048807f06260aa414d8043007a0ab435b86b505421ae2156c29b05520aba151c043007a0a8c35d82ad0d7d0abe06f82ae870700fc01e869f05421a92151c2a705450abe01e86930d310aa63d282a9055e0aac021870d01be1b42154c04305360aac38480df0d9d0a6e34a829b055600f4192809100fe1ee4186869885370c9415486950e161a3c15582cb05da010401e80330d321a4416a83830d2e0a6c13c84b102da0ae2347c03f007a0aac347426d8f5209ae136826a8e170a9c34ac0430f4a0c943688043007a0acc34a4179892607fa002c17900091b76047807f03c11a6e07a81f104490aa634d83250d361c2c154809100fe00f436e86b505421f1236ec0df0d350aa619282a9012201fc021831301be1b72385c7c90d361f1c048807f0086037c3da870a8f931a6c021803d01be1ada3e3c3250d351af610087128d37010c01e869b0d2a1e9415986d08d370aac01e87b10d350a8e15186bc8f8b0c4c35c47c386d60df2385c3130dbb1c34363c2a50e15137e08384de820b1b1c36e81050d911b1e08381030d8d1f061fd84288f7f0b0c1d246a789c61a1624681fa8d071a0c34281050d4d1a0e08381030d05137e26f80628a13142403d47bd8f6a1ada3ddc043007a0a9c35b47b9808600f415386948d43010c01f803d054e1a82356c043007a0a9c35647ab84621eaa349c0430d260aa415786ce8d27010c01e869505421a4a3dbc34305d51ed615482af0e111ece0ea825c8f63024404683608f5f09643d6c4ad0a0d1dde11b87768f5703d408847a9811e01fc0f247a7808601041b5838a8f4b024403f8312800b06d400247a385b209ec16447a18462109a3cfc293005a0dfa3bcc22d0ef11e760898111004e01d23cdc2c305c51e661dc805f05a7115425f82d28f2f08dc1e2806f035d1e5601580768f1f)) (q (ReplayFast.packedGroup 6 0xb1c19d43d7841e050c138426989aa14041eb836284c309a4130842688fb0db41d3446b88d6129a23cc0c30ecd11de1b9845888eb1eb41ae446b88ca1182233c0e9094511860f6821688bf08bc3a0445d88b2062c1534459877e1d3a228c06f0e3505261e28148889f0f043a24009845e0022226c3bd0f3502de1a480b688870f0c221419987f206620edc3630ee61ce20ecc1db03b20262225c3b1097105a61a9804480cb01940b4409f874e027c1c64449837a0782223c05300b20b8a222c36f05160dea221c37102c20df21c2c3850c51110600e80f1063d10f61aa8206837f07b40df435982b20d62174c34305d10fee0c081aa87d7015402b8228822f108c08b422586be00440978224837f08f410b407f81e601fa0dec1bd037e0e9a0e3c31b05a105d60e38174870b187411d860c86bb08f412d4359839e12a425a433d870a16fa158c40b03e60fca0f2c1e505610b6e1dc819c83eb056425a41f383e607d400e400180021452158c60f048217ea10cc23d0e72126410c426780de0b82129c3f10411092e1d8810587f204120f2c23f047a17e20b6c3fb0879048e11b842f084d024611e812280ff0c8c19e4015846e0db41df818b074e005403f80f50122089c0e5812f04a501fe1b683bf03160e9c1d582fb00fe05b4164407f802a0db41df818b075601641d3823700de05243cb82c1036206fc0b081e500fe02c400e80f1022500561b683bf03160e9c1d5805905b600540c5836d077e0eac1d382fb0882099c1f5805902921e5c160830f0f4e0d6200ac18b06da0efc1d583a705f6110413383f1046e0164164801504f6092411380ef0132076415881ae8493092412542db888208dc07a8091044e1ec41ae426780b208dc398822301de03d41248099002a0b2416d82670f2d110611b806503b606ba03ac02900e910fe118873a8307124c0c143318662094221ec403080a181221ac23f087a048a218c77b04b10afe15f801c833f10b40cf85028857100c18c83570f061ce2207c06b022d0d961b287388803129c001406383a6018a197c0f509fd03ae1fa80ea83270d0c0c9832e87b7074c1ed4331898e0cc21ffc02b02290f8625c850108510c561838314839307240b94315862a103a054c111022a02a403a438b8b5205642e6438983a2065a0e7c1cf04b10e0e029805900fa022c3c6435b861e088a19bc42f05b50cce1a18332828303340a0878902290cce251835103250c7e112822700ae0c3a188c05500ae089a187c1f703f20072186c3f9091d0bfe274874a85e7088c1d083f285db0c1c1a4820685d30d440c98718806f00dc21a42e786aa06943e0426d819a09b2021c24700850b960ac81fa80830d5c02042dd87160e2417f829c85b70f043d042d782fa08fc3d742d58d0a1402167c15904ad07761ff81dc82bf0c1c02f82ce827304e41ef83e30f2105760af815d0b110b46066832685730d5c1a98650856f0adc32a83470afd0ade1a1834b0af50ace14782e485630434193413987ea04e2155c30306c50aa61a18560854f0fbc111413983ba10cc1f08138854b05642db42a3854615dc1a4857e85470d341a5864a85370a6c1a4834b0ae90a6e324834d0af90a6618d8297806200b4193421b87f2086a148c23f0e5909de0e7872c8087083c021425d839a0972136c143022d098e1aa8428836b06d418f425d8262097212bc1eb03f505e60bc841e848b017c168421b8ed2107a105c22d03e2091c112419b8e42066a100c02900e507f60f5815703f5079e19180f7067907761fc873683731cc40dbc223025203ea0dac1eb0d4d069e201835705d506963b98362833f0fec272419987ea0fdc2fa4195800214ca0c9c4c90ebd060e1f281fa82fb101411f842a82db09ec1bd416b8416049e09380bd01f505a60ed81b282971cfc25584b482930a4409dc16306fd04e639a81fc82470f242004121841e00e208cc23d09b9041620a821a81d710441fd873680f304dc03c40d5869a1e62069c2f3062100261df8008818b0d0c19940b787621cba008c12b0021029e0958104814b08fc02240a387761d8a050c12b066d027e0e084a0813b03d419f4091867a0fc4114408f809a013c39f407b8602071404c40618822115201fc03f00f60eb4030872f097e130c24483f9075a115420883bf0776012c02785250aba02360af819a80f701841d680510096013c1df83bb0a3e154c0af819b090612042438735098e1304168828500f60c9c06181fe80f70134028831706360cd42a6406187760182031c7210331018603083bd0a89018603183bf00c1018e1d6804f0096057c0cd84830e6a12241fc81fb07c6107a030c3bd0a39010e0f882088083100c214403f8a260eec1cb8526806b0db41dd837c80670c04276401f872a007a011c38f0736169a010c01f0c7a0e6c2d2401f873a0e642dd401382561dc2008c2f906720d7a004c18b0359001e01580708003001c000809100fe002414282a506260e0a004c04301c200fc01e800700020a6c048807f05561a7434f80090d4a0c3401a82cb05aa1a04351802305d209e40318447095e0ae2004c0070d4100160a48004800f000414d8043003e028400882a701c200f400a800900260a54165800700821e9436086af0d160b7401080a50065008605b803d004200ce13686b28043046413c82e900a2) (q (ReplayFast.packedGroup 6 0x7620c3c001088105be000824882a300040f9413f80020c3a08fc001038503de000816e8133000404c401d80020072076c0010639036e09b87b2816b116c1c6409f84b206040e6879681270dcc04f4081812602040f0813e815b0f1403781b0814f08bc106407783160a9c28140478822104c31b804701b60c6c10f83bb06da09840f3807701370a3405640778002104402384130c6e036c18d821f07760db413081e70ae614ec29e8539082a18bc0c380a70b9e01dc02f865f01420b141638339061e054432c822b0c42047c14e818f031a0e8c0e98661003a199432d80b505de06ec0f180ed013610da050c00106360eec1b6826103ce03f40518341031e063410e80a1060203dc00e83d3070e0a2c14141e7800208c407a832f058e0c7a0c3c4110c5e104c31b831b043e0eec1b6826101b614f402381e706761d5422582c70ae607dc0c78187057e173c03b862100be074c0ef865a84c30a4c3cf8326830f000409d818684bf01dc3ca8027064d087e20884e90c7d04e603b879500520e12060c0c1043e120a060c3bd05860a3c1d4837309e902763b0809d07da030206dc4110c8608e40238419082e18ec2f380db062a15cc194863f07760db417f8621048e09843a3825f0bfe09940da866d02ae04e40838385089e00243ca865c85ff106420b873d095a0bfa194c41109d10c5620884130c6e18ec1a7831b008e10641ef80f509060c5431740db882218ec209863706361d5c3b0862f06160c1c33f863308b619e4194866901b619ca23fc23101ea089a060c2c3051e030419f444b8002112c23f801c88f70fcc21dc00108f50da621d8368832b104c393400180020e6c0ca4511877e0e9a286c2310d35131619682c887ff0f0c39441b3846e01bc1e281b2872f063c114402f805e0ffa106c18b0eca089c1f781f1025e083422c42af87820a34157415d86e205341be415b82ba056a010c397072600821cbc01f00420e5c2d44037809a00da215c0e9085511ae18e832688970c8c190801c884b16340e985a087cb140c17d8458876f104420a861c860702142aa42e1877e0ddc0c483a680f7015c03d42bf845a088a10dc4110435001e170800705bd0aae1db83b5049906a61d882508327039c23540ff87ca03fc11b8581072e159207fc2370afe1434288822f0ada15a42bc857101fe15ec15f82a30aee064c26a82ab06aa16120c9c41507f2112a07fc2370af215c4117856d082a15a41fc81930aee0c0c1d880fe832708dc2bc8351063210942b8836b08460a3422781a905c60c2415a8192857f08bc15f43e5846e0f9215fc28d09560afa1f2c583072215c210bc4650992085c1f284c488d711ac12d457d875e16aa1aec10306b915d6120842c808b0904022440982da1024306419f8482067a2b0c0c7019e0072131c40304c5029e11780a680cb08d4032413f841e04fa0b9c04b02e5089617c8224888308c422042ff87ea0bfa0afc34b02bd0f6e1d983da811b0edc046429586921d6a0a8c22d063d00b6016815084f700ac13d82d9052915763de870c83b70d540ed42eb86aa0baa2adc35303b5155604083608aa7074c2a7c403047a1d243d6873887130ecc1c4454d80be0d34390819c8a8b0eac1d281c507a5150e0ea84a70e910e161dd83848a8309042e44435882210d229fc23d085913a61ca83930c8503fe1a184e880270c6c1618013064d02b61b6828f07820e142268029034602b207cc0f901fe04ac19d45338226009c08841b9845e062c25880150371149e1d581b105f61e8a292c3bd0f7d147e1df818b045e06c228ec3f90e59145e1a6841e8a2b08dc08845138bae0c1c2e84273884210941394275845a09d20cdc3b900be0d340cd415382a60b3a285c3c7056a028a284c12f06c1140e1df818b07550a3e16184f8815b01c4056873284cf02b4038406b80d60a3c1714209878a099a0d0c3ef07ce08220c8c3d305f60eaa055c0ab0342064227fc2bd077a1c7a1c2c36d06fd0b961df81b2815f09e40b38453057500f601e80af013109fe13f877c8107020c04283d2839f073c25482e483cb07941c244f3845e1cc4094822289e309040ed435f86be146c04c40478822105430a4025804a011a21cc51708710fc602c805700aa08ac1f8834089db0f04146844689d713ac2a183430a7d13ae1a283490a9d13a61a8820687d708b41f544e787661e1203cc34b00f110e6257843885d7090417544e58116021c1b044df845a089a21cc4390ab50afe18d8327019e033400980c7057d0ab614682ad089d07061a081c10675130e0a180cd0eed061e11784c3030e0d6a261c01d01ee0c7a258c36d0032062c0fc845901fa1cc417d80f7059112be02b805901f904ee1e18293027501ce0c5822f001206c4055807289570dc40b0844e89430d2c25c41cb83960e9a152c2fb09e1056e2c885f102b6170a0aec15d054a1752247c0f504150bce0c5877884430dcc1d340a18442028417940138682004c19d438187820a341bd421582ae113a04ec2c3013907be18082f90e3d02fe12081ef0429029e1df818b044e088c1f780bf014e0eaa17bc3c10701094e1f48252818304a410f80c0853f07bc10b41c1825603e20b9c04f009a1b120aac155038205ca140c2f705020a7a23ec3bb08f9120e1618340849b17441cd8586827f04fc126827088ff) (ReplayFast.packedGroup 6 0xea2053c0f5014e1d5204fc0b101861294245848d09fa129c04f81aa816301bc11b8777022a04c40c940ab894a0bfc25a40998686156a04bc405048206c2040c3b3059e05642488457033901ce2df839d0c81010e0ac8388807b104414840398b5a17ac0ac85d0804f0d540d2826280230cb404a400d828a0262003c007006a1de40c780ef000e0db41dd800d07d20bcc008400d845a00e2003c0ef045a1de40c781f102ea091c090800705e6003401380ef077a1de40c781f107d6082c12380bd007a0fa41f3820504aa03440b580cb033d00f6077822d0ef2063c01cc1f102ea010a008c26102c9001e3bc818d03e20fac1798247045a083c040812f084e05ac00383d704e203440a382c50131001e11681f1048e083c1798779031a04bc077818f02ea068401c80ab0162001c06c8116800f1de40c682f303c202cc0f883eb012e020401e812f048e08b40c780ef02ea083c0d0820b02d6004414083a3007202f4068800700e60a640e0817a825f083c123812e82d7091c1168779031e07c40778175041e068412982f303b6151419d809707ae0342077c779048e102c077820f02d60f5c05580e481df0dcc20580ee825f108413981e1028e09d208fc12f023d03ee1b68149045e01dc0c584590a060ca40dd813f054a1d9409484f301f6121412e402b87860db400a818b070a0b74147802a871b11d429f437d8c620e6c2d1437b895a124c24f81d886eb190c30f823d0c250dc60b1816100390cf62a085c6865f0904029417b8de61ae437c870d0e2205ec19e41a382c20f040d181f3062107560ea8264864f055c15f42f582ae0df20bcc3f902f105d63c58175044504ee1e1837102c20dfa076c3ed027603b2176c15703021c8a153c3b30b8906461b6819082a30db4292401986360eec1b682a7003209840a8412786320652068c127081605aa017c0d1005e0c9a175c2c108a1032e11a814301950b261848052855b104421e42a983e2117a14dc40707920a6a133c02904cd0a6e1aa831c80f71d84292828f09060c0c095807a84ab0ef43b082c303b5087e32b83490c9d068e07582870582068c17141dd831202b20edc2550749067e160801c82df0ef415e82f505bd032e065840e82b70f1c23b40778586140c03b83ed00d104a60c5845f07ca019c0b7411d855a0d2c15440fb831611dc1e8812881df07c4153401986360062075c375065d00c6201803081430fc405040c187620bb204ec40305d501ce3c9844a80d3030404e4037823a00da029c40303b5009e1c9803501d6056c011802700120e6c2db859d0b32067c2d74027806a087c14d802308220e6c2cc837b03b900261df80090a3e0194029806901de05bc1f283ef087603c43b2400f831601cc01580270016003c3b382ab07de03ec3b242ab8a060f941644275841e09d210fc0350b2503be0c5807709be087417d80ee81d7008c01a80eb02b70e4c1cd85bc81d70f4c1c9821f02b603ac15583490b550aae3ae815b01d6138c1a4848d0719087e15583b90bd2087c30043d387260e6c2c5415b82b617c40da8608833b07440ce438d8bd20b3c30041278ef2082c3c5812700710b76117818b05b900ae039802b0a3d001e16185250a8a020c17a8006848b0d3412242ab8556162c1dc85aa842f194c2bc8619042e18121c3c387084902d61b980b4870f07541c340fb89e603ea1c3c1d10b950dee1d8857c81fb060415a80fc86bf0fb41d24177877605740bb435d87660ec42e8402780e6009c28f42558602151203cc30700f104a61118255044604a4114435b87660ebc2ec433981ea0c841638340863b10441f041c18e2a0c7200cc019058e0702197c2c109f10ca616080fc863f0ef41c1843a85b7017c16d431d8c5a0c1c31c419183220e9a058c0b108910c561d383a900b210ea150c55d05421b1c35c42a18f6a0a8435a42ad8ac60d1c2d941d9837e0d7425240cf89da0ab422780c7019e0762188c2ad051a12ac0b18000861f146c27541238786048a17fc15701860ab217bc2ad089e034406481d885df0ab422780d1019213b40ec42e787fa102203bc22f00ed0b7629383a680e70efc03942bf882a1e3a0afc3b902bd06ee18881ba8563033428a42af8842108c0d6426d878209b214ec28502ae0e12016c28d005906be0d781ac843f05640da417186d610e4222817106f50806145820080630d2c10f402d87820abc17b80c90059008e0188399004500c6010836b087200c41e1844306f61114100403180420eec018417185ba05c4100c36b05260a72018c0210f860dac1bd80310816059400d815d05b900b6222843906f60fb41f3802c835f08040d7426d8872111414682af06f60dc40f941a7847a069a072c23504d900960728025064d0a9e18d83f2853b03b40f1428386c204ac1a0402d805a0c9a0b5c1f1048e05ac105427f8772153213ac24704e909a61a3842a84cb12d4254874884bb0dcc0f142498192007210fc35507ea09a410f84b884571044277421f87b20f54173421d845e117210bc24102d20d4c07482170a01044e11b806f022506c61a987b6816b02d438f40ef81de06c2106c2c3065d06ce3bb825d036502b611b80ac80030004235407b800201ea016c001005907ce000856083cf000413f41e380020ac20ecc0010eb1070e000835e837700041ad41b18002)))) (q (q (ReplayFast.packedGroup 6 0x82050c53707620084059862c812b07dc1cb403f816600fa031c3b100c5024e2098330811f0df41aa86428107104c27d407b8766056415f4077851604ba004c42f0f410016004800480df096430f406b86fa0e742d8406986920c1c1d983db08aa00d41e3845702ae0572031c349021210ca018c159006101860ad807280bb050c158404d876604dc0264051877a0b0c06c831b00d60c7c03d404f83d20292026c4a10801012e2f5856900be1712015c02b088a0aaa024c3bd057a05bc1d2403f805606e2004c00900670e6c1cc80228053062c05980828027125c3a44009807e148401480130a1e00cc2af834d0a8e152c201831b001214c4026804f00ee1d84297834f043100fe01480130a1e00cc18d834d0a8e0024298804b009e058c24084fd00ba14bc03482c30a6a02841ca85588067002429880130a1e012c027803f0a42058c2438471006500fe01480090a6200fc02480950a5e0174232855f0a861462024c04908e6107c208855e8093002429880130066143a01fc3f90a5100a6009850f001214c42a8802900671c942ab40298026143c1a3804d00a211b426380488027155c29480130aa2018c267849f0052023c29740298a52155c00985510686104c1fc80610a42018c26684d1007e040407f80290a5a012c02781f10abe0d4c00a818b0552156401983b50d9601bc2a34063809a128c2a54013801201842908013014e14ba009c0090a6214a41fc80610a42155c026804f082a023c009814b08ca13f40618157094e06cc0bd854680c314a42ab80610aa20d0c20980090a620fe4025804f00c50186026804f0a520184297814b02b21462030c52907f2002429880290a5a155c106850d0a8e157c11c83b90692104413b8518805314a42ab80290a42018429780090a62029c2a880930abd0186004853107f2013420a80ef04760a7c2a384fd02f500a600485310096013c01480610921018e1d98062812708fc0268051018a1d0c0b4408d8686104c08a406188ae058a024c04906690176047852880930c642a540098abe00242ab85290aa2013402880c506a6132c26784cd0e6a127c282808f0a5e001c296840502d210a411c83c7043a1484014c2cf0a31004e24d808e801314a402e850f0abe155c208804900260ce407a820d0a8e0d2405b84c1022a14840c580090eca05cc014813e802701842ac852900ba143c11a804b009e14bc047849d08ae12fc04685210aae012405b85470636004c06c80d1015a01ea030c52900ba143c2ab804d009e018406580150a8e14bc1a4824a80c3017428785290a421464026804b009e0564040852d091e052c297405d8a52155c1a5855f0822013402583f900c21484049841f09a211cc24484c10216017423c409387661482030c3f90aae0d2c2af8093097612fc27e8061011e14bc04ac0770a8e0ed401585588127155c028804b052a151c026804f00ee004c297828d020a0ebc2ac405d850a0144025804f011a15640b8828d0a8d015e02b80590112022c27b40538aee188c09b864a807705b41738652806f0ecc07d403183a20b6a00cc35508220064060801905960c1c01883cd0796014c04a80d3065a017409a8133007614241b08675025604b4120866b006e199a01dc2f905fa19ec33b8051007602ba02ec053012a0cb400c82cb01a60f741838031079a0f2c201835506960d9c33784d509ae134c092846f096612f438e82f905fa02dc39c80450cf619dc121803b04f20aec25b845308c6059c02e80b90655014e00c82cb060e0d54185867c80630d2c013401980420064029824100620d2c1aa80ab06120e440138363078e13542648467091a01cc1e0821302a2028c2f7860708b612942058093018602f2055c01900620d5420180ab0a0210a41e383c106da05441d381810c6a03a423384cf093e1cfc2f240ab8032123405580310bc9014e018834b06aa100c2168501091a11940298365061217942308103094900660ba80310a920d2c080821306aa05f40e0805306c6090426a86030992102c23380190c8d05d6018834b06aa1044326817509aa07041b14031882200c20bec0b10c560e3c31640b187320e44039408386da14440c88083016105ee1a481a882eb0fdc2704109806a1cd40fe405d80ba04d4084403d87f2147415f841f039a055c24f83fb0359001620884b90a02129c2198495047e00f412d81d7000900ae257802a82e30ee4122416b879e13fa050c0a10ead0596205817082c70ecc3a8415d88fa060438b40238046054e0ab80350041008e2c785a9004606d42cb41498c3e074c2e6411b87660ec42e680cb0c5902961188222800b07ac0be80a50436080c178811b000904362f983990bc5004e18d8767089a004c0868482822b0fe41d984d08057045401541478c3618441cf859a828b0f1c013412f86de0dfa090c5c90bb608f42e541178c52195c09b8584822b0db4281816102c612c4163801c81f70fe40a9407185060252005c00b03f21d9403840f782ba0722056c3ef07ce0ddc1d081e701590346037844d01b20b0c1e2852505c20ea41f683ef07ce061424180d103ce0b92077c23b013d036607983230905034610480f70675032e05e80c901960db40a484af06e2077400e40cb85120baa05ec4af062102ce00a80fa816306f40d74079876201e2019c033044a) (ReplayFast.packedGroup 6 0x4b2004c0210012055c03b801500ae0db41bf829305ee010c118800d01520324042400d804200240ab805706da0dfc14982f700ee0224021400980fa0ecc010802d001200bc00680e7008606cc045810d01a205ba045c41307f2107c0c18092811303c4042408783a612b4244808680b301640d7402f802a06c4187802e810f10c438b4085803a063c18a83ab05f6131203ec015021601f402183bd005d01f600a807d023a021c1de800d000e0212043c015023a01f411881850286033408880858162039c199402f846203d4048802f046203d40948095049202a203ec42f0f4201261dd8020808703d4021400d841600541188095001a02140a181110a661e7403e816b00ae1034064843b003a11ec13e804880fb015c1f7813f050e0122006c057027a003421f4043823e016403e80870112022c0e18042823f08c4213813d023e068c02181af06020d7a09ec231031a08a411383ef0395047e0948231012a04f42998187027e0074114807f0606047a09ec42f001b04f40064129825205dc0d7412f81860424097806902cd034606880e701ea104c1a184a306a2133426484d109aa0664016804706c5005600a8020836f0c1c077404381ea010a0dac3b30229011e0238162835306a408a41b382f603bc1a880f683630d0c1a2815481070244041404d821a029c00c81b1009a02b20d8c4110189001e184800680870cfc02141af8682010a0d2c2c30085068e162804282ef0b1c02140f581ea010a094c321008502ce25781a2807f12bc01f402b877e015a014c3eb025100663ba8019016600a41b583c3005500a605983c3005102ce099801902c6031420880b3021a0d240bb830702de0d540bc824102620d24107830b0ce2081a0bcc2c9000d05de0868133018a04d409180a7026e05e200cc0c502ee006408640b3816603120bcc38d02dd03460d283b102c602ee065802081670ec40b1810d034a05dc0108019816604cc065801881370e0401040198032029a036c3490259006600c816e80970fe40258662806300c4050406181f602da00fc00704da007a00bc02100c2026c0bc400b83da07ac0684001845e005c02c806d05b2007400080bb001503ce0798042835b071c02141ab86920272019c033042d012e019804a80d700cc035403b806600ea029c03300a504860198120822f00cc08b41a980660cf2039c03300e500e60198038834b00cc15341a18066087a0cfc03303810676019835c832f00cc1ad419380660eda0c8c033070d03fe01980fe830b00cc289417d806607920bdc033057105e601982a282ef00cc2954175806618120b9c0330c3105c6019865082df00cc2f6416d8066183a0b4c0330c4d059e019860282c700cc2f5415d806619120adc0330c450556019864a82a300cc2b2414b806615fa0a4c0330acd04d601985e0826700cc2ef413180661772097c0330bf504b601985b8825700cc2e0411d8066175a08dc0330b95045601985da821700cc29141098066182a082c0330c51040e019864e820300cc30e40f78066194a077c0330cad036e019860c81b300cc30b40d380661722068c0330bf1031601985f6818700cc2e340c1806615ba05ec0330b3d02e60198584816f00cc2d640b18066174a057c0330b6102b601985c4815700cc2c640a7806615a2052c0330b29028601985a0813f00cc2b5407f80fe010a048c31b0085023e3b380428003111c00040838676010a040c7530085004e00981be80df00cc3124061823a0e6c15b403d807a05da02fc0b1000d00f61dd80f7007901461508006809f0e440034047860a001a021c0330b6a0e74003401786ee005c0c781f7012a0a3c0db403d82aa0882014c057045e0054014402380be0202003c023073617940038020800b0fe421a8004800f010c2b880a5000e187c023804f046e0f0c02880610c260dd401e4061808615c400a804e80a30144030862c809f014431680430ae20294003861f07f2011c2e6804f0262000c25384b900c30d2431c404f80de030c00381490b9a01840218571014a001c30f83f9008e020c20f82bf09ce1c8c24986130472060402781fa8107014431680430ae2001c30f83450c6a1eac30982650c8501be00381490b9a014431680430ae20294023838b02f207fc1a28491091a18d422b84a7032e01bc1ba8181047211fa030c159004501460108007008615c402883370c25014632180430ae2001c30f823d013e02ac2e64043800e187c1fc80470086190c1bd806100a218b2030c3b10a2d01460218643000e187c1bd8507012201cc010836b004608540ea40438c26010c1fc80070c3e011c01186390942129c06d404381420ecc2e6400780420db403080430c2601442e683b30bca001c193844e800f010c30980510b9a001c2b885e50c5a008c0fa8469006101860038571068e0d3431a862d01360082021c0070ae2010c1a58638808701442e683b30bca011c3b58457008602b42fe404380a217342f287790302010c01140518c72190c0038571069617941fc837d011e100c00c861301420a6c030831c800f008402886130c7202942f283f9008e001c2fe81eb00c618b410686350686020c1868735014d01462f28153096a18e405285e507f2011c2498735083e020c1a4863500a218b2056c0fb004502ae1ac8022814f0bfc12b40a58236)) (q (ReplayFast.packedGroup 6 0x3fc07d80e10de2014c08383b105a500261c28020800f007c0cf830b0002000c01083c302c203b402f80070012059410840098002000c064802101f60214100808e800f000400180c9019a0c9406380df01ba03ec028845b0151001607780030042000409180210006001408180b3019d001600b800100060c1c06481050172045c0c98369001a0fe403c4003800600040828001000604d41fc800502b60084146811b076600040378169000e0ab40058016800b000c0008005069205a2002c0030002046c00280c1026a000402b80a0800b00040828411077204d41a6876b08ae00c2001c015033e00540ce800f0122002412f801700020084027807306d60eec2228261061603f4025804d00060014208812e80070fe40108001020604540778117000601a2004c021006a006c0078091002a033400480f300fe06bc17c8125021e0c0c03a40098042003c066808f06f20024048829702ae00540118001003a06440ef8013029a067c18586f70e0205fc07186b28047015402c4013825602ac05e801301490056007802107820a3404a400f801e007c0ce400f803e003c010801507f2015c0114015804a007c00a81d3001e104c0108103036e012400480b904fe0a7406a4025803e00540e9800f082600940138017068a08c40ae82d70082059c28381f10072021a013c41303a60094128871d008201aa012c021078e015c01a847d002e0bb200ac021016202b4126811506320fe41a2835708060092007c00f002a005c1a28021005a040a00ac00f00f60312007c021001e009c00a81730266100c18c835707f2009618e850b032900562098001047a00540d383f90049009e00780b101a602b41fc81a6801f00040108017068a003c058824d01a60484056840306ae0bbc39c81ed02ae0b52007c343028e0d1400b8021004a004c0ab82ef001e0572012c16f06ae154a007c1d3001d004e25a848b0e3a07b411e8119039e039c05784030e720d3c1ab8080801f153c009834f06ae039c040400d8002031409a823d0265002e1a181ac800302dc000800b001a003c0b7817101ee05d401983f90686025c01483b3017602c2007c00d001606cc0008193001e031407783f90686001c199820701ce03a40da805d0171003e006800b036600040c980b70076017c01383f9004a003c0848241008a09a4280814b08ca032c26d80bf0972039c0c081b102261e5c137872a804f04340988089068613c2012c001016e003400581b300be0094084811d008a140424682cf025900961fc800f8366064c0038343004e0ba410383c7056a0eb438f400d801606cc00080b70076017c099814702e604040038343004e02641748363078e0ad426c871f011a0efc0d4400b80be003c012800b012202dc0ce830b033e097c025800c804b000405b800b004a00ac0d0803d007e039c021815d02aa059c26d84990ae9010e000803d0342107420d80b7069203c4084811d048213740ac806c807f02441688235028100f60a3834901b100ae007805e804b017c0078001016e00ac1fc8025018900ae05b800b033e067404882d1050a00040c9809d05a6016c072402587f205bc0868133026209040bc400b801608cc05b801709860c3c01583c30ede00f40b080650122050c06682b101ae00941358189055d00f604882d105160a4c00e814301e60ac2015c01701220b4402f83bf005609ec072402b812201c2005c001016e017c005800f0053067c068802f07620574081832f02cd002e00080b70032002c1fc819300be107c249802106d60f0c17a81fa801f05ac049400180be015c01e800f078a0e0c1e2837303160f94281802901d6019c09f800106260aca007c03d00be0dcc28182b508ee0f1c0158057001e00641fc8017016e00ec021804701ee03d401e8019016e00ec1fc8057001e00ac02f83730a0611dc1e380170086011c07782b501ee01f414b803f0041011e02b8017063a08ac0d98239012205dc22f8297027d010e06883b102ba040c0cf8026807b00f40ce8042807b00f41f3809a807b015c00b80b700be011c1d68197036a0ecc01e808b016204740a280b4808f0084136804380ae02dc00683f90332008e02381390616012a006c01700c20084031800d018a04ac06d8023017100360318017082200340868043014d003600b8411001a010c04f406180c210440814063815a047408a80c30822018a05bc04901f101b603680b680e3020c0f7807081f303e401040fd8122078c02a84e5010103ee0d980110e1d03e60b2805e81eb06cc093409d820605740aa8167013a0362078c16f018a043409981ab0261028e081815d055a0552049c091034a01c40d2808280c301840b1400d8126003204fc149013e054203dc115025601ec0804061849a01840b340a1814205b204ac1a501460db41d581c506fe0254171814f0012099a065c02101960342054c0f9035d028603d80a080070f8c00184a7091a054c0fd409f802e03ec04f403f86da00fc054850281a30ec40aa40c9845e10bc3b640a982ee04fa000c2c1000102560d282de81271044077408b800e0472044c00702190216127817d0e0d0136026813480fb0c5c04883510686065202bc02107760022021c455006a12fc0ab815f01fa066a01bc3b102b500be1d880d8802b05bc03780b103a61472006c109006e) (q (ReplayFast.packedGroup 2 0x67c1858001000a10bc00180c900420f0c004828500160ffc213801701fe003401b80d1005e04dc11e8368801b000c002801907f20004064841101461dac25c8251083e12fc25384fd09260b3415a8083069e081c0b481d9028d002e0008005085e000c00c83f9082200841e181b102f6004436983ff084e) (ReplayFast.packedGroup 0 0x4212bc00f802100060f0c003807700020c9409d81f28003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13004 : (runProg 5 (evenMask 217) (s13004,get4 s13004 0) p13004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h76 h84 h90 h106 h107 h108 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s13004 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1358,(R u57 Z3029 57),Z5458⟩,⟨(R u71 Z320 71),(R u65 Z1698 65),Z3527,Z6714⟩,⟨Z652,(R u71 Z2023 71),Z3882,(R Z7692 u28 28)⟩,⟨Z1023,(R (R Z2612 u116 116) u122 122),(R Z5045 u124 124),Z1023⟩⟩,⟨⟨(R u1 Z38 1),Z1490,(R u126 Z3201 126),(R (R Z5597 u100 100) u127 127)⟩,⟨(R u7 Z339 7),Z1819,Z3611,Z6757⟩,⟨(R u7 Z722 7),(R u121 Z2126 121),(R Z4247 u124 124),(R u7 Z722 7)⟩,⟨Z1105,(R u117 Z2758 117),(R (R Z5125 u84 84) u124 124),Z1105⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1566,Z3352,(R (R Z5700 u100 100) u124 124)⟩,⟨(R u65 Z431 65),(R u117 Z1903 117),Z3677,Z6869⟩,⟨(R u76 Z795 76),(R (R Z2346 u110 110) u125 125),(R Z4526 u112 112),(R u76 Z795 76)⟩,⟨(R u71 Z1167 71),(R u126 Z2815 126),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u71 Z1167 71)⟩⟩,⟨⟨Z268,Z1635,Z3424,Z6075⟩,⟨(R u108 (R u76 Z591 76) 108),(R Z1974 u110 110),Z3854,Z7404⟩,⟨Z897,(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z4913 u84 84),Z897⟩,⟨(R (R Z1231 u84 84) u120 120),(R u57 Z2941 57),(R (R Z5350 u90 90) u124 124),(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1389,(R u57 Z3034 57),(R Z5488 u112 112)⟩,⟨(R u71 Z325 71),Z1744,Z3534,Z6720⟩,⟨(R Z676 u30 30),(R u56 Z2047 56),(R Z3939 u107 107),(R Z7741 u28 28)⟩,⟨(R u117 Z1056 117),(R Z2661 u116 116),(R (R Z5066 u84 84) u112 112),(R u117 Z1056 117)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1498 u125 125),(R Z3232 u64 64),(R (R Z5652 u124 124) u127 127)⟩,⟨(R u71 Z362 71),Z1825,Z3616,Z6774⟩,⟨(R u71 Z745 71),Z2207,(R (R Z4307 u90 90) u124 124),(R u71 Z745 71)⟩,⟨Z1119,(R (R u117 Z2769 117) u125 125),(R (R (R Z5136 u84 84) u100 100) u124 124),Z1119⟩⟩,⟨⟨Z194,Z1581,Z3373,(R Z5732 u112 112)⟩,⟨(R u106 Z473 106),Z1919,Z3735,Z6939⟩,⟨(R u1 Z814 1),(R u62 Z2362 62),(R Z4548 u124 124),(R u1 Z814 1)⟩,⟨(R u71 Z1174 71),(R u56 Z2830 56),(R Z5233 u124 124),(R u71 Z1174 71)⟩⟩,⟨⟨Z290,Z1642,Z3441,Z6215⟩,⟨Z609,(R u7 Z1990 7),Z3864,(R Z7446 u28 28)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2480 u44 44) u64 64),(R (R Z4950 u90 90) u124 124),(R (R Z916 u84 84) u90 90)⟩,⟨Z1235,(R u121 Z2956 121),(R Z5367 u90 90),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1442 u84 84) u90 90) u124 124),(R u62 (R u57 Z3125 57) 62),(R (R Z5525 u100 100) u112 112)⟩,⟨(R u71 Z329 71),Z1757,Z3568,Z6735⟩,⟨(R Z701 u110 110),(R (R Z2080 u112 112) u120 120),(R Z4116 u124 124),(R Z7762 u28 28)⟩,⟨Z1070,(R u56 (R u52 Z2672 52) 56),(R (R (R Z5081 u84 84) u90 90) u112 112),Z1070⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1536 126),Z3317,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩,⟨(R u71 Z368 71),(R u52 Z1834 52),Z3644,Z6813⟩,⟨Z758,Z2318,(R Z4463 u124 124),Z758⟩,⟨Z1127,(R u62 (R u56 Z2786 56) 62),(R (R (R Z5163 u84 84) u107 107) u124 124),Z1127⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1602 u127 127),Z3385,(R (R (R Z5800 u107 107) u112 112) u124 124)⟩,⟨(R u106 Z484 106),Z1949,Z3756,Z7153⟩,⟨(R u65 Z845 65),Z2402,(R Z4643 u124 124),(R u65 Z845 65)⟩,⟨(R u56 Z1195 56),(R u117 Z2864 117),(R Z5266 u124 124),(R u56 Z1195 56)⟩⟩,⟨⟨Z294,Z1653,Z3456,(R Z6549 u28 28)⟩,⟨Z631,(R u7 Z1997 7),Z3874,Z7480⟩,⟨Z958,(R u121 Z2542 121),(R (R Z5000 u100 100) u124 124),Z958⟩,⟨(R u121 Z1274 121),(R u121 Z2963 121),(R (R Z5397 u90 90) u112 112),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1471 u30 30),(R u62 Z3182 62),(R (R Z5557 u107 107) u124 124)⟩,⟨(R u71 Z333 71),Z1770,Z3591,Z6743⟩,⟨(R u7 Z710 7),(R u57 Z2095 57),(R (R Z4183 u84 84) u124 124),(R u7 Z710 7)⟩,⟨(R Z1100 u30 30),(R u56 (R u52 Z2683 52) 56),(R Z5096 u84 84),(R Z1100 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,Z3335,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨(R u1 Z398 1),(R Z1894 u53 53),Z3670,(R Z6843 u28 28)⟩,⟨(R Z779 u12 12),Z2336,(R (R Z4509 u100 100) u127 127),(R Z779 u12 12)⟩,⟨(R u7 Z1146 7),(R u62 Z2792 62),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3412,Z6039⟩,⟨(R u108 (R u76 Z576 76) 108),Z1957,Z3762,Z7241⟩,⟨Z875,(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z4687 u124 124),Z875⟩,⟨Z1210,(R u56 (R u52 Z2890 52) 56),(R Z5301 u124 124),Z1210⟩⟩,⟨⟨(R u7 Z316 7),(R u1 Z1672 1),Z3471,Z6635⟩,⟨Z646,(R u71 Z2018 71),Z3878,(R Z7592 u28 28)⟩,⟨Z971,Z2605,(R (R Z5027 u107 107) u124 124),Z971⟩,⟨(R u121 Z1280 121),(R u62 (R u57 Z2972 57) 62),(R Z5429 u124 124),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1363 u28 28),(R u57 Z3030 57),(R Z5462 u124 124)⟩,⟨(R u71 Z321 71),Z1706,Z3530,Z6715⟩,⟨Z653,Z2041,Z3883,Z7698⟩,⟨Z1044,(R u52 Z2623 52),(R Z5049 u124 124),Z1044⟩⟩,⟨⟨(R u1 Z40 1),(R Z1495 u125 125),(R u126 Z3203 126),(R Z5606 u124 124)⟩,⟨(R u7 Z340 7),(R u52 Z1821 52),Z3613,Z6758⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),(R Z4248 u124 124),(R u7 Z723 7)⟩,⟨Z1108,(R u117 Z2761 117),(R (R (R Z5129 u84 84) u100 100) u107 107),Z1108⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1569,Z3353,(R (R (R Z5707 u100 100) u124 124) u127 127)⟩,⟨Z440,(R u117 Z1905 117),Z3679,Z6875⟩,⟨(R u76 Z796 76),(R u62 Z2351 62),(R Z4528 u112 112),(R u76 Z796 76)⟩,⟨(R u71 Z1169 71),(R u126 Z2816 126),(R (R Z5201 u90 90) u112 112),(R u71 Z1169 71)⟩⟩,⟨⟨Z269,Z1637,Z3425,Z6081⟩,⟨(R u108 (R u76 Z592 76) 108),(R Z1975 u110 110),Z3859,Z7416⟩,⟨Z909,(R (R Z2475 u44 44) u64 64),(R (R Z4914 u84 84) u112 112),Z909⟩,⟨(R Z1232 u120 120),(R u57 Z2944 57),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1390,(R u121 Z3059 121),(R (R Z5492 u112 112) u124 124)⟩,⟨(R u71 Z326 71),(R u106 Z1746 106),Z3563,Z6726⟩,⟨(R Z677 u30 30),(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z3947 u112 112),(R Z7743 u28 28)⟩,⟨(R u117 Z1058 117),(R Z2663 u116 116),(R Z5067 u84 84),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1499 u125 125),(R Z3233 u64 64),(R Z5658 u100 100)⟩,⟨(R u71 Z363 71),(R u52 Z1828 52),Z3618,Z6780⟩,⟨(R u71 Z746 71),(R Z2212 u44 44),(R (R Z4308 u90 90) u124 124),(R u71 Z746 71)⟩,⟨Z1121,(R (R u117 Z2770 117) u125 125),(R Z5142 u84 84),Z1121⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1582,Z3375,(R (R Z5736 u112 112) u124 124)⟩,⟨(R u76 Z477 76),Z1924,Z3737,Z6979⟩,⟨(R u1 Z823 1),(R u62 Z2364 62),(R (R Z4615 u107 107) u124 124),(R u1 Z823 1)⟩,⟨(R u71 Z1175 71),(R u56 Z2833 56),(R Z5245 u124 124),(R u71 Z1175 71)⟩⟩,⟨⟨Z291,Z1643,Z3443,Z6273⟩,⟨Z621,(R u7 Z1992 7),Z3866,Z7454⟩,⟨Z928,(R u121 Z2535 121),(R Z4964 u124 124),Z928⟩,⟨(R u57 Z1239 57),(R u121 Z2957 121),(R (R Z5371 u90 90) u124 124),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,(R u62 (R u57 Z3130 57) 62),(R (R Z5530 u100 100) u124 124)⟩,⟨(R u71 Z330 71),(R u106 Z1758 106),Z3570,Z6740⟩,⟨(R Z702 u110 110),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z4127 u84 84) u90 90),Z7777⟩,⟨Z1076,(R u56 (R u52 Z2677 52) 56),(R (R Z5082 u84 84) u90 90),Z1076⟩⟩,⟨⟨Z88,(R u126 Z1541 126),Z3321,(R (R (R Z5679 u100 100) u107 107) u127 127)⟩,⟨(R u71 Z370 71),(R u52 Z1837 52),Z3661,Z6834⟩,⟨Z762,Z2319,(R (R Z4506 u100 100) u124 124),Z762⟩,⟨Z1128,(R u62 (R u56 Z2787 56) 62),(R (R Z5165 u84 84) u112 112),Z1128⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1603 u127 127),Z3386,(R (R (R Z5816 u107 107) u124 124) u127 127)⟩,⟨(R Z514 u12 12),Z1950,Z3758,Z7164⟩,⟨(R u65 Z847 65),Z2404,(R Z4651 u112 112),(R u65 Z847 65)⟩,⟨(R u56 Z1197 56),(R (R Z2876 u120 120) u127 127),(R (R Z5283 u107 107) u124 124),(R u56 Z1197 56)⟩⟩,⟨⟨Z295,Z1654,Z3458,(R Z6551 u28 28)⟩,⟨Z632,(R u71 Z2012 71),Z3875,(R Z7526 u28 28)⟩,⟨(R Z964 u84 84),(R u121 (R u117 Z2544 117) 121),(R (R Z5001 u100 100) u127 127),(R Z964 u84 84)⟩,⟨(R u121 Z1276 121),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1472 u30 30),(R u62 Z3189 62),(R (R Z5570 u112 112) u124 124)⟩,⟨Z334,Z1791,Z3593,Z6745⟩,⟨(R u7 Z714 7),(R u121 (R u106 Z2115 106) 121),(R (R Z4184 u84 84) u124 124),(R u7 Z714 7)⟩,⟨(R Z1101 u30 30),(R u56 (R u52 Z2684 52) 56),(R (R Z5108 u84 84) u112 112),(R Z1101 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1554,Z3337,(R (R (R Z5692 u100 100) u112 112) u127 127)⟩,⟨(R u65 Z418 65),(R Z1897 u53 53),Z3671,Z6856⟩,⟨(R Z780 u12 12),(R (R Z2342 u110 110) u125 125),(R (R Z4511 u100 100) u127 127),(R Z780 u12 12)⟩,⟨(R u7 Z1149 7),(R u126 (R u117 Z2803 117) 126),(R (R Z5181 u84 84) u124 124),(R u7 Z1149 7)⟩⟩,⟨⟨Z247,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3413,Z6059⟩,⟨(R u108 (R u76 Z582 76) 108),Z1963,Z3763,Z7273⟩,⟨Z877,(R (R Z2449 u107 107) u112 112),(R Z4688 u124 124),Z877⟩,⟨Z1222,(R (R u56 Z2902 56) u64 64),(R (R Z5312 u124 124) u127 127),Z1222⟩⟩,⟨⟨(R u7 Z317 7),(R u65 Z1692 65),Z3505,Z6653⟩,⟨Z647,(R u71 Z2019 71),Z3879,Z7613⟩,⟨Z973,(R (R Z2607 u116 116) u122 122),(R Z5034 u124 124),Z973⟩,⟨(R (R Z1310 u28 28) u30 30),(R u57 Z3019 57),(R Z5441 u124 124),(R (R Z1310 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1377,(R u57 Z3031 57),(R (R Z5479 u107 107) u124 124)⟩,⟨(R u71 Z322 71),Z1712,Z3531,Z6716⟩,⟨Z657,(R u56 Z2042 56),Z3885,Z7713⟩,⟨(R u117 Z1053 117),Z2632,(R (R Z5056 u124 124) u127 127),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1496 u125 125),(R u126 Z3208 126),(R (R Z5623 u107 107) u124 124)⟩,⟨(R u7 Z342 7),Z1822,Z3614,Z6759⟩,⟨(R u71 Z740 71),(R u108 (R u106 Z2177 106) 108),(R Z4251 u127 127),(R u71 Z740 71)⟩,⟨Z1114,(R (R u117 Z2766 117) u125 125),(R (R Z5132 u84 84) u100 100),Z1114⟩⟩,⟨⟨(R Z162 u12 12),Z1574,Z3357,(R (R Z5723 u107 107) u124 124)⟩,⟨(R (R Z462 u12 12) u42 42),(R u117 Z1911 117),Z3719,Z6920⟩,⟨Z798,(R u62 Z2356 62),Z4531,Z798⟩,⟨(R u71 Z1171 71),(R u126 Z2818 126),(R (R Z5206 u90 90) u124 124),(R u71 Z1171 71)⟩⟩,⟨⟨Z287,Z1639,Z3427,Z6099⟩,⟨(R u76 Z593 76),(R Z1976 u110 110),Z3860,Z7427⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2477 u44 44) u64 64),(R (R Z4919 u84 84) u124 124),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u57 Z2947 57),(R (R (R Z5361 u90 90) u100 100) u124 124),(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1392,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z5508 u124 124) u127 127)⟩,⟨(R u71 Z327 71),(R u106 Z1755 106),Z3564,Z6728⟩,⟨Z683,(R (R Z2078 u100 100) u112 112),(R Z4114 u124 124),(R Z7749 u28 28)⟩,⟨(R u117 Z1064 117),Z2665,(R (R Z5071 u84 84) u124 124),(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z69 65),(R u126 Z1530 126),(R Z3234 u64 64),(R (R Z5661 u100 100) u124 124)⟩,⟨(R u71 Z364 71),(R u52 Z1830 52),Z3619,Z6786⟩,⟨(R u71 Z749 71),Z2295,(R Z4363 u124 124),(R u71 Z749 71)⟩,⟨Z1124,Z2772,(R (R Z5146 u84 84) u124 124),Z1124⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1585,Z3382,(R Z5741 u124 124)⟩,⟨(R u106 (R u76 Z479 76) 106),Z1945,Z3739,Z7017⟩,⟨(R u65 Z840 65),(R u62 Z2368 62),(R Z4623 u112 112),(R u65 Z840 65)⟩,⟨Z1182,(R u56 Z2834 56),(R (R Z5256 u100 100) u124 124),Z1182⟩⟩,⟨⟨Z292,Z1650,Z3451,(R Z6311 u28 28)⟩,⟨Z625,(R u7 Z1995 7),Z3868,Z7461⟩,⟨Z938,(R u121 (R u117 Z2538 117) 121),(R Z4977 u124 124),Z938⟩,⟨(R u57 Z1242 57),(R u121 Z2961 121),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1469 u30 30),(R u62 (R u57 Z3131 57) 62),(R (R Z5531 u100 100) u127 127)⟩,⟨(R u71 Z331 71),(R Z1761 u100 100),Z3575,Z6741⟩,⟨(R Z703 u110 110),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z4142 u84 84) u100 100),(R Z703 u110 110)⟩,⟨Z1079,(R u56 (R u52 Z2678 52) 56),(R (R (R Z5086 u84 84) u90 90) u124 124),Z1079⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z1542 126),Z3324,(R (R Z5685 u100 100) u124 124)⟩,⟨Z387,Z1871,Z3663,(R Z6840 u28 28)⟩,⟨Z773,Z2320,(R (R Z4507 u100 100) u124 124),Z773⟩,⟨(R u7 Z1135 7),(R u62 Z2789 62),(R (R Z5170 u84 84) u124 124),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1604 u127 127),Z3388,(R (R Z5821 u112 112) u124 124)⟩,⟨(R Z515 u12 12),Z1951,Z3759,Z7195⟩,⟨(R u65 Z849 65),Z2407,(R (R Z4666 u112 112) u124 124),(R u65 Z849 65)⟩,⟨(R u56 Z1200 56),(R u56 (R u52 Z2879 52) 56),(R Z5292 u112 112),(R u56 Z1200 56)⟩⟩,⟨⟨Z296,Z1655,Z3469,Z6581⟩,⟨Z635,(R u71 Z2013 71),Z3876,Z7547⟩,⟨(R Z966 u84 84),(R u121 (R u117 Z2550 117) 121),Z5006,(R Z966 u84 84)⟩,⟨(R u121 Z1277 121),(R u62 (R u57 Z2966 57) 62),(R (R Z5406 u90 90) u124 124),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1481,(R u62 Z3191 62),(R (R Z5586 u124 124) u127 127)⟩,⟨(R u7 Z335 7),(R (R Z1813 u100 100) u107 107),Z3594,Z6749⟩,⟨(R u7 Z716 7),(R u121 (R u106 Z2117 106) 121),Z4211,(R u7 Z716 7)⟩,⟨(R Z1102 u30 30),(R u56 (R u52 Z2685 52) 56),(R Z5109 u84 84),(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1557,Z3341,(R (R Z5696 u100 100) u124 124)⟩,⟨(R u65 Z424 65),(R u117 Z1900 117),Z3672,Z6858⟩,⟨Z787,(R (R Z2344 u110 110) u125 125),(R (R Z4512 u100 100) u127 127),Z787⟩,⟨(R u71 Z1158 71),(R u126 (R u117 Z2806 117) 126),(R (R Z5182 u84 84) u127 127),(R u71 Z1158 71)⟩⟩,⟨⟨Z262,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3415,(R Z6063 u28 28)⟩,⟨(R u108 (R u76 Z587 76) 108),Z1969,Z3829,Z7300⟩,⟨Z879,(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z4691 u127 127),Z879⟩,⟨(R Z1229 u84 84),(R u57 Z2936 57),(R (R Z5325 u90 90) u124 124),(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z318 71),(R u65 Z1694 65),Z3517,Z6677⟩,⟨Z649,(R u71 Z2021 71),Z3880,Z7636⟩,⟨Z976,(R (R Z2608 u116 116) u122 122),(R Z5036 u112 112),Z976⟩,⟨(R (R Z1311 u28 28) u30 30),(R u57 Z3021 57),(R (R Z5452 u100 100) u124 124),(R (R Z1311 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1388,(R u57 Z3032 57),(R Z5486 u124 124)⟩,⟨(R u71 Z324 71),(R u106 Z1743 106),Z3533,Z6718⟩,⟨Z663,(R u56 Z2044 56),Z3886,(R Z7736 u28 28)⟩,⟨Z1054,Z2656,(R Z5062 u84 84),Z1054⟩⟩,⟨⟨(R u65 Z66 65),(R Z1497 u125 125),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z5636 u112 112) u124 124)⟩,⟨(R u7 Z343 7),(R u52 Z1824 52),Z3615,Z6764⟩,⟨(R u71 Z742 71),(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z4291 u90 90),(R u71 Z742 71)⟩,⟨Z1118,(R (R u117 Z2767 117) u125 125),(R (R Z5133 u84 84) u100 100),Z1118⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1580,Z3372,(R Z5730 u124 124)⟩,⟨(R u106 (R u76 Z470 76) 106),(R u117 Z1914 117),Z3733,Z6925⟩,⟨(R u76 Z801 76),(R u62 Z2358 62),(R Z4547 u124 124),(R u76 Z801 76)⟩,⟨(R u71 Z1172 71),Z2825,(R Z5220 u124 124),(R u71 Z1172 71)⟩⟩,⟨⟨Z289,Z1641,Z3428,Z6213⟩,⟨Z599,(R u7 Z1984 7),Z3861,Z7437⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2478 u64 64),(R Z4935 u124 124),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u121 Z2955 121),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R Z1234 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u76 Z1426 76),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5519 u124 124)⟩,⟨(R u71 Z328 71),(R u106 Z1756 106),Z3566,Z6731⟩,⟨(R Z700 u110 110),(R (R Z2079 u100 100) u120 120),(R Z4115 u124 124),(R Z7760 u28 28)⟩,⟨(R u117 Z1067 117),(R u56 (R u52 Z2671 52) 56),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u117 Z1067 117)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1535 126),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5662 u100 100) u127 127)⟩,⟨(R u71 Z366 71),Z1831,Z3620,Z6788⟩,⟨(R u71 Z751 71),Z2316,(R Z4415 u124 124),(R u71 Z751 71)⟩,⟨Z1126,(R u62 (R u56 Z2783 56) 62),(R (R Z5159 u84 84) u107 107),Z1126⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1601 u127 127),Z3384,(R (R Z5752 u124 124) u127 127)⟩,⟨(R u106 (R u76 Z481 76) 106),Z1948,Z3741,Z7145⟩,⟨(R u65 Z843 65),Z2401,(R Z4624 u112 112),(R u65 Z843 65)⟩,⟨Z1193,(R u117 Z2863 117),(R (R Z5257 u100 100) u127 127),Z1193⟩⟩,⟨⟨Z293,Z1652,Z3452,Z6329⟩,⟨Z628,(R u7 Z1996 7),Z3873,Z7469⟩,⟨Z940,(R u121 Z2541 121),(R Z4989 u124 124),Z940⟩,⟨(R u57 Z1248 57),(R u121 Z2962 121),(R (R Z5395 u90 90) u124 124),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1470 u30 30),(R u62 Z3181 62),(R Z5540 u124 124)⟩,⟨(R u71 Z332 71),Z1767,Z3589,Z6742⟩,⟨(R Z704 u110 110),Z2083,(R Z4168 u84 84),(R Z704 u110 110)⟩,⟨(R Z1098 u30 30),(R u56 (R u52 Z2679 52) 56),(R (R Z5090 u84 84) u100 100),(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z1546 126),Z3326,(R (R Z5686 u100 100) u127 127)⟩,⟨(R u1 Z389 1),Z1893,Z3665,(R Z6841 u28 28)⟩,⟨Z774,Z2334,(R (R Z4508 u100 100) u124 124),Z774⟩,⟨(R u7 Z1141 7),(R u62 Z2790 62),(R (R Z5172 u84 84) u112 112),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1606,Z3390,(R (R (R Z5852 u112 112) u124 124) u127 127)⟩,⟨(R Z545 u107 107),Z1956,Z3760,Z7220⟩,⟨Z864,Z2413,(R (R Z4667 u112 112) u124 124),Z864⟩,⟨(R u56 Z1202 56),(R u56 (R u52 Z2884 52) 56),(R (R Z5296 u112 112) u124 124),(R u56 Z1202 56)⟩⟩,⟨⟨Z298,Z1657,Z3470,Z6633⟩,⟨Z644,(R u71 Z2016 71),Z3877,Z7583⟩,⟨(R Z967 u84 84),(R u121 (R u117 Z2551 117) 121),(R Z5010 u124 124),(R Z967 u84 84)⟩,⟨(R u121 Z1279 121),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1487,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5596 u100 100) u124 124)⟩,⟨(R u7 Z336 7),(R Z1817 u107 107),Z3596,Z6756⟩,⟨(R u7 Z719 7),(R u121 (R u106 Z2119 106) 121),(R Z4227 u112 112),(R u7 Z719 7)⟩,⟨Z1103,(R u52 Z2686 52),(R (R Z5113 u84 84) u124 124),Z1103⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1560,Z3351,(R (R Z5697 u100 100) u127 127)⟩,⟨(R u65 Z430 65),Z1902,Z3675,Z6864⟩,⟨(R u76 Z790 76),(R (R Z2345 u110 110) u125 125),Z4524,(R u76 Z790 76)⟩,⟨(R u71 Z1165 71),(R u126 (R u117 Z2807 117) 126),(R (R Z5185 u84 84) u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨Z267,Z1634,Z3422,Z6067⟩,⟨(R u108 (R u76 Z588 76) 108),(R Z1971 u110 110),Z3830,Z7378⟩,⟨Z882,(R (R Z2451 u112 112) u127 127),(R (R Z4731 u124 124) u127 127),Z882⟩,⟨(R (R Z1230 u84 84) u120 120),(R u57 Z2938 57),(R (R Z5338 u90 90) u124 124),(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R u65 Z1695 65),Z3521,Z6679⟩,⟨Z650,(R u71 Z2022 71),Z3881,Z7668⟩,⟨(R u52 Z980 52),(R Z2611 u122 122),(R (R Z5040 u112 112) u124 124),(R u52 Z980 52)⟩,⟨(R (R Z1314 u28 28) u30 30),(R u57 Z3022 57),(R (R Z5453 u100 100) u127 127),(R (R Z1314 u28 28) u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13004 ok13004)
