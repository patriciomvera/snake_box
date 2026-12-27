import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s36626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 1032244) (lf 127005875298467) (lf 127005875298467)) (node (lf 7822338331541218279556) (lf 8486529206778466173004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 6272613642368306118676) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 837753102903230488) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 1103489671851704356) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 738678305724858400) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 954865381221548043) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1008908577555300404) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 7010429355525432049672) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023607) (lf 7674728331454972461094) (lf 2023607) (lf 2023607))) (node (node (lf 1564831) (lf 7822239225953552613400) (lf 1564831) (lf 1564831)) (node (lf 175926223028272) (lf 8486529194683838267446) (lf 175926223028272) (lf 175926223028272)) (node (lf 794709) (lf 8560145008904202862600) (lf 794709) (lf 794709)) (node (lf 3326235) (lf 8560199085085080240196) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 119859250413626) (lf 7046832137) (lf 7046832137)) (node (lf 13893165251) (lf 1103463281693196296) (lf 13893165251) (lf 13893165251)) (node (lf 135805324288167) (lf 6272640663966070390804) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918828891648401546) (lf 14227767307) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745452199) (lf 7527091331768779194412) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 134701583630378) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 828753601907441700) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302681) (lf 1008916274136809483) (lf 1302681) (lf 1302681)) (node (lf 136352328261814) (lf 1035937872303685684) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385285) (lf 6493974564656153624584) (lf 5973385285) (lf 5973385285)) (node (lf 2105533) (lf 891813893100847152) (lf 2105533) (lf 2105533))) (node (node (lf 123705863905425) (lf 8486367048604578218008) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695649) (lf 918836587021303866) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 999873890375893000) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 12550791339) (lf 116561655005256) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874309) (lf 1103463281961631756) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 7305793440084505690132) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695919) (lf 837764092583575563) (lf 1695919) (lf 1695919)) (node (lf 532529) (lf 8486367059599694495788) (lf 532529) (lf 532529)) (node (lf 7449747535) (lf 134705745166440) (lf 7449747535) (lf 7449747535)) (node (lf 1657385142991847472) (lf 792723700276658212) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10805780617) (lf 1117019160754192486) (lf 10805780617) (lf 10805780617)) (node (lf 855787295844221098) (lf 1117012562409111604) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2023623) (lf 828753600028393480) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 1071953475720118320) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 9150485886046581620800) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564843680) (lf 666609716570521612) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567))) (node (node (node (lf 1677860873) (lf 3473785) (lf 1677860873) (lf 1677860873)) (node (lf 130304007577771) (lf 125358553464916) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1103503964429336596) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 6272640667264605274138) (lf 8121032777) (lf 8121032777))) (node (node (lf 10805715081) (lf 119852807651339) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 134706147213400) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7305703377987562766374) (lf 1728691) (lf 1728691))) (node (node (lf 981871590588432522) (lf 774702702281457688) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705583) (lf 7527136373262611120182) (lf 69823216705583) (lf 69823216705583)) (node (lf 103972048137830297449857048) (lf 7305703361494888349704) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162383) (lf 1044949475108126800) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 954873080621727816) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727339076) (lf 7305676342096147333132) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 126456052375714) (lf 112162400469046) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172896167501956) (lf 981901275455766612) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 720657310145576980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 11543863340) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 1103509463061299236) (lf 1679437) (lf 1679437)) (node (lf 130857723052202) (lf 765699903489130528) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 46732801122309) (lf 1026922976333217803) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639143) (lf 102263037575220) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 666607517547266056) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 936839987864404006) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 53328528793625) (lf 819738703521300504) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691421873) (lf 7379562422871689527354) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451407) (lf 882780299661443080) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 999906875724726340) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1103473177297993736) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 7231871355800711905300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 15033171979) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 819749698637578284) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 1103492971191943216) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 8560036937906308562980) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1499283) (lf 1026937269984591883) (lf 1499283) (lf 1499283)) (node (lf 1531963) (lf 981896874993221684) (lf 1531963) (lf 1531963)) (node (lf 12544182333624451366932) (lf 6272631650169745866760) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140753864851644) (lf 1071957878195994672) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1008894837821472912) (lf 8265042148516679974936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933595545760) (lf 8265123232001670463546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018385) (lf 5682263784414951669772) (lf 53332690018385) (lf 53332690018385)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 126457259802696) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 1103478675124649996) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 7674755343157132083220) (lf 860263) (lf 860263))) (node (node (lf 2214731789) (lf 1026915279751708679) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 7822320301741961707564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 134703328460868) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 891813892295540772) (lf 811059) (lf 811059))) (node (node (lf 101715631349909) (lf 100065759117336) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 123153758814260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332377) (lf 7674593206973476683784) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 9150593950447406153752) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 8412634137495366893632) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 6272586616372495335436) (lf 6778806307) (lf 6778806307)) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 123159932829786) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1103472079396962336) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 828755800259641370) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027071633) (lf 125351036878859) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 837769590141796404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 6051162634893771505672) (lf 6510223433) (lf 6510223433)) (node (lf 2007253) (lf 8560081975002093977638) (lf 2007253) (lf 2007253))) (node (node (lf 4228128799) (lf 8264916047727113371672) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 9150449851752004452406) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 8560081958509419560968) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 1044957171689521246) (lf 3293455) (lf 3293455))) (node (node (lf 125355869642914) (lf 11543756844) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182403) (lf 9150611991234194735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132963) (lf 792710506137124876) (lf 130307766132963) (lf 130307766132963)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 125356540198966) (lf 2617548809) (lf 2617548809)) (node (lf 98531217785703672605851654) (lf 1008922873220038740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 6493992585651732906004) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 81000834017446539126980612) (lf 12214255627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 981879282806980652) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 1103486373450989606) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 1044936279357980704) (lf 1941709) (lf 1941709))) (node (node (lf 83572884127876) (lf 102263910547514) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819292327) (lf 1008911876090232884) (lf 12819292327) (lf 12819292327)) (node (lf 14295916691) (lf 6272586614173472079880) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 7305703380186586021930) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625756950164884619280) (lf 8043618169236979400728) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691323553) (lf 8412580091001303466042) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357382577569822) (lf 7674737322161552801800) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 8560226107782356140102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 116561118134336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 40136939708425) (lf 1103489669972656136) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 7453250299084138692628) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 15301959780) (lf 1302673) (lf 1302673)) (node (lf 3288719405) (lf 8264979109117012951084) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 1103512762401538096) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407076245678) (lf 7674611236765148987428) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143619751945) (lf 1117012563684425818) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814563866) (lf 981901273039798324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1098995421161226388) (lf 7231862342004387381256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 8560145030894435418160) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1008911880453030032) (lf 7822338305145354944536) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 6272559594774731063308) (lf 6510288929) (lf 6510288929)) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 119860458373196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57730333745161) (lf 1103472078591655956) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 8781587009179482718228) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473609) (lf 1116987273641295879) (lf 3288473609) (lf 3288473609)) (node (lf 105564995960976) (lf 9150503889449974857772) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448519) (lf 1103509465343000646) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7674737337554715590692) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 112160387203096) (lf 1269787) (lf 1269787)) (node (lf 105565801365676) (lf 126452293746740) (lf 105565801365676) (lf 105565801365676)) (node (lf 66526963769417) (lf 8781397851398063046664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 1044942878038360132) (lf 3227913) (lf 3227913))) (node (node (lf 3557072931) (lf 11543150636) (lf 3557072931) (lf 3557072931)) (node (lf 55530505183301) (lf 981890280339488832) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 720652912099065868) (lf 15369789603) (lf 15369789603)) (lf 3211583))) (node (node (node (lf 900803498022609028) (lf 3408255) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511117) (lf 14630764634) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 1103496268653133856) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 101165405241370) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812111379) (lf 9329164340) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 981884780365135924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085573325) (lf 630578720528236552) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 909828290939273254) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858207) (lf 774702707247513624) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 8265096208204882935862) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122060489244874) (lf 909828288926007304) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227925) (lf 891817185730150462) (lf 3227925) (lf 3227925))) (node (node (lf 125355869642884) (lf 13422362676) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377215173) (lf 8265096220299510841420) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132933) (lf 855760900920426508) (lf 130307766132933) (lf 130307766132933)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 105565599039546) (lf 7046750217) (lf 7046750217)) (node (lf 13490512067) (lf 1035944470984310868) (lf 13490512067) (lf 13490512067)) (node (lf 135805726957799) (lf 7305649324896429572116) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552835717) (lf 12885426187) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 1116987273641361452) (lf 11879702699) (lf 11879702699)) (node (lf 5167947789) (lf 1103496269055787046) (lf 5167947789) (lf 5167947789)) (node (lf 15906480301) (lf 8191237162221244547104) (lf 15906480301) (lf 15906480301))) (node (node (lf 116558232961156) (lf 1035933476740448320) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 918844280247222324) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569923) (lf 693629115311538184) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 1044936280029069354) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756967207516176400) (lf 9150422813661565763608) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115557171361) (lf 8265042167208377647162) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321423) (lf 8560199052099731406856) (lf 15101321423) (lf 15101321423)) (node (lf 3424553) (lf 8560289163674697580624) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 11611234467) (lf 126456722931776) (lf 11611234467) (lf 11611234467)) (node (lf 57730333745223) (lf 134699301928968) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 792714904183635988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 1032203) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 7379562415175108132908) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 134703731900490) (lf 1695823) (lf 1695823)) (node (lf 7047094321) (lf 7231916400593078714404) (lf 7047094321) (lf 7047094321))) (node (node (lf 1261056275853246472) (lf 1035953267949748324) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911276715) (lf 1117009263874179124) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 738665111585325064) (lf 1728711) (lf 1728711)) (node (lf 17248821441) (lf 891809489148756016) (lf 17248821441) (lf 17248821441))) (node (node (lf 2886000675) (lf 9150503878454858579992) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1035930177333149754) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 7231790286609372577804) (lf 141302345375905) (lf 141302345375905)) (lf 3473717))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 136353133035596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595147973) (lf 1103486372243030036) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 720660608680460314) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731940489) (lf 102263909990452) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 1103509466014089296) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 125354526933016) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 8264979114614571089974) (lf 69823350956087) (lf 69823350956087)) (node (lf 12691900407449987481672) (lf 8191120055436793167880) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149))) (node (node (lf 6778363941) (lf 109962706092076) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 738667310608580620) (lf 1859779) (lf 1859779)) (lf 3375425))) (node (node (node (lf 1138699) (lf 1138695) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 15033417824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175256455500754599946) (lf 1103473179177041956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960203) (lf 8560172040397571784730) (lf 16040960203) (lf 16040960203))) (node (node (lf 14161191059) (lf 864793392365174842) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 100064014286900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 6124985639985762959368) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 1044936279760633894) (lf 2040055) (lf 2040055))) (node (node (lf 14966595743) (lf 1026904284635496472) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 8412724203990356328502) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999919527894007962) (lf 7231979435594699227144) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7674737355146901635140) (lf 3162395) (lf 3162395))) (node (node (lf 6912663591) (lf 15033172020) (lf 6912663591) (lf 6912663591)) (node (lf 117111747289221) (lf 981896877409255500) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 6125012668180596998164) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 9150611993433217990732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 7010483405318030360596) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 864774695634010119) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 15436071014) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 1103490771363348516) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 6494001599448057430048) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161240211) (lf 981886979388424203) (lf 14161240211) (lf 14161240211)) (node (lf 12416639155) (lf 1026922976333217844) (lf 12416639155) (lf 12416639155)) (node (lf 1008921229322190992) (lf 7231790284410349322248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 882796792335859750) (lf 2039929) (lf 2039929))) (node (node (lf 1826975) (lf 8264961083723387158552) (lf 1826975) (lf 1826975)) (node (lf 175926223028256) (lf 1026920779055136822) (lf 175926223028256) (lf 175926223028256)) (node (lf 794701) (lf 7305793433487435923464) (lf 794701) (lf 794701)) (node (lf 3178785) (lf 936856480538820676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 1333122667527847972) (lf 123157785346106) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15503777987) (lf 1103466580228128776) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 6494001592850987663380) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891447050372) (lf 14228217940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226795) (lf 7822239236948668891180) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 134702523875376) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 7305658340891777351716) (lf 8523735119) (lf 8523735119))) (node (node (lf 1499289) (lf 109959619084299) (lf 1499289) (lf 1499289)) (node (lf 136351858475160) (lf 1117002666804314164) (lf 136351858475160) (lf 136351858475160)) (node (lf 5973385237) (lf 720650713075810312) (lf 5973385237) (lf 5973385237)) (node (lf 2007277) (lf 936849889374634032) (lf 2007277) (lf 2007277))) (node (node (lf 123708011454617) (lf 864774699795087384) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 8265096210403906191418) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338137) (lf 1044909887320686600) (lf 6510338137) (lf 6510338137)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 12550758563) (lf 119860189937736) (lf 12550758563) (lf 12550758563)) (node (lf 44535120437257) (lf 1103472078054785036) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274597) (lf 7674728321559367811092) (lf 7047274597) (lf 7047274597))) (node (node (lf 927837191354318986) (lf 900814492802809900) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 401425) (lf 9150449846254446313516) (lf 401425) (lf 401425)) (node (lf 5302214727) (lf 134706147819630) (lf 5302214727) (lf 5302214727)) (node (lf 202317119488048) (lf 8191147092427720228900) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 12416458905) (lf 126453166358630) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844221082) (lf 1026943867054456884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135254830104774) (lf 7010510420318724866056) (lf 135254830104774) (lf 135254830104774)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 954846692342661144) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 900825487046672448) (lf 14161600707) (lf 14161600707)) (node (lf 140752589553824) (lf 8191020978444014092300) (lf 140752589553824) (lf 140752589553824)) (lf 3473719))) (node (node (node (lf 4899086345) (lf 3506553) (lf 4899086345) (lf 4899086345)) (node (lf 103915460059301) (lf 126458065109076) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035269) (lf 1103509461987557396) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 828753601236353050) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 119856096297012) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1103509466953613406) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 7674638259462424887334) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539877081226) (lf 7084324427007554584600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 7822284278442500816950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 122058139484248) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 9150593976835685220424) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339044) (lf 765688908372852748) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 126456052433063) (lf 116560447045686) (lf 126456052433063) (lf 126456052433063)) (node (lf 1630279) (lf 8412724220483030745172) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 8191075026037589147668) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 425995) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 900814488306352172) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 1103512761596231716) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757540335786) (lf 792721501253402656) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10182981044251920580612) (lf 1026922978950807610) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 900825483422728244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 8781316786604770230280) (lf 1745107) (lf 1745107)) (node (lf 206716307046488) (lf 1044926379995103270) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 35736342700049) (lf 7084387477402337886232) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421857) (lf 7527136375461634375738) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393756454942) (lf 8191237149027105013768) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 1044942872669519940) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 12483280954) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 1103478674856214536) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 15033524320) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 7084387488397454164012) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323533) (lf 1103496269726875696) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538181550126) (lf 7231889378995314442276) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1499295) (lf 116556688949259) (lf 1499295) (lf 1499295)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 117112149942421) (lf 6493992579054663139336) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 7231979457584931782704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008911880453079192) (lf 8412616101106624823320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 8412697184591615311930) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018337) (lf 5903624713299868942348) (lf 53332690018337) (lf 53332690018337)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 136352864600136) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333810761) (lf 134702523580428) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 936830092259754004) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 8043681230626878980140) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449731143) (lf 1103509465208782916) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 936849888569327652) (lf 679987) (lf 679987))) (node (node (lf 101715094446217) (lf 102264782405656) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 1035953265466703924) (lf 12953559227) (lf 12953559227)) (node (lf 66526426865737) (lf 747672310840082440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 1008889887871205400) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 918839885556187200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779)) (lf 3440955))) (node (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915728511141) (lf 125358956118106) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 1103473178908606496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129425608) (lf 7453250302382673575962) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14027202705) (lf 125353654517812) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 864791188308672564) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 6124949611188743929864) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612447) (lf 8412490000317058220056) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 8265042165009354391606) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 855785093397463048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7305793463174249873470) (lf 3326223) (lf 3326223))) (node (node (lf 1026915284114751620) (lf 12214255668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 1026930674659786824) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474425541) (lf 8560081960708442816524) (lf 128108474425541) (lf 128108474425541)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 126456051843126) (lf 7046750245) (lf 7046750245)) (node (lf 12027736542807803314182) (lf 8486529211176512684116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777123) (lf 828752501322055700) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9887797121270329483274) (lf 12214951990) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228243495) (lf 1008900880973856812) (lf 4228243495) (lf 4228243495)) (node (lf 5436448837) (lf 1103489671985922086) (lf 5436448837) (lf 5436448837)) (node (lf 1941677) (lf 855771896036704288) (lf 1941677) (lf 1941677))) (node (node (lf 954846693886673028) (lf 900825483422728199) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454263) (lf 1026926274868150324) (lf 16577454263) (lf 16577454263)) (node (lf 1794259) (lf 7231817306008113594376) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284712) (lf 7674638261661448142890) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625756967207516225560) (lf 8264979098121896673304) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744817) (lf 9150449853951027707962) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 891787498916200456) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 1044943972181147718) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 119859653066816) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 1103490769484300296) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 828759098391920660) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 8412553061706957799468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062963875027697804) (lf 134702926594110) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449944145) (lf 765702102512386084) (lf 7449944145) (lf 7449944145))) (node (node (lf 48930482233365) (lf 119855223881739) (lf 48930482233365) (lf 48930482233365)) (node (lf 1414162721943142426) (lf 1008922871206674484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 134154714382484) (lf 7305649318299359805448) (lf 134154714382484) (lf 134154714382484)) (node (lf 1720444884026638398) (lf 7305793455477668479024) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1335331) (lf 8265060162915189489688) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1008908579568877626) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 6493920523659648335884) (lf 6510223393) (lf 6510223393)) (lf 3375413))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 123158993305676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99135754527527676485877768) (lf 1103473178103300116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860261) (lf 999880487445659668) (lf 860261) (lf 860261))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 5435957257) (lf 5435957257)) (node (lf 105564995944592) (lf 8265096202707324796972) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966989007) (lf 1103512763877933126) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 891802892078989348) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845061103626) (lf 116558433779736) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 6494019600652427411464) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 936857586492899398) (lf 3260681) (lf 3260681))) (node (node (lf 55528894275619) (lf 100067101294636) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 1008911878103760960) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 6272631652368769122316) (lf 1892579) (lf 1892579)) (lf 3277119))) (node (node (node (lf 109960827576452) (lf 3441023) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 125359358771296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 134700912541728) (lf 1663051) (lf 1663051)) (node (lf 136355080093896) (lf 1044936278955327514) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1220755) (lf 837769590141796363) (lf 1220755) (lf 1220755)) (node (lf 169328347742228) (lf 1008906378532012084) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573321) (lf 8559919828922833928200) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 936849888703545382) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805829787) (lf 900803493190074392) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299327662) (lf 8412670160794827784246) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122060489244826) (lf 936849886690279432) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277077) (lf 909831584239665214) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 13690830900) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 9150539935839179931724) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307766132901) (lf 7674737324360576057356) (lf 130307766132901) (lf 130307766132901)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 109963645616186) (lf 3288637449) (lf 3288637449)) (node (lf 127007083520195) (lf 1117009264277127252) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 7674584206371291693076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774698310208405636) (lf 12886040640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 94566456131628) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 134701315194918) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 891800693055733792) (lf 1957999) (lf 1957999))) (node (node (lf 116558434312324) (lf 918844280247222279) (lf 116558434312324) (lf 116558434312324)) (node (lf 136901614297241) (lf 954873077803057204) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698569875) (lf 8559982879317617229832) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410180968632) (lf 855777393594843178) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 123705863954585) (lf 837753102030815256) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 900822188511789114) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321375) (lf 936823495189987336) (lf 15101321375) (lf 15101321375)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 136352327729216) (lf 12550774955) (lf 12550774955)) (node (lf 48933166964745) (lf 1103503963624030216) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 101165002588180) (lf 1908841) (lf 1908841))) (node (node (lf 1695883) (lf 1138814) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 7822284272944942678060) (lf 4362477613) (lf 4362477613)) (node (lf 5436465227) (lf 134704134553680) (lf 5436465227) (lf 5436465227)) (node (lf 202317522337872) (lf 7305703376888051138596) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10805780629) (lf 1117018061242564708) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 116556688949300) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577716423) (lf 8560027915313891016712) (lf 16577716423) (lf 16577716423)) (node (lf 141303889002688) (lf 8781541988576371720240) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1116994970625966138) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668560) (lf 7305577262904345001996) (lf 140752589668560) (lf 140752589668560)) (lf 3522869))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 13691240524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 110514274869385) (lf 1103492969312894996) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 6493992588950267789338) (lf 8121032777) (lf 8121032777))) (node (node (lf 10805715085) (lf 105562444922932) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 954857687458938924) (lf 3557187603) (lf 3557187603)) (node (lf 16040714443) (lf 1103512764549021776) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 828759099599880230) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956079) (lf 8412553067204515938358) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691792317210304249880) (lf 828759097586614280) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244301) (lf 111063023157322) (lf 3244301) (lf 3244301))) (node (node (lf 3557072901) (lf 112161729380396) (lf 3557072901) (lf 3557072901)) (node (lf 97926681115941660810297348) (lf 8265096218100487585864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 6494001588452941152268) (lf 1859747) (lf 1859747)) (lf 3408193))) (node (node (node (lf 106507) (lf 10200743947) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 126459138850916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1103475378200330276) (lf 13893214411) (lf 13893214411)) (node (lf 15906463915) (lf 8560226083593100328986) (lf 15906463915) (lf 15906463915))) (node (node (lf 1269907) (lf 900822189384204346) (lf 1269907) (lf 1269907)) (node (lf 1396180759832092722) (lf 900822184887795764) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 123709085524113) (lf 6272559592575707807752) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 1071957877524906022) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302683) (lf 1116976278525083672) (lf 1302683) (lf 1302683)) (node (lf 860289795624386718) (lf 8486511180285328752694) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 794715) (lf 7305766411889671651336) (lf 794715) (lf 794715)) (node (lf 3195163) (lf 891820484265033796) (lf 3195163) (lf 3195163))) (node (node (lf 88859811120685952352403462) (lf 15301640244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 8412724216084984234060) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 7453178241490100633620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424585))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 100067236438178) (lf 105565330604086) (lf 100067236438178) (lf 100067236438178)) (node (lf 8412670170696942895236) (lf 9150621000632472748108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 7453205263087864905748) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 1008889885857349639) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 16644030584) (lf 3288719403) (lf 3288719403)) (node (lf 14698504387) (lf 1103496268921569316) (lf 14698504387) (lf 14698504387)) (node (lf 130857723248842) (lf 828753601639006240) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1220629) (lf 981886982677020730) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1035930175722176564) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 7305577260705321746440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264484952) (lf 7674737338654227218470) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14966841503) (lf 8412535036313332006936) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 1035927978309894198) (lf 175926222913568) (lf 175926222913568)) (node (lf 696397) (lf 7453367386077380771848) (lf 696397) (lf 696397)) (node (lf 3211553) (lf 8191291225207982391364) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 1333122667527847944) (lf 125356808634426) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 15503843527) (lf 1103469878763061256) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 828753600833699860) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 14630469643) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8412535047308448284716) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871693) (lf 1103489672657010736) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 7674593222366639472676) (lf 8523735087) (lf 8523735087))) (node (node (lf 12282224787) (lf 954875276826345483) (lf 12282224787) (lf 12282224787)) (node (lf 1116998273120780440) (lf 109959619084340) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 48933972254741) (lf 8560009900915381501960) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 101166881636400) (lf 2007229) (lf 2007229))) (node (node (lf 123708011454609) (lf 7527172385566955733016) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 9150539925943575281722) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510338129) (lf 1071931485487562760) (lf 6510338129) (lf 6510338129)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 123158724870216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745221) (lf 1103473177566429196) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032807) (lf 882786896731209748) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187857) (lf 918828887084204043) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 864785694911365164) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1103509464806129726) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947))) (node (node (lf 12416393353) (lf 94568200896536) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844155546) (lf 1035951066443415604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332425) (lf 7231871349203642138632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 8412724187497681911832) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 7822338327135587500096) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 8559955859918876213260) (lf 1859683) (lf 1859683)) (lf 3522871))) (node (node (node (lf 4899151881) (lf 3539321) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1103512760522489876) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608659657) (lf 747682206444732442) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940553) (lf 123154631229492) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 1026915281496997932) (lf 12550824099) (lf 12550824099)) (node (lf 5436448841) (lf 1103512766159634536) (lf 5436448841) (lf 5436448841)) (node (lf 2040053) (lf 792724799788285990) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 7379472332187444281368) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 8265006136212335362102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6376087579) (lf 792708307113869320) (lf 6376087579) (lf 6376087579)) (node (lf 3244303) (lf 127555697705048) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 1008916276150272072) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 828759097855049740) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 119858981978166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 56630151028807) (lf 8486511196778003169364) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 6125057704176870785044) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887652990688889487364) (lf 1138740) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 918828887084269612) (lf 3154468903) (lf 3154468903)) (node (lf 5436448843) (lf 1103478676869480486) (lf 5436448843) (lf 5436448843)) (node (lf 130857051963562) (lf 8560081971703559094304) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117108257235091) (lf 1035930178205564986) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292339) (lf 918839882200645684) (lf 12819292339) (lf 12819292339)) (node (lf 14698586323) (lf 6051225685288554807304) (lf 14698586323) (lf 14698586323)) (node (lf 141303956300009) (lf 1071947978161979430) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 53330676293657) (lf 7527109335172172431384) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 7822284280641524072506) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664121374) (lf 8560172030501967134728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 8560289157077627813956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 109964048269376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964805) (lf 134702523547656) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 7674593213570546450452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 15301640199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 7379535393577343860780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 134701986283568) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 7305676355290286866468) (lf 16040911055) (lf 16040911055))) (node (node (lf 100066162573458) (lf 1026940571136852058) (lf 100066162573458) (lf 100066162573458)) (node (lf 1414164371814629418) (lf 1035940071326974004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 134154714497220) (lf 828752500516749320) (lf 134154714497220) (lf 134154714497220)) (node (lf 1720444884563640414) (lf 7305766433879904206896) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1008911880453079184) (lf 9150485864056349065240) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933327044768) (lf 8412724206189379584058) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332689952801) (lf 6051198665889813790732) (lf 53332689952801) (lf 53332689952801)) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 13422805064) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 1103509461450686476) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 8191291198819703324692) (lf 7047274569) (lf 7047274569))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 9150485875051465343020) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449862223) (lf 1103512763743715396) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 101166076330020) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715631349897) (lf 105563317338136) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107373) (lf 1117018059967332404) (lf 12685107373) (lf 12685107373)) (node (lf 48933972287513) (lf 8191102041038283653128) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 936856486981271620) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 9150611964845915668504) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 7453178237092054122508) (lf 1876195) (lf 1876195)) (lf 3522875))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 1103478676466827296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080093924) (lf 7453277323980437848090) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7674638256168252833928) (lf 126453166161972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 900819985864507444) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553310987325458780586000) (lf 6272523563778688778248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 8486276976612030644248) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 900819989488533558) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 882806691161735176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 882809986475393086) (lf 3178773) (lf 3178773))) (node (node (lf 125355399856260) (lf 12482723892) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840344261) (lf 9150620998433449492552) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425509) (lf 101164465717260) (lf 128108474425509) (lf 128108474425509)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 136351656640566) (lf 3288653833) (lf 3288653833)) (node (lf 12027736546106405347334) (lf 9150611997831264501844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608643271) (lf 7010501419716539875348) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112709673787525) (lf 12482723851) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 1026915279751774252) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1103490771497566246) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7674728328156437577760) (lf 15906676941) (lf 15906676941))) (node (node (lf 116558434312338) (lf 1008911876090232839) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653869361651925158) (lf 1035933474257109044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 7453178234893030866952) (lf 1728707) (lf 1728707)) (node (lf 9445854497302812360888) (lf 792726998811541546) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207516225552) (lf 8412553050711841521688) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744801) (lf 7822320309438543102010) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195727) (lf 8560181037701221892104) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 8560226109981379395658) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 1103492968507588616) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 7231916391796985692180) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 8486340038001930223660) (lf 4362477615) (lf 4362477615)) (node (lf 1062962225558880396) (lf 134703329247300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449944113) (lf 828759099465662500) (lf 7449944113) (lf 7449944113))) (node (node (lf 48929945329673) (lf 1026943869671735392) (lf 48929945329673) (lf 48929945329673)) (node (lf 105016045559979) (lf 1026937269984591924) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967005383) (lf 7453223270889304653832) (lf 14967005383) (lf 14967005383)) (node (lf 17249018081) (lf 7674728336952530599984) (lf 17249018081) (lf 17249018081))) (node (node (lf 2617548835) (lf 8412634115505134338072) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8486529196882861523002) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 828743704692031500) (lf 53332287299617) (lf 53332287299617)) (lf 3391797))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 125358016593996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99135754527527676485861384) (lf 1103478675661520916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 1044916484390453268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 94566456066059) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 134704133767248) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 936838888352776228) (lf 2007219) (lf 2007219))) (node (node (lf 10404368998033136959498) (lf 119856968712216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356244535) (lf 7527109351664846848054) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769369) (lf 7453250292487068925960) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 108863999901766) (lf 3326217) (lf 3326217))) (node (node (lf 3557138469) (lf 102266124582956) (lf 3557138469) (lf 3557138469)) (node (lf 55531042086981) (lf 1026926276613275712) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 6493992581253686394892) (lf 15504007363) (lf 15504007363)) (lf 3309887))) (node (node (node (lf 109961364447364) (lf 3473791) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460010125) (lf 126458870415456) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 1103503965234642976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 855768597501820954) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 5682263782215928414216) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 101166210547750) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319071) (lf 954846689523826712) (lf 1319071) (lf 1319071)) (node (lf 864796144299327646) (lf 9150539923744552026166) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122060489179290) (lf 101164197281800) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326229) (lf 936853182003937342) (lf 3326229) (lf 3326229))) (node (node (lf 3691372583) (lf 14227767348) (lf 3691372583) (lf 3691372583)) (node (lf 125907571875973) (lf 954875279644983372) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 5903651739295679725588) (lf 128108474179749) (lf 128108474179749)) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 112162668904506) (lf 7046832165) (lf 7046832165)) (node (lf 13893181639) (lf 9150621013826612281444) (lf 13893181639) (lf 13893181639)) (node (lf 131407277777063) (lf 738671708655091732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918813498284261508) (lf 13422362635) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 6863008545114027376684) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 1103509463195516966) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735143) (lf 909815091565248544) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282175635) (lf 954873077803057159) (lf 12282175635) (lf 12282175635)) (node (lf 136902151184537) (lf 981894675969933364) (lf 136902151184537) (lf 136902151184537)) (node (lf 1744981) (lf 6051252706886319079432) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 855785096081817648) (lf 2105589) (lf 2105589))) (node (node (lf 123708011454623) (lf 7379562404179991855128) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 8043699252721969889338) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 8191291192222633558024) (lf 14967070879) (lf 14967070879)) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 12885934144) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729259986953) (lf 1103509461182251016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274597) (lf 1044936278552674324) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433759) (lf 94561490010123) (lf 1433759) (lf 1433759)) (node (lf 401453) (lf 8265006130714777223212) (lf 401453) (lf 401453)) (node (lf 5436465223) (lf 16443179096) (lf 5436465223) (lf 5436465223)) (node (lf 202317522337840) (lf 7453277329477995986980) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 10268876937) (lf 125352782102539) (lf 10268876937) (lf 10268876937)) (node (lf 105015911211163) (lf 1008926169741606964) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 8781388844198808289288) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 936845485422542896) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 8412670144302153367576) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 7527172407557188288576) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 7453151215494289850380) (lf 123709957996704) (lf 123709957996704)) (lf 3359031))) (node (node (node (lf 1140924421) (lf 3424633) (lf 1140924421) (lf 1140924421)) (node (lf 97318390292645) (lf 119860995244116) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 1103496267847827476) (lf 128107132035271) (lf 128107132035271)) (node (lf 991337) (lf 7453223280784909303834) (lf 991337) (lf 991337))) (node (node (lf 11879456909) (lf 112155286732811) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8412697176895033917484) (lf 3959873587) (lf 3959873587)) (node (lf 14966972615) (lf 134705073340504) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7010555472807673069606) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956063) (lf 9150422830154240180278) (lf 69823350956063) (lf 69823350956063)) (node (lf 12691900403601361141784) (lf 7010555456314998652936) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260685) (lf 1044946176573243466) (lf 3260685) (lf 3260685))) (node (node (lf 6778429477) (lf 116559775957036) (lf 6778429477) (lf 6778429477)) (node (lf 97926681115943860034904068) (lf 8412670170690432434248) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 221195) (lf 10201686040) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 136354743648356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410282221763) (lf 1103478676735262756) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878283) (lf 6125057710773940551712) (lf 16040878283) (lf 16040878283))) (node (node (lf 1466515) (lf 918836583665713163) (lf 1466515) (lf 1466515)) (node (lf 1396180759362289702) (lf 918836583665713204) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1008921229322191048) (lf 6493920521460625080328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 8560145025396877279270) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 6863008534118911098904) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 745557) (lf 7674701293364533772296) (lf 745557) (lf 745557)) (node (lf 3244315) (lf 8560181070686570725444) (lf 3244315) (lf 3244315))) (node (node (lf 100617059360931) (lf 15435874356) (lf 100617059360931) (lf 100617059360931)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 6051252713483388846100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457353))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 548869) (lf 548869)) (node (lf 126455515504802) (lf 109963377180726) (lf 126455515504802) (lf 126455515504802)) (node (lf 8412670172895966150788) (lf 9150566961834990714964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 11543085067) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 819749693805723692) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 134701180977188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723248810) (lf 8560036935707285307424) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 46732801155093) (lf 1008908580441292858) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819308727) (lf 1116994970222805044) (lf 12819308727) (lf 12819308727)) (node (lf 1008921229187940496) (lf 7674512142180183867400) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 206716307161192) (lf 891803991590617126) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1318945) (lf 9150404799263056248856) (lf 1318945) (lf 1318945)) (node (lf 106115691421881) (lf 1116992771602710582) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 7674728314962298044424) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 8560226106682844512324) (lf 3244321) (lf 3244321)))) (node (node (node (lf 873787397950750852) (lf 3277151) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1333122667527831560) (lf 126456320278586) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1035941177416278210) (lf 1103472077786349576) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407143526567) (lf 7010510426915794632724) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 14630871130) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8486322023603420708908) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 1103490772168654896) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 747687704002871332) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302675) (lf 1008922874092453972) (lf 1302675) (lf 1302675)) (node (lf 136352328261784) (lf 954875276826345524) (lf 136352328261784) (lf 136352328261784)) (node (lf 5704818709) (lf 6125057697579801018376) (lf 5704818709) (lf 5704818709)) (node (lf 1941693) (lf 1044936280431722544) (lf 1941693) (lf 1941693))) (node (node (lf 864779649745617040) (lf 7822320290746845429784) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933595545776) (lf 954865384040333370) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338081) (lf 8560289124092278980616) (lf 6510338081) (lf 6510338081)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 1103475376589717516) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274569) (lf 7674737328758622568468) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140957193) (lf 981879282806915083) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 7527172396562072010796) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 1103496271069052996) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 855785095276511268) (lf 974899) (lf 974899))) (node (node (lf 88520954912905) (lf 10200973336) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 1117015860944044084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769429) (lf 7305658325498614562824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 104465953390654) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 8486511163792654336024) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 8043699256020504772672) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (lf 3359035))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 14228111444) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595131529) (lf 134702523695130) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 6494019610548032061466) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879587985) (lf 125351036878855) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1116987274044571692) (lf 12550824083) (lf 12550824083)) (node (lf 6510223437) (lf 5460866824533992112136) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 8191147093527231856678) (lf 2007269) (lf 2007269))) (node (node (lf 2214846491) (lf 7822194189957278826520) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 8412580088802280210486) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909840411) (lf 8191147077034557440008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 130854232637528) (lf 3260687) (lf 3260687))) (node (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311491) (lf 8486529204579442917448) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727093284) (lf 7305703363693911605260) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 3288653861) (lf 123157516910646) (lf 3288653861) (lf 3288653861)) (node (lf 12027628456416746422278) (lf 9150593983432754987092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108203214755541699262988326) (lf 6272631656766815633428) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887797105876965343236) (lf 12214255623) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 954857684640104492) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 134702523793446) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 101165807894560) (lf 1941733) (lf 1941733))) (node (node (lf 117108257235077) (lf 102263037575179) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388647) (lf 981890277923356724) (lf 12282388647) (lf 12282388647)) (node (lf 14295916739) (lf 6125012661583527231496) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456441) (lf 7231916403891613597738) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10625612834976808763408) (lf 7822257240352062128152) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 8265006138411358617658) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913288357932668928030) (lf 8781532959386884407304) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211559) (lf 936857580050448454) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833034) (lf 112163071557696) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57729259987013) (lf 1103486371437723656) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 747678907909849108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 15301640203) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 7527109346167288709164) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 1103509463866605616) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 1035947770391609434) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629402) (lf 112158642372660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 134154714497172) (lf 7010501413119470108680) (lf 134154714497172) (lf 134154714497172)) (node (lf 1720444884563640382) (lf 855780692129726512) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8265006124671624741008) (lf 900803496814116888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602263833815416992) (lf 8486511182484352008250) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510288977) (lf 6124985642184786214924) (lf 6510288977) (lf 6510288977)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 1103512759985618956) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 8560226080294565445652) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731785) (lf 1035922481624170540) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 900814491930394668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448523) (lf 1103496271203270726) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1044936279626416164) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635262088) (lf 109961363914776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559213) (lf 125352782102580) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865689) (lf 8560036922513145774088) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 107764488273988) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1035911485635477528) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 954868682575216704) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 693631314334793740) (lf 15369789635) (lf 15369789635)) (lf 3162431))) (node (node (node (lf 83572548509828) (lf 3383707) (lf 83572548509828) (lf 83572548509828)) (node (lf 130304007577765) (lf 136354072559706) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 134702523744288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 792718202718519322) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 8456142859) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 954863182198259764) (lf 169328347856916) (lf 169328347856916)) (node (lf 114912858317001) (lf 6493884492663606050824) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 891813892429758502) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 9150359763266782461976) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 918834387998048310) (lf 105015911309487) (lf 105015911309487)) (node (lf 120410684874907) (lf 891813890416492552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 7674737351848366751806) (lf 3195157) (lf 3195157))) (node (node (lf 1026915284114751620) (lf 12885426228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 1117002667207360584) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 1044936278015803404) (lf 125909316706469) (lf 125909316706469)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 12214845494) (lf 7046832167) (lf 7046832167)) (node (lf 12027736546106338197510) (lf 1026937271729553492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643239) (lf 7231862348601457147924) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 12483387450) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 1035922479140732972) (lf 7449600047) (lf 7449600047)) (node (lf 5436448781) (lf 1103492970520854566) (lf 5436448781) (lf 5436448781)) (node (lf 15906676909) (lf 882793493800976416) (lf 15906676909) (lf 15906676909))) (node (node (lf 954846693886673028) (lf 1026926277485690944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 1116998268757737524) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728659) (lf 7674539163777948139528) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284664) (lf 101166478983210) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87046201075363972919787536) (lf 8486340027006813945880) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557171377) (lf 8043681238323460374586) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 7674755336560062316552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408169) (lf 1044949469739286608) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453641) (lf 1103496267042521096) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 7674638249566820237332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 837764097147093036) (lf 401455) (lf 401455)) (node (lf 1062963875027648652) (lf 134703463465030) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449747505) (lf 7010555471708161441828) (lf 7449747505) (lf 7449747505))) (node (node (lf 48930482233353) (lf 1035951068926492768) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399648923) (lf 1035944469373550644) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827027) (lf 7674584199774221926408) (lf 1827027) (lf 1827027)) (node (lf 17249018049) (lf 882802289893998640) (lf 17249018049) (lf 17249018049))) (node (node (lf 2885984291) (lf 8486421091800106762264) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1026922978078392378) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 7010429357724455305228) (lf 123710025113761) (lf 123710025113761)) (lf 3424565))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 126457528238156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455614661) (lf 134702523645972) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 1071938082557329428) (lf 8121032805) (lf 8121032805))) (node (node (lf 5436088337) (lf 102258474123275) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 8486457131592242069548) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 1103503968455868496) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 1071946878650351652) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 123155503644696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 7822257256844736544822) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426767385) (lf 765686709349597192) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 1044943977549987910) (lf 3178765) (lf 3178765))) (node (node (lf 3020201989) (lf 105564659515436) (lf 3020201989) (lf 3020201989)) (node (lf 97926090784102505085681668) (lf 1116998269160849472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 7305649320498383061004) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 109961364504713) (lf 3539327) (lf 109961364504713) (lf 109961364504713)) (node (lf 6936768500368374268044) (lf 136354475212896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175202411205714526218) (lf 1103509462792863776) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960227) (lf 7674728324857902694426) (lf 16040960227) (lf 16040960227))) (node (node (lf 12013707411) (lf 100064014286859) (lf 12013707411) (lf 12013707411)) (node (lf 1396149973036711974) (lf 1035927976698888244) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 114912724066449) (lf 6051198663690790535176) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 999900283486847014) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 1008889885857579032) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299262110) (lf 954863185017077814) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 120410617757850) (lf 1044936277747367944) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424537) (lf 999903577189843006) (lf 3424537) (lf 3424537))) (node (node (lf 6912598055) (lf 14630469684) (lf 6912598055) (lf 6912598055)) (node (lf 125908377247941) (lf 8265123241897275113548) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 6051225691885624573972) (lf 130307497435301) (lf 130307497435301)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 116560715481146) (lf 7046733833) (lf 7046733833)) (node (lf 15503794375) (lf 1103458883646619656) (lf 15503794375) (lf 15503794375)) (node (lf 135805324288199) (lf 8560027921910960783380) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046280383705464964) (lf 13690830859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 1103478677137915946) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 6494001601647080685604) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253523) (lf 1008916274136809479) (lf 1253523) (lf 1253523)) (node (lf 105565532897432) (lf 1008916274136809524) (lf 105565532897432) (lf 105565532897432)) (node (lf 46734814781461) (lf 6125039683181291503624) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105581) (lf 882806693846089776) (lf 2105581) (lf 2105581))) (node (node (lf 106113677861009) (lf 7822284261949826400280) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695665) (lf 8265060181606887161914) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 8560226073697495678984) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 112163608428616) (lf 11745452195) (lf 11745452195)) (node (lf 48933703852101) (lf 1103512759717183496) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 855765298966937620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 819749693805658123) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 8412580083304722071596) (lf 4362477613) (lf 4362477613)) (node (lf 6376005711) (lf 134705074077790) (lf 6376005711) (lf 6376005711)) (node (lf 202317522141232) (lf 7674638258362913259556) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 12416393365) (lf 125353654730852) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 1026940568519524404) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023647) (lf 6494001586253917896712) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 1044931877553242160) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 8486457120597125791768) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 7822320312737077985344) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668512) (lf 7674512144379207122956) (lf 140752589668512) (lf 140752589668512)) (lf 3408183))) (node (node (node (lf 4899020805) (lf 3449251) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 134700107235348) (lf 114912455614601) (lf 114912455614601)) (node (lf 860233) (lf 738675007189975066) (lf 860233) (lf 860233))) (node (node (lf 14026940557) (lf 116553870114827) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 8412724198492798189612) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 134705744511064) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7231916401692590342182) (lf 1859763) (lf 1859763))) (node (node (lf 837756402512576650) (lf 10201579544) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 7379562420672666271798) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900407449987383320) (lf 7231916385199915925512) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326221) (lf 114361558040656) (lf 3326221) (lf 3326221))) (node (node (lf 6778298373) (lf 119858310889516) (lf 6778298373) (lf 6778298373)) (node (lf 112713432342723) (lf 9150539933640156676168) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 8560036924712169029644) (lf 57731139018789) (lf 57731139018789)) (lf 3473729))) (node (node (node (lf 352267) (lf 774702708119928856) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 15301853284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 134702523777060) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 6493992592248802672672) (lf 16040878251) (lf 16040878251))) (node (node (lf 1728659) (lf 918836587893719098) (lf 1728659) (lf 1728659)) (node (lf 1396180759832092710) (lf 954865381221548084) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 8265082710607389065360) (lf 828743704423596040) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 7084369463003828371480) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 1008906380545622070) (lf 35738356162593) (lf 35738356162593)) (node (lf 745549) (lf 855758701897170952) (lf 745549) (lf 745549)) (node (lf 3277083) (lf 7674755369545411149892) (lf 3277083) (lf 3277083))) (node (node (lf 127005338427555) (lf 16643981364) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670172896167502018) (lf 1008918475173527628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 6125039689778361270292) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p36626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450603d80cb049e00d4046513f81ba0b4289ec0f5004d44ee0ba8309025944e61848204a26f05d40615135804a101a899c1bb03d91d9e0dd81ea815b02b43b38843104e162a7dfc0451f7d44c60218072a25f137431c5093807e424a896c03f1fd144ae3b380aca1270514849512980863fa2893c46100e5449607584d10185448e0758764a1034204048512194060d6450c511f828a01da88ec4df0a85446e09680152135446601f9092a22f0a7c168477390861dca88ac37f031d444e3f7874ca2230154040874321ed443e42987e30fc20e12886c4890a01442e3759088a21303ac88251078fe2200e4348802a20b021c14c80c28fe7039c0d4476589a6030a3b0c0ad0ec21d9443388570e9a1fcc0338007081d440e14d80c2a203110c276508da11a065a87fc0b501820b3287ec02b012143ee05a82d0a1ef12ec02a83b721ed43e602a90f7886e104287ac055086e10523b5c76b015916463958590a1e703cc08c50f1816243be05e82cca1db1d4440750eb8ec202b23e9c8430fa541a60569069032d43a605880bd05a141b600880ad20da1cf23d3c8290f4d1fa642b87e8a1cf06f413e50e581e6425a3fcc7d70ff1420684080aca1c7012413290e1837a079a3b1c7630159437e06e82c8a1bb0c141d550db837641ca86cc055018e023403390d78ea21d6a115c32b0455435614e8376a1a701fc11550d1a15a433e111879b10c11ed643587b4a19b0aec1c250cb81ce0e7485f50c986ae0e02863c7e10e161f8c43247c990d61f223d2c8430f49431609e806ea16f037485b50c381ce0b42860c8130fae1d7a85fc29b05a1419e04180dd04da419a85ec1a30b8542ee42e87dca173197485650b784da0b3285ac29b040942ce3dc879b90a21e6a858c0b120f142be14d9054a15b1bac38350ab8dde1c1c17c8217070142a6160838090bb217c42e47698ed202b240ac86b1029429e16c82eea06b0b6419747c7870240d43e350a585b20bb2851c17d06f5428631f8fb8a13f0b741af832ea13b036c0ef486d90de21b4822476f8ede21a43a7509b81c20504037509989aa030a0edc0d903b5417e05880b720bd425e0c0830702591e8611680ad20da1e823cfc8670f3d42561608ac4a12703640375091807e413a847c1b90c1207ea3c8c8570f2142363c3875190ae1d42845c86f0f8d422682187068f6b1ed4176475990d21d62843cfab105d421643487a0a107059c056808f21031d84433875683b7020c0ed47438ff202b43a1876aa0ff1d94056507d876602b4208876520f7215c3f947938f2620a43fb4fe780863f9a83cc04100dd41de04484cf018541d622f862e83bf020c82f41db807e026a0ebc1d703be076c54a5061815a41843a65073854e0c14102507190861dfa837c66503d91e36433878c8ef721a43bd47ef90ce1fba836c8690ec541ae3c18190a0d341843c150678092026a832c0f30259418e434876e8e83117c2a141f18e821e4a0f4c1e9002e07c20b1c08501f6058a830c8670ec1417e023809aa0bb0514037505b83020dea82cc0b101660dea82bc2a720ab06ec102484f8376081a3a3c747109d414e7d68704a0a3006401281e69f8b01147e2504f81b201ca7d7c6eb1f5d0dd621384dd0b750dce1ba80bd06e51f1637483eb0a591d263a487c4a05340a43e3504d8dd21c5a825c1c5038e1b8a824c6e50cce1c4a823d0330e971d2c43650458dd61cc2811d0230f8d410e42d904190d61ed23a2c85d0e8a1f741c0474b8e962164384503f855e0e0281ec10505dd40ee37d86e50e6e0c6438b50398dd61c2281bcff7004d40d63a587d8a0671bcc3985031831a0e0a817c38305f640b63ec87bd90de1ef23dbc7b707061d143ee502b90da40a643787b2a04f0b5c177502585ae07e417c502390de2162810c7450f820bea80fc85f0f6d407615182448a0f1a4424084ae89fb13f405a8506a0371b9c29650198de60d6417c5017802a008c2005015837e06f41a35013837a098c122501181c601ba7e8c3c11fa1403e09d900d81e60442602c6150dc530066008c038c7a193c6024c0198061914600500ba016366c21a8d928e371cd438d500b9ffe367c21c8d90a013044401081eca00f0d341a350058df21c623e7c8670f9d400e1a78728a00302d405f81a89fff112c2198d949ffb1bf42134ffb884e187e30a861f0dc53fe605d80269fef06fc0e086e29feb1be43894ff381c205d40a081a69fe313840614fef8e6e1c6a7f6c6f70e313fae0708175028206a27f4c0e1029a01ba410c867104106c609d80f3022506ae0d880b103553f9e23480729fcb1b9438d4fe38b6e3f8626985049fbf19d433786f70dc53f7607180729fb7119c0394fd981ce3f5e1ce82d09fab13b43f7886710153f4e14f86b09fa3022426b84869f9f16e43944fcd82f2069c0d48fcb8e721ca27dec08907763ef27e4c4d108ae3f1e1dc84269f8b039423280729f8705e42db84d30b3d3f06268845f084d3efe072846500e13ef624d84cf090d3eee0e182449f731c1c2f18fb790b620c643588309f6b1b4c7d9c6990e5113ce27984fb01853ec637586350c7218ec34d8faf8e0e1cbc7d6c8591f5721bc4364fa9820605827d3c6ef0e1114462878511004d3e9636382ec9f470afc3614fa185ba0d541964f9f83860a841064f9d857e094a7cdc1f90445) (ReplayFast.packedGroup 6 0x49de2e385e2a4eb1834939c82b105d49c639b8728823703d40af41158236005408a526f8e6a2102936c669108149ae29686dd0bf149a628687c4a4cf0a8c1bc5265863a1c5a931c3c1084d49862e185bf075e46641d4525f8d2e1ca292ec6930e511026347872887ff0ffc00c8408a4b71d1c36152598096128c92bc3bb08014956286853086630d5c198525380f601fc90e52518a1a14ba924c6eb0b9a12042b892490d09493e1fb8530a49b0fc4299524b8e7216ea924c69b248f161c396524585ae0d6417d52438dba17ec2fc8051077a1002920c50b0a5d48fe2408576a47b0fdc2fe523b890247a291cc7cb203e429a91bc23b200d48d62e68684a46712042b85231879a14b2917c5d1004d48b61518376a2af1b9c8ab522b8a1a14b2914c3cd0bc1489e2e885cf004d48962868570a447144c2b95221869a1ca290fd0bb0705487615f8256a4370fc4296521984761a1a90bc23b06810cce16c8332a42b217438450a385460cf485152138106036c0615211802a079a907c04b0139483602681eca34703a48d1520b8eb21fc23b2c17901d21d92904c28906fe0d8a903c6e703d948162e98684a407032c2488037012148060188431082247fe8898066a3fb00fc04e51fb81f645228fcc5130ae147de0bd80fb02bd47d634c84b48ad715ac7d451f3816a174c8b45189811a46240c851f181c63f6e0228fdaa3df04fc09651ed8bea47ae2978406a3d3144c2c98570a3cf053c09651e582e6057a8f1c0cd006e125404851818d1e4602081c15f02c6040c2b851e1859a477e0608500a3bb03ac166514d8bb645328edc0bd034d47661388728a3af0f141e186e2a3ab0a741c691caa3a7436420051d187460e6c39451cf89a2109a8e6c50b0a5912ae13984aa87230a7407383910591472e07582d0a393116421351c7897e20b20efc0dd03bd47160c080c2a38716dc0d751c1872e1ca28dfc02b088612548dec0672377435c047517182ea45c28dcc183025945c61ce9170a36f1a4434551b5828a425c00a806ea36717342fc51b1828a40428d7c29f059146b614f82cca35704ec0d351a981d614028d3c391053a430a8d2c29120fd468e2db81ac87270e4c39451a1865605b40a9519f86f20b7c1a3519d871a0a74168519b86d6030a8ccc29d030a448a8cbc1851fe1465635891938ba61a2a8c8c50b0f89463e2da84eca31b0ecc207518b8322023c8c4c7590f09461e86c8404a30b13848b45183801e103a7f8c2ab1fe146062e6868aa2ff1dc43ad517d85b20cb28bdc495011d45e601281eca2ef0bb482087db070145d62da8190a2e7134427f51718286069a8b7c025080545b6003840ea2d71cfc24483d8a0d720b4835516985561ac28b3c525021545961948152a2c73fdc0f74fc789be3f1a8b0c04300dd457e1d98410895712ac04f427b89be030a13bc27b0e4e09da8aec791101d44ee1dc84590809444602480db04ea026a880c6910e5143f62fa81e8a1f30ee420250eb8d2609f286cc3bf077a1b8a847c16f1059420e1558378a1031ef43d9507981c2051c83c500b88c244c2804c0f3200b04fc08847938f2610427ffc07b21013fd6064908290df130c888477f851e1dfa115c07f045521ae06991008b2313342c8486980b2423a433c07b21b1217e372900490af18ec8054855809a4022428c4bd21f1211e03d90fc908b01340f34843889a3ffa033c05500cd054e03e8152812301ec048422d80fe08b20aac07d02a9055e03e815688270164209441180b21042046c07b011911de0408476881f0164207441780b2105a20ac059082907ee02b81fa88eb020423a408f80f6023a049c07b012508c603f823088f3020423c422f80fe08ba420c6e51fe920f60a1913a9077217c41d47fb90be1fea3e0c85f0f811e6642f87988eef217c3bb483390be20ca3d5c86b0f55004642b80109037215c40d477190ae1dc2416c86721d5200643388408fc7219c40047e18fc61f823e6c7e30f991eee3f187ba8f631f8c3d8479d8fc61e723ffc82d0ffd20e6428883c8ffb21443fe483590a220d2366c86f0d9920ae43788388faf1f5c42348298fae20aa40fc7d7103d204e3eb88128fdb1f5c3f648279052211240ec843104d1f9e421881c8f13210c3c4473d90d21cf239fc8690fcd1b3642a86cc80231cfc008473d8e7a00428a7c167229d456e37b9048a09b1be4826501d810e407238dc6e50e353fb63728feca027021c8094fef8dca3fba8acc0511fb53f8e0748fe2890f022424340a38106028a04fc083013d17ee37385fa848b021c1224fbb810e3eea389c6e50e2514be374852e813b020c04e409b8106026a050c083014117e637385f88bff1b9c2ff45fd8dce17f2299c6e90a6514b6374852c8a631ba429847158dca1c5238cc6e50e311c5e37287169f5302147d44161810a05820afc08502bd439609f90e49fbb010c7ee4fe781ca3f9a8abc6950e51455609b8190a2a705d40a1812ca2a305d409d9064a29f01f40788152a29b1764013514b8f721ebe42887aea29305d40a0812ca28f1a6413c511b82ea050488d477f80fe05b4195877f02a53ece39c834f1f65451601184268eff1dfc11851438b3e1e9628985768eff1e943bf47d581d214021d6c8290fa90e961d68721074920263eb8808a023010c80850c5808243123bcc8670ef1)) (q (ReplayFast.packedGroup 6 0x49d2a04c6d70da21b74825829b040d501e025809aa80b10fc24a8037019a12f41d993790fe241ec39f880f07ae1524276474380fa01640b7874326f1500e1d984bd23c61d6ca00d07b081d4ffe022846700e14ff60d49003034d4d3e37685c7269e1c1a3a5c74b0e594fee019918aa7f3041492053f78e8a1c2a9fac56d02c14fce24d8fbd24a210029f8d24108011cf603f81b90e794fbe064808ea7db00cc08553eb8ee21df28bfc033019245fa9f4c6dd0a614f9e1278090a383172c2fc439f873e47029f2c8290b15182e34e860aa7c71a741ac92c8a7c34f846b784471e954f8621d842d1ad9410e383904305dd4f7e21c84451b054f7639c8729073216fa9edc4371ebd4f662268f529efb4f647bd84511ef94f6622384491f254f5e218843d08763e2a9eac43b086e10f47cb53d383c20bcc9e8d3030bcd4f3e1088eba9f5b42b437586a31f5a1cb29e6c20f1ac14f2e43690aca793164c7de4d959b2a10b46c653c78496093c69453c5849a354a986d30d214d4f0e2148674a783216c82090269f233e44226844f1f253e467c784511f214e462e585fa90c74e446a747ff8ffe218a9dfc6750ce6172c2fe4ff580fa3fd29dec5c70bc118de82082f28c6718dc36b8632a777084470d53b988763d5a7a6c4311e99493e285924ea76f1bac39653b589021a129d9c35720894ec63da885aa2ff023c8bf810aa75f4eac6b74e41886e110c72053ad9a0a10ac68153ab886e110c7a553a98e9a1fbc207520ba416023a9d3c6fb06324ca28bbc2d722ed4e961608384a4030ecc9004ea39d46086c77053a3841e08446b253a1a4ee4e7e98182eca73b1cfc1eb539b8ba618d29ccc69d0e594e5e1ac9033272b0e049c9c7e110ed4e461078d68a71f085c695538d9a3e085c690538b84320884741538986960eaa9c3c21504223ad29c2c0310862219a9c1c5cb0c694e06037801704094dfe3a987f5086e103c0038066a6fb1a04341862ea41305a4904502f82da40ba9bdc34d06854de61d9842d081d4dde2968116a6eb00fc06c8070a6e71fa440253719ff2109a9b7c4df084d4db674682151d0d4dae35685d30c5d4da625193678776121a9b2c0f102a94d8e14580cb20fd4d86825820482af159c0ab535f81b6026a1e4c51507921b8a9aec56d1fa14d6e14681faa6b30ff402685fca6af19f4371535589e616ea93fc34b24fd4d4e4fd8959020e29829a8c207003a030a9a7c85b106217829a6c34b0e514d2e28593498e021b8a801c73920054d1e0208074a68b1bec9a1c66f0e254d060bb929ca67f120425a53258b964c9292bc5fb0bf2014492b533d8b9a08d4343533b8e02150a99cc3e307ea009a99bc3590705464e044808723254cd615786bca66720cc42653318c922502997c5cb265b107c31a532b8dee4ca639b87149e333c646f7824b1e4d4c9e05d80b90112021c36b86f726294c9633285f8a64707642f3532189ca1aea98fc089010a15d298ec0b926370074102531989ea170a98bcfab0e5d4c56358868ca6271a6c3975311a082429a987c2ef261b1eec4328708a6170d3c984c6e724bd4c1e041808704fa09dc34b92f0a60b178c981c8350f714bfe16b92ff05d9399e1af8fae9cc3398473382151a214c0642d904121494bfe3dd886525f923ae0ea81d911d54bf632e8706a5f7194c2f152eb8112021497548a390fa223408388a2a5d714342bb52e7802600740f348bba5ce22ec00d80b7025a4bac96f88b6a5d70c7445b48bba5d6225c05c80af0106021c44982dd111a22ec17d87bf20820bb40e781d511124be6168827691771bcc45d46138c261b8a975c89725d6224a97bc27d25eb02e405782d0a5e7172c37152f1802600740f652efa5de1c1a973d2e9114e4b9c920857d114540868108872a5df1d2443252e791264b9c44b52ed8a0a12ca973c105111a4b9c975c35f11754ba604480850f49435e015806721ae211a973c6ef05ba0bbc84082faa5cb1be438b52e3a32a1a22970c0b9015e0b3296fc6f90e6e1c5a96ec2a10386081a96dc29b109d4b6638e92d78392072c37143bd877a142c2038665080147261dc91c8a5ab131c1db8609082d4b4e3048414a5a30204262882ca59f088477c4f898b52163a74ccf890b5216d474c4f899f1216b474b52cd81ba097c04f52cb82fa0cf40af52c98de21cba963c0e702ee030a962c39d05954b0e07392c182f2030a95fcf4f08863d7a95ec29905994aee2688500a5730a6412e92b7837a091295ac0e122c121b643688589f6f193c2f38fb70e0d4ace20c8026a30f01448c352b1891e122c6dc52a7a54e0c92957c6bd255b1d1c43052a78df205dc95352ab876e130c21d92a9a3fe103a953c1af0e6a0c7c38b42ff81d2036c6df42f785ee1b1c17f52a58056123c04752a38ace11d2950c04d022d4a7e315820ca2cf00ec8b3529d810e0a8c061529b9fa24a663488686a52f0a9c10252958a4a156a3b7c4470a4a1dbc033529386760dca948c29d06f11dbe3b7810aa51f1f6c1c1528d80a217d40f6528b80a2009a944c2c7069e1a6404b827ca50f0a140db824904594a16265860308214a0e06080b5040e005c039526389ae498a169c0dd013d0b2e16980b305954a0680f87dca4ff0d9c16f8340a08f0d7c823527d8cba194c5a6527b89c23f4a93cc69d0c921af2930c1a324c1) (q (ReplayFast.packedGroup 6 0x4c3aa9fc6e705ca1744371553d8cb61c2aa9dd1910a0940f633187188a131424365903caa730b541765537a72a1cbaa9ac1d505d954ce95790acaa631a7432286baa9231a54a48552fa93a0d649ca503da07a14c2a96c1d5299154ae32d9436aa531a6c35e541f804e0b94a0f552783c2193ca90c6eb2a4154961fb852caa470fdc8e65521a15a1ed67dc885b0d921ed29cfc6c7273d51f6a3e870aaa3f5134928551d8dfe175c371551b94ee15ec53755138dba1b64a89551993f2545e2bd89f6aa2b28cc2bd8a34aa27080431c55118dbe0d02a87c2df26955436286852d24a2542e1dd9509809e100aa83c105204d541616f836f0681540e52c858314ed5406a7e9026a9ff29cc2c18a54a9fb041492854fb8b0628baa7cc9f90b0627caa7bc50d29eb01440268530981330242bf8bf4a9e7075412954f18afe293aa77ca5d0af6297a3a2c7450e0d53b616f8348a9d70d648bb54e983ba45da594c57d0b0a2ca2a73c57d0b0229a2a72c2050c69538e1ea8b1897f315f42c28bf8a9c3014420254df8d9e1b44317519f82c2467c1a2538181c64e02a6ec2d728220bb2a6dc6fb06320c52a6cc581141d20ae4158858a143171c37690a0a9af0b5c37a86cca45f17fc2fd83fb245d40fe1a9903ea9ab4c0c17954d38a264ceaa68c56f0dc54bce38092f2a99f041c4a753b1a7623e9aa66c6fd083e150aa5cc6ed2971028e02480a2a997068c2df54c985ae0bb2a63c34b205153161a582df06ce0d0aa61d4c3149e160c52f54c38b0a160452954c180920272a5fd30305e152f615782788f6f0d643db54bb8a3605742b9527783ba49daa5cc63f0e0d467e0b0919ea96f401c1a0817d02c14ec616b93b0a96b026413e54b38dfa1b8aa58d0a705de0b5c5ad54afa8fa1c22a56c0bf06f144f6044852d0a5e0eec89e52158f961bac90a54ab869e40a2a54c0f50221529e9df85fea94b05f41bb54a38046006408b44f789ee030aa50c6e50e6a1ca2a4fc32718fd527637983590e5d526e37e8542a9331bf431c502386ae42b4811917ca217442c85341cb839606f42fd54978c8a4e64630cc6110e5525636e86d70a85524e815872ea9230fb4992548f82f6523607d8160a91703a428247b78f6e409aa44c64f0d79470633191c0a7331bc49cc5487a8be1af4a42c20f0c19520e37c8542a9031ecc176547f820e257a863d0c7070951f631b885aa8f7009c17388578a2e1b8a421c85710854afe083894c9ca74afc6ba4e079c0e394aa3cc01903d949c60b983aaa0531b949384333866640a4852486d90da1c22a3bc4f50b7551d67d5946ca8e70fb42fe53c1a7823e9aa38d21f1f4d51be1fd8c6583ca17f2630c85d215931666308c590e563192a36c69d259151ae0b980c2a8d3041c4ab472d8c0e1cb2a06c5450a8e292a7dbc3d31f6d4fee14c82d09d331bf43394e9588ba18e43364c7582e606b2639cc730b5216d463a4e539c12392c2d68e529c9b1a747334e079c0e16a42da8e990a4a382a703ce071f0a16ac74a4cdd8dd61bbc57c4c7398e616b466e4e078a4a39342d58e06a74318f49d050478de6411a8f6c05123d946260649188a3cf060c8f352498d22492293ac63d24e91d0e2648742a69f18fc9a7538b81924fea305c6f10c154dfe069937ea6db4e2c9b6536380f64d8a8aac0cf22a93e2625f8f8890df034c4374ff181063fc29f6c69328194f9e07893eca7af00d49f3473d80ae1cf29c0c29b27013df69eb8f7c82af05bc0ab534b8dd24d2a969c4cb25a545ee066917aa57703ac95d52c7853a4b1aa33c033011946fe06691be84570a3c1155465898e11e22c8c1710b2121a6148886890cf00ac4334301838a0c02a12c0512849507625d941ca82f05fca0b53f582fe4fd2a31c03327dd518614f8fd8a67b1a4c99e545f8c7a49da94fc2a9253d51761ac9032a8b7061484151a382f2468a255c0df095545c60739170a36b038c8da512781c6449a423c0c7108d48d63479234a813185ca0454598e6a4b92a2bc31d25bd15ae0bf856a9f770a847dd545580fa01fc199545389c2514615280c2a89f078412c544d820a0bcaa25c6450e0d51263318712a88f0b7c18a52fb83ba4beaa22d33b22a1510e32181d924ed510614d820aa55320c43cb4761804200540f6400b8ec2000c00592a8a87f03cc00a8023287b4904202430186020822a1dc1bb041150e62e6868f0bf550de36192ad0e154a9e1c792a688270ecc209543581be02829adc1b926b550ce0268118a86315f42c28a50a85f03ac07385bca85b1944323865b18393e4637f85cb0c5d215e7c88856a7ab038c16848439f22367c4218da29f234f547c84be98cbe19745f44bed8c7a19443278bec97cf2fa43228be6a857179ca14d3330d793fc606c8ff0a09f00fc234904ea3fb03648fe5427808203cc09e8112a84b09742fa81eb837a07aaa11c50d0ae5046e0bf811aa84303342608ffea83f1b8c86c90538bae009a396c6eb20a61cb2a0ec3b5091611d2a0dc37b06f20d2c1a353cf8c364dba851c30721453a8e7518215279d5066165829904fd46ae0ba80db2355505e26c856d0b3d505607d9096a8271a442ec847f0d095046a0889d103ba278aa08c1d503b227ea8f7c0f3060647baa07c6fd0c5d503611d8278a8171a7439788730f8220ec17c86c90c1949d62e392770d3a) (ReplayFast.packedGroup 6 0x14941eb567d81be133c24f809d0032121ab3dc5cd0d0d40d681a87daa74307749d056798ba64862b3bc29306c5550616c9540aceb0d64a2e88770fc216c41c1502ba056429ab39d45d2726586281ac7c920694ab6a8385308e5b182439646cda55a1c1a284d04105b21424366567185ba0d5417c566f869a485aa43c5c710e221cc43a883110761d1ca43566da7d217f2b35d21904765442aadc65d2ab548663499218a9df174ca4c52758de249d29bfc4bd26fd539ea7394eea8df1a64a37523d8d2a48f27f8c1851fe14fb61a693eca7af032c9eb533f8d224cfa95dc45d2575519e064946697af1a5c5eb55a38df61cd4ad1502f82ce40ba930c73924c159a637b9448807300e421c83b30bbe599e29283daaccb110c0188066acc70b1c16280c2acc30104038565f809e1002b2ec0e92131487e90f8706acb70a7c961559bab365862b2cc04500e93eee3438fbb0c71595eb1882ccacab0d5ca9b56538106022425a56179efa3624b0b8da2aca33b9cb0649058656159c4824bcd81b2027a5e3c5cf07d217e25e2cbc5178e16145e6564f8bfe17ec2e78400ac9b0d5c57d564b8172009ab24c77b0e9d591e2c385be92fb0d5c4be5645830a0ddab21c6ff0c692f5e2e881e30bf52e1e5c38bd6ac833bac1088d6aaaff1c04abf549386ae524c852563f8aaa2fc2598c59324452ca65948b310afe2c9a5e2c57d0afe2f125d4c2d92c7d2e765ce8ba90afe2e7a5cec57b0b062e72b12c6fd10ad3ace0428087068d21fe43f8065118537a604496249bc706141a14dd99bb23c546f4824d1d8137666ec8249049e378a6eccdd904963aca54ec35906ae2a72b1fc357065d58f605780b9059158ee18a963982460c9ab1bc35515f158d677393498a264d22b19d1430ae958c614c829f0d0d58be14c8244ac1717342fd960b2c5b01442fc562b8576089a8bdc03722f5563e36f81bf2b1d58a6a628322a0b7048c82d562782f603ec096521180424842b12c3bb004d588e0fc8c0cac43151c4c743c7878e121ab0fcd751e4a085477a561d854e081ab0dc4dd084d49163799244970f2eec1aa8b86ac330d5c1c15617885e364a840d4c9210249125b4c6ff1dce1b8a5aecb5d16d12d4e1ab8b52ac2b00b4033558d87724dc29c3d58d1a5a4e1c750561383aa088ab08c1d52149583e05980b106ed3c5e7928ecd04923c5ab06c70110ad582e2e6868b21c217ea773c2e11dcd57e605f8426ab1b582cafc4ee785c6009a27fc4d309fd36067988d81042a3bf26b3cd671dce08846a64d67842e08646b34bdb8552081a5c9cb93134e15545ed4b938a9e151c4d4474b8dd61d2a5b4cb9306be2da25f1cef51d9a08446ba49ad97c626b4ac68c0eac17086c1078d40ac1335dc79382151df1581e99c96058e02145c17186e2ac07161c6305601974e429459d55ffa6761c043708314abfb0d5c19655fb86aa266aafccedb270e356a5c6c2e921b1002e02c800a822f013c08b4b63971a0d7c5b14b5d86b20d5c5ae55f78f8221caafac0f701f21b8aaf9c0b5017e06baaf1d5e31db608646ad55f18a2a0f2aaf7c31b062957b616c82d716b14c0698090acabd70b049cb55e981fa1b8aaf3c35728d9579631b884aabc7085c1108d4095d307e45744c6198c24eda8cdc36923353026349900297f32fe460455e189c6061c2e155df92ea155c58d4965abbe152c2a78964abbf2b242ab8966abbb127439455db8dfa18c2aecd3d105d9575e8dc8542abab02cc058837895a3076456855d38b0e5172a90c1e12a41574637f8630ab9f0d641c055cd83b23e72ae5c6510d8557260ec8a8eab8f4e4c39750498dee1cd482455c587a2196499144f189f213c406155c387ca14b29cfd39f0bc5570637e86e320a7175482955bf87ca14c2436c6eb10d956f615f8fa30b660e12addc37905560a9c31955b98f561f6aadbc2bd044d56d686084ec8e8b193c3a255b38dbe503aad8c7e30ead3e6e41b879d1f354c5e98b8848ab5f18ec42055ad8112030aad5c1dd153556a61e98bf4ab4f0b0432986bcab4b517481594c8ab470c6c38b55a1ab161b0a887d10f0d85567eac58380ab3b4ccc3615031a062566e94082ee89ef07e430644ef89de13daaccc3cd2399565e0708076ab2b077416b93a0ab27011c08b559185524d82ac7c5f900a2079aac6c55317bd562e3a387deab13153458f558785822ae2ac2c6450d3a556aac1c51508320f2aac0c2bd0d7955fe28a86e2aafb0af4a1b557ba0c61fc2abcc31b0e3155de38f8712a4cf0d1c9338342aaeb0afc35e4abd85822af2ab9c5810b062c9aab8cb330b0a2caaab7c5130dc555b643088390c19559e2e59566a65b1bf4996556b85520812ab4c41f08e1559e20f940e939327245995565802e009420055638a6e1b8a979c6e725e51d1615f874497c72f8c4d655618a8e152c2a789a8aabf1bcc3974be38a9215345f1555d982215544e1555b857a54caa79c2bd29e5556615e8252a8171bcca054b3d85ae1bbc17c49c98afa2cf24d6c9c9135a15144e052ed8106022405780bb25d9555eaa58340847b073411e80c2970b1bac37786ed170955562bd8b1c89cf139c35d55539d321b8aaa8c65b163d553e1a18345010e552aaa6c085010e0d12aa5c2e505ce009aaa4c5d10399551e2748fa2aa8b12d406f8504aa870afc1c055418dd6)))) (q (q (ReplayFast.packedGroup 6 0x5cae0a28cc0ae53077456a5629ae4a1c9438e86e52ea204cc09a972b0a9e1554b148c6f18ee30941938323060e0eac8d880e318d201dcba984690b8558a6ba897252e56153c2aa97290e4a1c8cb149119256a038403b972f2ea605d4b9a81a701825d54b318280aeab1b9ca0857538dce1ba460581dd16655cbe07080772e5e5d4ab14d7252ea204d461e8c2d2e56153c2ab85550d9e1b4cb1485430e3a1ba452f8a4108ba16eab14c6e913ea1ba4373935302ea1b941938a5f0b26299ca4697172c52287aba9c06f256a0114640572fa2324ad46218c8908d21184642940519055caeb95972eaea35d4437286e90a462702ba8c6e92ea2148c4ba5751ae4a5c3437386e90a4626f2ba1c6cf0e3a1b4c2a197430b75444e8899686ae9f127c06f84cf0a015d3611d927eae6f182c9cc840b0b0e150ab9ac71d2e6a030a9aac71d232e0aac9aa572b8dca153cb954cd799960144b9b4c738eb2518a638cc7319ae31c2ba5c7ef0fc95d2625e8fd52d0d335e2d585b519ad5d1e2518406ae4711bc23897232e8b12a4907574388ae1174665520b819a5a1c247920aae83330422c8cb4ae7f034cb32573d83365cee2cd85bea43f1bbc90f569582ea1b3c369969501855ce602290f8ae6f1b9c37490f8974b1b943748b7518360d7c5d257358b324d52b99c71d0b7e170c2cd84f2ae6330342aa89beae5f1b943748a64938f151c2a789c6ae5b2994b95c10713fd5ca637488a2ae4f1b543928eb311755c9632986e70dca197453e572381be036423857218dce1b9460e571f8e3a13ec0d085c2ad0300ecb40571d883e19d2b8dc6932e33174c343571783ba4c0227bc6f509ed5c568599612a97b0d547d08381045252f2b89c2a726c15c462bb811b0ae13b460f087b49a6f34dc21d8ed0a2df005c8b7570f883e18bab86c1dd0f695c2e34b85faae131394361570788863cdab28d651004d596e270965aab3b56742f3570589c213649024de382fe378a69dc513078d218eb8288631a755c16b82821504223b12b82cea904363ba2560cac528da2b0279dc4bd09823ceab81c5ad03295c0602a80d1050a44aa906c1bb24195bfe3278a7aadfb1ba43945373876a11dc9b983d8979b00fc5e646bf8a16490435f852cadf74904b7cc04f0a595bde1af82dd06595346a688346adeb1bbc97e56f38d2a17fab78c0f501f215cab2ec087054a5972b77c16901ae1daab76c6f503f259c23e3cfa106aa1f1ab75d6eb1d9e3c9c1078ef8add75bac10e82131db55bae75a82171d414e4e1e885e0a66f4e4c99b56db8b7603a42df56c7803201cab61c42d0a4a290260ec65d18394f260ea81d916991b3636686c2a78f4f1c57a81d515494f1e0ee81d9150d3076329864918394c6e98d80c2a78b08546ef51a9805e019a8a0d2110221416e0458dd920b634ac21d8ebaa0b7092c9e3843b1d59401601081109a7b00ac0464d358afe277a458d5f50221225e7fb920c911b1abc11f868685e31ce40c392410b7e170c06496c706fa1684b7581990f0e1e1483d875110361d6435f93c905e11afe079804f20090bc68f487390b8616fc0c180f309c614ac02781050b4222c41d483a506960abc0888d350d360a7c89188a7111a225c16c86bf10964104178857f2d8534d61d283a9069e0d2c07581830a7a134c374853f024622ec5c69103004e3fdc69e850109120fdc0479411005634d269ec51d08520fc4b67855b282234e2458c7390b7e060c079853d0a56013c04586e911620d3c1a58389022214fcb6d91a920b60db415582a7171a009c7fb8d3d00563a8cb67808d0876376269ed1411a6b34f469a5141806a45049e2808c9a7b349c69e92d51a6546a609188ba91631ce42e185bf09a61ba439483af094e0a7489191a908520fc4231871b2d9e22c445b864f1aed5bae09796e981e6013c08856e7a5ae0912b72c4d90ada4d9ab71c17d067a040ab70c4d926cd5b7e0e1861d040d5b762b18160ad4f17d4b5356dba5ae4072b6cc28920d15b5e30b86e2adab1e240cb56d1ada21d4ab69c29310595b463f3855aad9f00ac03356cd816202fc280432f85ba0cbab65c17f02bd372603f807d1b9137ce26084cb1be55b262f796a6971b00940118b8cad8f061c39c96c59f8a170ab61c035011d5b063f6875ead7f010c0f681e70d2e17e2a0cc7130e3e1c84a0c82d0ad7b1cd42e1517581ae45d2b5dc5cb0cc617eab5cc1c305420812858c0f3216204b2b5bd05500865ad6059806ead675a3c10580ff2d6302f409656af81c642fab56c04120194e56a3682c127295aae51e8a79031a257ab54c29f21f63f4a8c7c433231d59ee347967aa73f0aa410547b58f6a1b149cf47b58f6a1c1a89ac051226a07bab53c05103dd5a9626c848692d35a944b4854712cd2b8656c8ae10a9225bab52c5550a9e2b4ab51c58b02aa1dec41156a18d3a1914733569f89ca0f44999c6bb26661782b4ec5110a595a6e2428570ad3301446f456978e6a1c4a840c6f321014086379902120655a563b284d10a855a4e34c82caad2314ec29a92d6ad1f412c104568d8e361412b24c02d01e2033c0aa964900cd5a2e2649378ad1303842e1568789860edc207568581e2059c0aa51bd888e12448de51558b5605ac8aa568381f64fd23b7c175028606a21cac02d0edd0e2e1ca838b0e515a061d9842d2cff) (ReplayFast.packedGroup 6 0x58f44788579817202dc044801b010e021447c95bb283604b4a2b86e10af224c247cc6ff06224e6a478c3b70986180405c80b7010e007404286fd082e1fdc0f888f128361b7ca7248f185ea0c449ad8d0f0ace3532440c8811aa5236e3fc96ee91b302ec05b926f0b3d220631d88810dee4c749cd48818dee18ec44087150e3e464a440c085010e53b431d93a7016e02bc009801d063607b469488f111b6242c44088d911f219640ee88fb2092241c0d7818d1a39236e009801d03da021c0428357122e343446d48f1802600740f68087010a24fc48888f11a1b07746864d29802600740f68d2f017202bc10e82d11ab93436686832b1a515cbe04380852e515cae0438085069a0d12b94c34b0689354e329893a99db33b4694824f1aa558f6b1e88b6ae4b174c371563d810602e40578013010e007431d9725274e07b469992f92c7a08746b05725817200741028d470026084c0f68d32a45f1a54917571f804a008c174570d8d2a17e29f4c3f727d248f2511ca230b02287ab65c0230a325a7e2bb96cb0ae15a5651e946d147158a61a6825f053a0d1c0be80c2ac4729942c08a76ab93195cb8655c78b022982a94ca210afa287aa46ca210af6288aa0bc34d281a08dcaab540d804e0574aa753e78b06288a9e1c5cd004608ec17392192302401c26d815d090d4bbe04380892301319634b83fd18c9485e11d834d27da45e613f908981ba027281ac5d103c648f274ac33f0dc5335e328969e997f0d5cae3961899730d5c81a961898e31b9c3748ca52276329a633c71d0b852d3661e8b4d19b1306e26d9168981f10dc2218cd719a12d3621b8cd0907f034c0688caa8ce320fcb149725028633046389629107e050c0a08c2d005a5c94660812f169a32ec06980670e9a1d4c3f787e7181e0f34292855b0b5232fc338853d08d519c637386e50ce214f43008413196d303e41f962902860504616812f005a2d3465d80d300ce1d343f7972518cd2d3641f96292e4a050c6608b4d181e1494a0684631969303eb14883f1836067c0a18141185a1b9c37481232e4e5a5465c81e918fe303cae48b3499731c9438e82c5074e328c1538215191d31c637386e52785319e66086e70dca319c33a4c1b907e58a40a18141185a00b4b928cc102ea2d3409786e70dca06b406280db01d2312c65d844d00ce1d343a787530fde418c3f38c1b0a4a5034633d741196e12f420a86010cd9306e41f962902860504616844d025e4f9c2ad8c670b52523c65f856d0a7a32e4b438cb6969b20fcb14812f2e4a1b9c37285a10346066c0d0814302823304616802d02462d3429284470ab6205c3f387ef0ea6019c05380d326f232ecb688cb69823077453f4ba58dde4224a644b738946483a5a6d72719821b543928cb52eaa10a4ba097352e86118c65b82830b2632ec25e948d01a6002c633926702da0dcc6594aff969a076454c4aef968607645494adf85825672569c05122f21012551c1dd03aa2b7a41fc523107d249e36482ec907f58a4b9286cf0dca1ba4369883f124e2b4c0918b750a86161c551835327962dda551c6e90dce2dcc3728b750daa1c945bb97172a422d5c90b8aa295a71ba40918aee924f5c9474a883f0da21b3c36a87250dca1ba439186d3124e2ce42a186ef0b0e1c1c42c8fab15a62cec822835f18c22bfc34d8c7095a71ba43728b3906a64f2c59d4927ac520414b95814f2e4a3a5441f892715a61b4c36785430b0e1b9437486e7182a077409082d705ea5c9c1908ba506a6408460d4ba58da61b3c2a185870dca1ba417a86d10daa1c9438e87230756304460d9021174a31c61a194170d09304637384e1053e598c89181e9190a16d46344ad385ae58a4082972b05ea1b940a783212e4a3a5441f89270dde1c1c43088590e8e1ef417e82fb06a62b4a607c1d50dce1ba4b944ad38e3a1c941d582af03e61b443678ad3181a54a431c4c0d8dce1b943364ad38b6231da493c6e70da21b3c392871d0dca1ba43698927181e302c59981210246150c1908b7105ae1bbc97782fd05f607ccb11835329320eac27096631da22b4a41fce952c520414b95814f2e4a1b9c392871d0dca1ba4205853d0242048c190972718e2303c6058b3316e21bbc16b883f084a4bbc17d83530756598c608952715a520fe60696230b8e183c17e8749107d31c637386e518e25c7cb688c76ae3f31c437386e50b56338cb68c45d0ce93a5638e85bf0b421b9c372853d1d2a19d4b959629025e5c9463b8c3d19a200b4067843b26ab5b440334e95ac520414b9581232e4e1b940a783210e3a16fc29e85c309a6060c2d0812f2e4a10a4b8f97330ab61f9c3a98e9518ee30f401680cf00cd3a5637386d10e4a1c74372866d1d2a0eac881829f29313a5637386d10d9e1b949aa82a71d295caeb1497252e5658a4b9785252eaa119c0a28cb4a81b1b94a068a770a962912b97d6292eae5cbcba897532c525c942da8145198232ec23497558dce1b9433a5751ac525d5cba896292e4a5cacbae86e7008607b40de81e91fce5d54bad575d8dce010c0f681bd03d21c9439190911fba09f2badd629025e10a42338145196a32ec65b85b5097a156c9bc97598fde205ababc14518dd5d56392872308c2449c848827caea3051463f572f8e3a170cb1497250dce1b94b9786752e555cbeb14972508d2)) (q (ReplayFast.packedGroup 6 0x36cc0b7816d1b8636dc1c792a728b60bfc19dc6b71b8d01760b2816702d605a46d48dc31b6e14dc29f8c4100ba5c4c6d7405d8a7a428c6d88dbb2c4e05146738dc1087604bc29b853f010a310402e8dc70556465c1bd833b23e61b8a02ec05d25a6001c8ff405d8996182403f829500ae3104208821504221fc43fb907b0ff236cc6d681f10eaa21a417a805d20fe435c09781432402019c6d58db90052059c0b581691b52370c6db808501f614fc29b838d1fee4a4c86c802680bb033c02e8dab0e7a03bc8a950d7ac4e36a40b38df3a2e236aa3c9c7931b8a2e4e1098dad236236d23c9d007085247c46dc846108d236ec6f9860907661e4c5c9500781c62ede5c88076972747c46dc80e300fe0a5402b860910d2132c1d982f5223636ac6da91b5028a36dc03b842908d2104446d8dbe972305146da44178c120ecc26584168c2718643094b8788b24f3a5b3cb671b1210dc7c14b67885610c46cd49ad935a26ee5c995610aae15444dd4ab78a9e15546054a9f97062f541aa8bb6953b2a745b3835f17212a761ac835716b5268e4d18a9f15560d7c56249a3953a2aa41aa8ab6931325f4afd89a292fb25f44c44b5d96ba2e1a7d3cfa717052d965b2835f171d33a61a68ce895c325a45704eb386a21ca2724c94513ba041c4e84e0b9c1639242488dbe9c1712542458dbc9c0b0ecc9424e03a18a34966928cbc9c031b9c8994df58032109a6edcc870ce231426b8d0850455359e06390d698971b941938c4a9ab31b94a4f4d55808e04626a8c04b0dce1ba46a84d53809e04626a8c3bb2e8d35369508d298dca0c9c62b4d258ce2315a688c67119bd343e36886cf2e1d343661c86711841342e96e92db04fd33ce3728327185933be3728321198133b66758ecf1df208446bb4ceb99d608641098d2c99d73a8410f8d4099d3401c0be834097bb066c2df4ba792b6298c08389fc96a72d4c5d38cef042e33aa5d3c2190442376a5a9cdeb278a33ca4bfd5e32c1125f64be897e92874db49c68d24928351fc500493fab1e07a2496c1cf27d924161ab835916b123ee080815e90c7218c482892d11f6218c482892d1a5524ee07296609273149421689a6926f177c5ee493586b22d4a488cb77174e0d545e7490590c6087410f82131a7d23ee10b8d2691e3038c475c04500e5233e07180769157005c01284049137142ca59488988ae17e243fc089010e02141a486e10aed21f634a83f72ca5044e32e81128af32cc40d4420da66e5172089c113122107be1f891cc835b02ec05b8089010a58ca089c93503de02e405b801f0036004c043801d0c7621fc9b8885f10821c8439b8579233e06b4089831b117506b6285852d07e20832089c0b9016e18ec009801d003621fc05d88410e6e15e40438721126a467c1bb80af035a022435880852286217c08988a310fa226cb55831f040e23c403788891ace342c3958d0090ff23ec37b80b9016e022400d8087010a18ec43f87130e321c8418d87a5233e22ea43fc6f70c7621fc35f871890ff23ec05780b905a221fa44dc089010a380c7058df5120a381243fc8fb126a004c00d8113114621f449c801d0c7621fc0f393070e422102444c2190442388a43fc013015e01c4041808704ee222443f8937119d21f605b80af035a021c700887d113606344554889810e020c13b88eb111124e620f81ee926f09341258e10926b18ec937891092630d2c759492f8d26464a46cc34b11750b2616c959a83df07bc05c80af1222236449a82c905a24c1a164c93111b202bc05c82c9043e0884009801d03ce24bc1848eb4926b1c84ad7492f817202bc009801d125d24c605b80bb015e02e498d88d9002600741bc88bb2e5624be164892e91b318ec9d388bb016e02ec05780b90c764e9c98d8013010e0074042972f28361b6c994838d11b224be0f3892d8432088410f8e9e91b3020c0098087003a09dc46c81ec92331b9c48bc697200524469778d52921b41ecb43490b8d2a4bb41f6965291f3021c04282df200d23c605c80af0c760b449d3933091b3020c043869711b123ae0418087119b33b44668ce9049233ba466c24b049a34aa0f7d2ef03de233246cc34d04f923364668d52919f020c0438db11b5a09246d948cd817602e405b80af0c764c6c2bc93270c765a5c9cd820c8af302ec05b8089010a1be4b4b963283df07bc31d8d530df602bc009957900dd0836106863d126a15ec496420d926e15ec49741ef841a15e405c80b70c7607bc4668941128624349d3837712320d5c05c8013003a081c0f68d43042634ba466c1ef041a15e4b1e863b0c0e190c05c80b7003a24ec49f890b274e0ddc48b8357040e350a0f7c20d0af258f405c8013010e007404282df200e07bc46786070c86233447582071a4d233e009801d010e021416f900703de49fc05c80af127223b446781e1040e0b249c78d26841b15e4b1e88d9041a181c4a088f111f123ee39b95ae91f3022404386890e3e56ba478c0b901761ac2106c0b901761ac405c801d041a0224043863b1aa2180c4a095770d11236636d80b9016e021c042941b069222ea440c0bb0172022404393148af315e431d92e911b222da2bcc8810112021c042863b11e234446aa8d590ace15e2478c881017202dc043808511e223e4a0d86e10db6150a47cc089060e35c2478c63b1102) (q (ReplayFast.packedGroup 6 0x36a42b381570f02202423c5109852a371c09284d522115d4e0b8805d060e36da19dd26319ce16a425f96ab067636ccba98dc508b236e4b3291930e9a1d5441088130b1621ac2b184891fa15d4e26b86b32ea50cee26b833b1b7247249c7433ba4c6339c02a84bf2d565994bb687511b6e464c35b94150676371a8c9c4290b525aac0b7816b02e236a46d58db7010a464cb32875510265d8426b92c71b66107cbb65193825e464abb6c4d70d6e45a46e3576b80aa16a425f96ab105a202c435976109123f442b180acaa270b84a89951caed3130414b907eaea3015c6d8807f0e9a20b46da8df39b6e05a46f9473d8e9a1fbc3a7842923aa11742318db71b7636e414983b32ea236c40dc873d01de5da414f8dc7099618242085769aea236c48ea8db70e9a1e7c09291dd048e434c115945aaecf057c6d4575185325d423a1c5ad02d636ec25e87431b821a74b9947438b5a05ac6dd83b3097a10a4b55812508221fd440e86b31b8a3704b99858b0d4a1cac2b1907d0e8636dc03f8da91b625d9619e8162aec713b424497571fa15d86b5584e31b7a382c25d84ecaebb137c092829f2966004c08991271b895d5e2b1858aa00f11a48035099853e426286dc20f042e36b47f38dc4a1970ecc265842d0c0210443fc875500625d1c6d590cb1b5e5b7c8da8db2a1970ecc265842d0c0210443fc875520f601648658db301a2086c6d690db061236dcb5c805d282a36c2865c42d00625d1c8658daaae8f033c09b8066adbf0c2c67380eb024a31046d782111b6a36b4962839d227309bc1358fcf028606ba83ed6ab00b20c2c8f88dab1b7205ac215907c9a170a441164bb78c022edc6d7829b28820b44166834f1a161a5c33683191b692ede300860924f6371a5c9c0e5176d04965c98dbf024a12fc0c18dc2824b5d1c5c98dbf2d565d740ba8dab024a36bc02b8165052644ac3c481831b8616b4b6f9139032d5b7e05880bd06fa0dfc1688db2a273060c89c8dc2ad57034c06b96aaa31b10ac8c64b93824a36bcb6f8ce72eae3714bb08b931b655d86bab8dc5024a5d7e10b8daeaebb01f40bd8da8aeaf5b7c673846901622edab6fd6df2e8f06046db56dfae8e37140928daf02ca02f4149817b030605d46d48dc31b5601f406796df2eba36ccbaf97610f065d5abb0c1251b5e015c0b292d1105a36f426684c91b8e36ec22e83c1279d5d7e1be91caaebb0494badc2151b5d5d5e0cb85ab1b815d4e7e98dc6aea309748ee5747824a08646d7574389361402ba0c0d501a25aae6d5830b19cd049605880bd2d5604949538205002e2e465c8806ead5702c405e812f2dbe339c0378017254e0812092c0bd19ce049442796aa824b5d046e28ce700aa059405880bd0c02187431186211b8e36ec265818102f605d46db8da91b560a5c03e80cf24021d8c6dc9085024a0814b5c81b31b6208ac12382bd278b0b346d94125816e310410093c5061e04949458dacae83339c05e821f2e1f36b46da830920a944e605880bd025e5b7c673806f002e36d4b8791391b5d5c3e6e096df19ce0c2c6d5817b1b5204bc058806f008636b4149970f04263712b99d68b0b1e5c4e40e87f4ae1f04dc673812f27fe36e403b846108d236ec6df80d70e855b7e6e0813702ea36aab63c25d05995abe95396b8ad57082c9e28dacacc3087c6d68db5061242bab1ec0e7226d506625d9371876a11da98ac4bd101e41ec9bc433b8d0236c2185d315067637140708db5029a44a46d6821d1b664e041ce830b28320c9a7e0c45f2d8e3f0298dc6b31b7d4c566d7833b1b8a4c546e393711b664c6c8089633842636b29b8c33b23e54c566d7931526e236cab04c6b91b7d4c5614f80e126620b4219dc33b1b8e4c546da94611b6557ee0b495bb862236da98ed31d1b7d566e0758dbf097a12fcac7d1b11b7555e6097812ca7e301149f85577808636b410790071b6555862308bb6a9db11843119283084d53960098089015e044c6de8dc500e611a46df846125da36eaa59c0e30185527e0b482891059516e6d4832902bd505603f828f20fd4426143828d1b6644246d853c5842236d41848daea5174364945538f8d723712976d2ed01ae0edc02c84bb01024e3c6d991fb121a201483f81671b5212ec23c939b8ac6523a9c7d1f12562035c25d8dc1231e243440751fb85060a14143828b1b6236bcb6f8dc69faf070c0dd834d0d2609fa0e2c1c3037609dc6df84bd00b2091c6e28fd71b56035c9c7834f04fe1c7c0e28d71871a36d20e2c1c31b6201fc0e281b3004236dc1a083a923f60a3c0af87631ae236a29c7c1c303765abc13b538d9b5a08746d95315a62a36bc9b8cdb52252083c6d653158676371c154861d040e005c98a433b8d360cea9b6c6b71b7d0cee0708141067636fc99bc46900ed0cee6e380e102ea0cec6d9909b00264ca406090c326630e746da5329a20644146d793278f2636c298ec6b91b653f5e6da931d053e03847eb531d8d66371a98dc14d1b694c567f48db4a5db10cc6e051fb82d205b46d58da9061247ea953c3091b694a4e2658414a50b116c47551ff9fce47ce35a8dc4a36b085c10782151b8a36b467386b71fce36fa8d8c53d1b85464ea0a8db4a2e3059cb418da8a1af01746da50a3843636b21c7d07b08290bfe673843b1b81017602e8dab22a6050c07d90d71b52) (ReplayFast.packedGroup 6 0x447c6dd87431b8a07146d786070616085c6d9430ba23e36ec10e8dc70e863714089830b1b56049420b829f23aa0b446df80c31b7a0df4b5584bd086a13841db8dc3082205ac2d687f520f61e24407819709da04bc9589171808a01ba0e2d11f1b7608746e387431b8a044c09282a917b6457c06184d51b7e071435c93c4a2bf1d0c6e2912781c6039498e511f8e86371410e8dc72eba36cc88f80e52c11447e10e8dc72eba36cc26f87431b8a044c0928b9381860aa4baf421d8e86371410e86010c0636ec5c9931a9f8301cc9418df4972703947e0421d8e86371410e8daf2c662e4c6df821d1b5e03948ff8db30c664c9a83ecdb31b5a18ce14c96c6843b18cc459821d1b76132c3a18dc5172636fc7e28db9085e0ecc20887f900b20c2c6d592dd1b620a4488f95fb0ed65d046d992db20f9447e3a18dc5288250ec9c64633843a1d0c6e2869b02260184319911f008606ec01385d5281d447e34d8743043a18ccb57907ca1b70a2c83f507d8e8637145c98dbf1f8a36b410e8dbb099636e421783b308221fc484280e51b624e340db829b203b0b341238d0a843b08742688dbf17271d0c80e421d8e8637140898061172636cc10b821d1b5e36b402181bb004e0ee41e296be97271d0c6e28113024a038c99447438e8636fc2348b928e870c2c6d5874302d6370c29e8dbb25da45c46de4743861636ac09290db1b66038ca72907d23aa1d0c6e38dc309b24ca283ec30b1b5636f4976911f1b751d0e86d8db3061636aca72812523aa371c3a18461224e0f04a7695771b5d1d0e25f858721b636cc8f88db922be138c1858dab1b7610ac1d9840f0fea20742c787430d3a1a9483e85bd1241475626d829f2965447e86d8db301c6558286dc061024a310486d8dbb1b6a11840a2911f025a01d405a8539060600647fd50dba1b636e402284671b6a46d60a28074a2bf0c2c6d585b51b81436e1d9842b097a47ecb558db500b20c2c6d58061024a0514096909705ea36dc20787f520f61f4c83f920900fa516a84cc4bd0856457a80ec6b31b89401e95394409b53479c6e14bb9805e5d1c6d5821b01ce36ca0abc157061250ea5c8c5cd0bf92e1e6d88169282918866e28b8701ca339c3108db309aa5d6c059861d0d612e1e6e286211b66135409287931b5e085486d8ce68f270aa430e93508e7b0ee45c346219b8a135462080eb053e188439e85011b6a03ac8e5839f0d320b3239ec61d1b5e401c673842908c637046dc80311b6a51846d597470e7a18b61088dac8c4313547e9461fa66236aa23cc16b25a1105e0759098862741548514157a36a36ba055c067000b00140fd406182ae01846e382a91b5e0054059829f1b6608545c88ce680c3105c0ab80fb1b5201f407f80fd0156310423c8db305320a6c6d88daf0c4201843c98ce704323714189861f1b750c4e6d7805709961d8cb5580cf1b7e5b7c6d540618c42055c23c8db3053636bc02b80fb1b520a746db82991b620cac07e8349082e01f405583130ec618b46dd86090f2636d467380cf00c236ac0a189968c5b055c23c8db3053636bc02b841701f636a403e80ab0c420c4c3b196ab1b7e0a746db82991b620cac07e83490182008c213853d08ba370c6e2872b0c0a2ee2310c0fb1b52055c23c8db3053a36dc14c8db106560a6c6d781b9015642141184479a36a36bc23c8ce7004203f407f8c41044237146da830904121884b6b447982ae02cc00a8b90882f055c06080fb1b52006c0b3816d1b5636dc18592c7054e339cbad8db282af006c09284790186105c6db81571b5e18b46e391b51b6636d4183838d2ba918b600d81571b5e11e480e8dc501fe03f462086130d6111e623c84171b6e055c6d796ab0c5a36fc6e391b51b6644268ea8db488f3105c6db84791b6a3e26183805c88f312e405a84171b6e055c6d7805701f636a403e80ab0ed6202423c8dc7236a36cc6b882d088f312e426f84e109b636ec6e184791b79105e0ab8daf00ae03ec6d4807d015605b420b862d1f1212e426f84e109b61dac6dd8dc31b7a202423cc567076e11e27c4c41702ae36bc07f80fd003631047c486131b8a40760928217043236cca598ce69f131ac420b4781842a339a316c01b024a0314b5580c309aa36fa20bc0fb1b52055c6d7801b024a371c20b80c52d56030c6df84d109a6133c6dd8dc31b7a159c96a97130b21105e6e380fb1b5205b40ab8daf00ae01f4055862d062644ac83f881d20f6047c3c08dbb082e4b4c6dc84292cb20bfa3c0c0fb1b5205b4011801b024a14f46e18dc10e5616447c485630ace36fc6de91cf09de3f42316c6fd01fe03f4620972486271334265958e82af4a9c0ab42878c5218b437140ab81560a1cadd82e318820a5c1478dc71b6219fcb06428781560a0c0abc021040902ae6d7828d1b624074011801b002a0a546e38021188219fc0558dc30a7e51ea055cdaf051a36c414a8dc70d0236f41498db7203a0cf46d48329050e36cc00d8313258e36ac8848dbf015602a407785ad0ace055c9f28780a03b36bc1438db3024a006c1418313052636dc061828d1b620a546e380211882407433f82c72c0a0dc2189cdaf051a36c41498db7052a371c141812518825d841bd82e30cfe0c4c42b5761852a371c26d8dbd09be36ec1db84e11b860a346d882931b6e02ac0778329067a))))) (q (q (q (ReplayFast.packedGroup 6 0x37042da81c519ce1134a17821d018a015402e81f5083e2dac490806083eb2dec459806183ea20b202ec01f024a039c6d580eb1b7e002c6dd8dc10a7a370c10e80c5038a339c02a8601067636f40fb8478801708743f7801f024a039c6d580eb1b7e03140e28ce700c210dc25e92d32d0e371c6de86811b620a34005816b00ba36a2115c21d0fde007c09280eb1b7e02cc0e28ce71882401c30093610a7236ecacd90f4843b370400f81c519ce049410e8daf200e1bf43a680e71b5603ac6df80c5015e0184620844d026e2ee4b32830a843b205c3a6801f024a039c6d580eb1b7e03140e28ce7043208446e28dad1b6a370422681370b6a5d1cb32855b005236e428e94250bea36c489d828d1b7612f40058f891be504966d9821d00c2049411592a7025908ae0918db3003e02cc0e2831319cd055e2678632803f007c0ab821d9b5e07143c04157803e08741548dc726da08741548dc7003e0714673822b043636b41108dc51b6a11742318dbb1b8236e48658156845708741548dc7003e47cc00f8c41045636ec31191cf078a08c4a1d957f060236d2118c1c52146339a115c1c519ce08ac10e82a91b8e007c10d8dad02ae36d2115c21d0552371c00f81ff038a339c10d8dad1b6a4a346dc90cb1b81087600f81c519ce086cb87401f9b6608746e2822b003e36bc3119006803f0bfc6df8db3024a0eb400f84c10976371c6de829f2b59007e24e83ad06ca36c4146807f038a339c6da82ff1b7e5aac6d9801f00aa049483f879126b60bd41188dc7053e445c06188bb071a5cba118cdb3003e0d946d8828d05fe36fcb5581c519ce015424e807f20fe1e449ad87690f4e1dac3eb81b9071e0a74355823106be36da24ecdb51b6646746f943ad86ca36c40dc828d038a339c6da82ff1b7e5aac6d9822b00aa030425c84dd09be370c6e39753071f01fc3b487a720390d960e28ce7042241f217fcdb3024a08746e2822b09a20d946d782ff220a36c40dc845d0a0a18846e392bb003e0b2cb498247071e1e3c8428d0a871f0b2c0e28ce704224d6c6d682f504d636d4a50832086cb0a6c311935085ff08746e2822b09a2117462084350c42371c09291051b620a4495d8489003e06e4166829d075a36dc24e84a71b7a36e426383b508ee201440387910f4e209c9ad823106be1aaa115c01f043a37146dd822b071e18846e382ff06ca140431684890996071467383ad093a129c6de8db9086211dc88384108c5b0edc1d98dbd0c6636e21b2c4631b720ecc0e28ce708c636e40188dc10852132c20887f90eaa0d9221ac5011f66141217fc435043a37141c7822b1b76071467382ff1b7a18cc6dc84311b7608746e2822b071e0bfc6de86331b720ecc3108dc70996007c0e28ce700aa104483d91090c5a0b446db8dab0532033c5c3463388c65d0a316c38f038a339c0928c4104220b2c6d691391b690bfe6dd821d071e18846e384cb003e0edc17f84110fe2421416882cb0532091c6d881b91a150bfe0e282fe871f08ac092838f220a36c21c7cdbb003e07146738dbf071e36f487b87f703e25aac3168daf051a4d6c43782f521ad18b6114838f045608746e2812528121e4c3464435a17e36ba1c7cdbb1b7e12f40e28ce7086e5aac115801f00aa10d43168db105a236d414e8db71be60e3ca0a462d824a441221ac22b024a02248818daf1b7610d46e3861f853e030a21ac4bd038a339c21b96ab003e01540308125052a08446d68db5073a0e346d58db702d218cc6d89751282a41ec3c8841110d2001c17a957900cd1076b5c90af04fd08ae06082cd097203040e28ce700aa01840928247083a0b44130826f1b6236b403f81b7042236bc6da8fd9071a36ac6db80cf02d24a9c1478769216a1e9c7eb822b2ecd107606082d1075b31041cf8db4803f10d46d78601043a371400f91171b8e18246dd83ad24c610746df92bb1f9247d4165441d843a371400f91171b8e10d46d786091b7618041d692631b7a0714673841d1b72472406082d0883b138c26380310886382c9b985dd0cdd0eb621a8daf043a371400f91171b8e0a54092845d1b7e0eb4882853d1b62370c03f841c875b137426b8dc31b7a020420e401f886a36bc300821d1b8a0714673801f235a0b346e380c105060a7414c86091b7647246dc8031075a19bc9319180875b08746e281c519ce10a422e8dbf1b825aac260975106cb5d1c30f401f886a36bc10e8dc5058a1d0c6df801f06ca36ec1d68db100fe0a348d8841d88b236e46e08429038a339c8c9976a875b049420e910486cb087421a8daf058a1d0c6df82471b8a071467384bd176e0d946d8825d0c590d966e196ab038a339c02a807f051a06e46b88db702e21e8200fc21d086a36bc16286011b8a0714673866f003e36ec3048dc7042236b412e8fd309b6460200fc21d0c0210d46d787431b7e0494931801f09ba0d9426f8dc686cb370c6de84bb01025aac1be81c519ce015414a8d711b6e1cac0b88769075a07e41b2401f803e030a3a1c6011b8a04943108dc70c1236ec268912508ba007e00f8426886b1804803427b853e09ea10ec1c519ce0874b308dae861736e46d690af03760c3c945421d838a086467341c5838a18048af821d061636ca10ed15f043a371c3a18dc50226049421a8dbf09aa2e4a21ac743271d07163a18dc5224e) (ReplayFast.packedGroup 6 0x1544a7d9191145940763d2834f2a8227ba51ac34f146a1e9628994cb0ae6161c1a7834d0f4a40749e2887328ea2174a7c8b3323225544856501d8f4a0d344f6947529f227d48c889f10aa241f23d2d4cb0f4a0d34a6a8583203a120450e54d58a26532c2b9858729aa4ecc16c93e510e2410417781050a46494452f54d5869a532c3d293e709022e7aa65c34d23ed52de1aa832ea96b0d5c1aa8a16a85f0d34a0a942f2969139e34e84e6a96b1c8482694c2a90f5bb454154758b0227e2a2ed45d28b550be1a6942ea8c3299c2c08a78a8bb0d5c511545b9462160451a54518a9e58faa17c51323ee48faa14c3572729485690a8ba89f1f3e3c81c542586aa0b7481054158b26488a826c6bf20995026928812301e63812147c293051e3b62a01d3af2481488e8fb9222a05740ac9d953e586ae21b29e2cb0116224ecc5a451e5ad9a057a54fcb310b2647942e04a9d953a2a7a08dc11b23ca16f29daca450f8a294a9d7c10d021e009a7bdc1671ef5428e0c690a29f13059c7c4489b8dd2226a23ec47d2d954e3e32b9716a71b01fcb8051c382f2470a967c215259d4dce2459418a33b03ac8ce53718e72532a8f9c73723e5463625e918ca3ab02248ea51af81d646ba9b6c13d2d5922362eb888c83830704b645351818e5b3a858c13d21614cee39a9476a3671a3c8d94dc980f6372299ac50b2df54cce0bd8162a663037cba2423d85ca08f2995c42b28054ca6170951ca64f1a1434584df28a14c7606d920ea637115c8b9531381b6027281bc04d206d3dee06481909ef30a6c9614e0582220454027922a9b23052c49d4d3d849634f26c1c04b0776128c2014b67899e5d0a1c9c08502f613ca1c4c389072510be2178e04904f209c5b3843b086610b46c34827904e360c223843f1b21360e7bc844d1b05209e4138f7a9ea74ebc7a953038e6a16ea85dc2a70415428eb0c90bb2145441e883904ca5db1f0417c52db8bba19b296ac699067e52d4aa552d38d3a452a968c7af04b54b0614a81faa577199c99552b9821e0fcc29852b3a5ba0d020c4c1891ffd4ac610081cca4b75174160925b10e94abe27196bca54f1bc4951c69d290e4e62941d2af0e0d49962e5923ca3ff1a747d751fb883e1bf42858542a3eb0b0488751f38dee49928f7c6992441476e2e384f6a3af048c8e3d13924813e3e85d9618904f209c7c74fed8cce3fb28b1d4f722c546c633193a6a35b5b6c28085baa33b13542825193829a01da6c9c2bd1b25457e3458685054a1ac28a5d3170d751f5e34e87d68f4301fc3d05139a2a216fa0d7c0e7035d449eb8f91d6a24b03ccaeb511f8486073288bc1dd29aa4bea884ced906563baa417d475105d441e28592410a5a013c2018023077e0ee42a18183027e04b48f7934aa1eb40b417c4a87952e2a1c86dc3592729435e0fc8eda97231a3c5c850cb806e0f5cb60808ea17f07844189041124e178a85ac5c50d8a4c4c34350af893a1b7491f507d86ae40e443688650b4e41f2851c555207140761ab86eb203a1cc443688770b6241f63f09618a03b161c2d3922302a232e2803c31b25c93f5e09991749f6704cc8b34f8982625922789c10714613c3e16c95d89d63143424097110a613aae2e6849d0d2a2e4423cd33f0092099423c4e838c3a4e7a73ed33b02524aca705c4c726e137ce05991da9b8f00840129565245e10126e2c7392699370e26485ab081e5d642ad40a78fe21d3c20780a700cd370639085be9b7f0d541af8bc29b7b133c2434dbb898a16ac2c5439581e20e526dcc4c5254536de93185392e4936d61a6823b278652da6d9c693295536c606d8daf808e02726d6c2bf04b536ae345827f09b64da2118d42d0461348634893b49a3f009412282a52825347668e8d1f1a4208447414d1f8436083c68f4d1d9cfe347410a8e7c9b53010c03a4d938ca61a74a1494429ae31a4c11d834d04fd339e07d94c49883197497e82c1219d2fb61fc853097cf4c0c2f24bb98e425cf25dbc6eb14e12e4eacf86bc970f008c00c811096f7297408389f6938f271cb9849b381121364960498b9316092c1268eb9092a3afa4c5c98b049e3c3c24a8f1293173aac24a8eb0931313d425b497d86960ea2490c9b11366151c4dc486f97b61a1a434cda11b4a1cac6bf482796ce110c6c948078d3214023ebc63d0b8e4cca3e7c0eb1fc11e9e1288793a2960bb23c0c6970bf91b6636c921a8ed31a6cb3d474386b2550a319c6932e3609e434d93348c5b086c22a46218d2608ec345458fa67e0f94253c0270bb6090c24ec481236d11e604d80df0a0d0f1625a83ad81be026a1c7c6df0dae0c521b2c4bf02e220b219dc0f502c10c4e06a90da861725f44c4835906be262a17fc0d7238d08c65f68be6843b1ac426d868a838b037412f92bc824b11ec030c691240901760598204803f06ec945400b803e0714673812501ce36ac00581371b81002e02e8daf00160bfc10e801f024a039c6d580c5038a339c02a82111b5a36d41838db702d20a4c416807f1b624ae4118837d00c10bfe00f959b024908c602e8daf038a339c1088dad024a08ae12e82ca83eb16b42c7406180ba36bc00582f5043a1f3c00f812501ce36ac19483671b6e05a4b3b405da54e002e092800b1b5e401c37e822a8017007c09280e71b56002c6dd853d1b8605ac0758dbf097e)) (q (ReplayFast.packedGroup 6 0xd3c3908e5e9cb32f741b0834f0f4a054c19694250e4239642c38e5f82562dea72cce5913fe251c2a789f49cb340ac90a432d9b9e0cb26f8c01b02210cb63d2832d0fb3299c2be8a70865b04543d2834f02a651649378bdd06c20d5c72c93c5065a1f646f88e6e8fb3397c2a6939516410cb61b08721069e355c2c38bdd06ae0cb4399c2c121910cb63ed87d90f923eac39987310d361b1c1968e7584525c6a738d3110fb53966390915b1cb20d5c9ca895a9cb31c848ad926d022a355ca2c926f1cb239be1ab8e65a72a298a72fd395166d39662c3863b1be227f495389fa9be30d5c39081070592061c09b85c3266e0c1c6804bdd8f4a0d345ee8dcf2a51355e2dd8d570b7d37b61e09263279e5c6a6e7c6bf28b136de99a81109aaf51648d18bd09a33008c00c811897bb048ca12812302a60d345ee4cf181ca01ba5eec94b143e153c5144655824604421b0cbdd0e420d3c1a687a506c241349208105147628646788a330afe28bc8c89523145a195451b4cf19476442c51e4bdd869e27ba5e8c5bf02863e3a5e7c57d14652226357920490db1174444481d869a1e94a9443618f4a0d3c584427584323b920a9c86d0246054a133d2412a51054e436872102a6170c1a687a5069e099c0a1945884d701442fa913a84cf1c841b985c3030e16ec2c382671432280c1068a2a84cf061c133826b06aa51c4b398a8484d7099c50b93e51429099e5028267029249041359047147509ae5e8857d179d099e6e88f4684c737448904153869a1e944368bb902c6054c738886d02460d343d2886d1772058c0a9826304e2373c1358e5f006a04bc2d0834f048e0dcc73a82671cb205a48c44267828621b2131c86d024621b41a687a51772058c0a98e6f1ce2098c0a28d1884c7086c10a8e5f1cca098c82a82a92e3650ea0a9c86d0e42054c2df826702863c94390886d02a616fc0a18141069e472c135829b17c5099e436834d069e099c091837284cf21b439081530b7e16843d2834f04ea59f41338361028605047ad828902da35d402a80d11ec601f42b384c501590d867bb8f731e3605bc2b384c50b1620749c68ff31afd09d6436872102a616fc13a81431e8d09d6436872102a616fc3d2834d069e09d4678812306c23d8c2b38dd114410d86390886d19e2054c2df812f0f4a091c0a08f5b1f7a0d846ba8f4f270a3d521b0c86d0e42054c3d287250a820d8436f8fd128ee36da1b0c72117ba5b6c7ad87210e4e0d82678c86d0e42054c0a185be86c341dc1e08fd128ee08d434386af239d09d60a18dec82a7054c13a8ded10da40742db82750e4248b40a7811f1aa909d62d0886d0b3616642db815306c233c409f800b04ea09c470e821b1c7133c609787a5069a0d3c078802d024614f445d83731aae033c67887870f0a1d443bd8067229e37446f88f71266210c47b64dd1a96a403c51e4d5780fa3a6c749816d1ba20154b3e826704ea09c499880df01860a0c74e8e891d023a2c74b83b5098606dc068906c99e3059c067819086c3475c436815306c203c41a6834f0f0a1dec091814506e633c46bf82672342355a8ebc5a110da16dc0a9812f251e059c0c880d5028a475a947c1451a4548b68fe93192121475e67882711ac9054e2db901d10da04bc2d087a5069a0d3c390824723ae054c0b39189006600ac1b0c13f028a34220a9c5b700fa04bc916900706e63a4c0b6813f1c1203c401981450a7a348c74d8055018e219c04684310eae1d6474b87791f7a054c74e94b5098628f41b08762a45b048c19051d7825e091c08f8e8f02ce46240148033023238ea80ec86d069a1c94390850b2482475c8e6810d02461afc09e853f11762e349d7903720962f8a807c35f14093e3e0ba8b7a9c7f045499a900c90db1e941a6834f10da280439089ed13de38fc4ff8f8f209a04527c7c9f72482407271fc7211f1d2deeb6d81a70b7d21b63d2834d069e50bca6a858716f60d4c1b98e3f10da48b45144e3fa9aa0d3c1a687a5285e2dec1b985871c7e4f948079241242a48b61839458a01f1c84a6a859b069e0d343928b7b2c1e069c2e18377053a02e41b98701245a04545c3850b0a5a4cd477393310dc609dc2f788549c7f1c84a6a859b069e0d343d28b7b2c1e069c2e18377055648b43938b090a1614b47de868896f70d343d28721069e50bc947900f0b86509408a94e52a520454584835716f638fc90a813124de35fc99bc0e5266d53967498e092a520d5c789500f869a1e94a6a859b0b0e1c941a7942f0e4e061c2db93fd01ce403ca948b092c320d5c3ec8f751e5e3eac35b8732a01f4cd48079240a9ab1c8439287272db616fca65c17527f950be538857d14ce509699a900d24814a3e4aa894b12be5094a2c86bf251d50964a6895d1f1f3e3c9f29409830e591a9e2c955251f15f44a9521594de15f45324b7baa521bac384885b2082429c90a93e50aca2dea818c9f7203b15f44fa4b09946615f45184a77ae5a25723d2c34d282a1e9251ad63716111e963d29461069e50bc3d28a8524820414a048a3d069a29e45008a2b142e429ca5a82d90dde410498785b1251d1e96a65942f069e1e9451d8513146a0d34a1785730b0e28a4928810506ae29dc4ff82d9284a40c450a812312b928d6a1796228f4b0d3c3d2945b0f4a0d3c1a68a1929fa28d43d2834f203a) (q (ReplayFast.packedGroup 6 0x174c7dd558984521a1aabcc69929553e362be8a429f0303f484b4e799f1a3e042b38e78a7230d349c8557787ca55b61fc84a6aa2308eca888620aac30fdc755555187fa4d64298458f8b1e0fe499f50dfac62437aaa0d541067a48faaa0c6910902127434485d32309547691986dd2a3954f64259574aa3b120424e96e30ae953f628c969b004d129e201923f02ba129aa7dd14d0dc553b61608b92a9d34334ac595748ed308a43b454e58d2a12da3e2cdb10222045407c87c4a9ab1a4c855823b0c421a2436f8ce9082d4fee07393faa96b0804ae8510381d6440aa58c4311e01521e1d983d6a61b041c9865477841e30a2a05c1f90c92502aa38d309059951ae3498686a8a7388c67e82111c21066637786cc832706640528192a89712f4207542f8ac6121aa12c56302a9249e4189041124e4bea1b0c2d706c1503e42582c10d85502634c8280a80f05ac0c853e58b8e55b29dacd210dba48ca9d9c21b1a954e4e2e3863d0bc14e4611d9237068a1b7c16f8185210648629c2c6e3067e5b9a988c6df0db61b8431a95912b654a9e342868b054a5b9a947c3ed2e1949ae33483f10e261c7c93552458dce54fca3d522d8dd257d42959036a43f17440dd85fa95df123c4234aa395462bba8f5c08528d5475e38e85baa3472fa466051a18e7216fa5f4c65317d144ee9209133880a100434a93909b9b125401b842b07664264ba583d881ff010c07f81bb00ba048c6d4462f80f602046e645698ad213641e346298976123c27690c10121189e2888530823b55fcb2840ff81fe06ec31386290c5e06ec021943b040e04740f680b9244e5afa847d3af0a6118a6314943b0246189a1edc52500760f6a837c03b0766599a314c0430c513e4638f85c29ecf1b8c28cc51b0a32009a3b3cf670d6e3c92317c04303da172cb5f4629837641ba313c04300de02cc42780ff037618a430e86272d7d18a63178fc10c5118beb5b804300de02cc42781bb211e07b2314c04300de02cc42780ff037618a4b5f45d58d32262207fc467008606ec0f685d501fe010c057806f0552048c82a40ff87c61754154905503762f6c31380431c024ce407f8b688bab010c70081bb0c5e175410380b903da17bcb03462f837650ec22d804303da17bca0745d58dfe44ec22d80431f2244cc31787670d321b742ea91eaa277010c0dd90c5015e03cc99c81eca26744ec0219132a2773e4422d93249d1719a474551398e6a51642c98bd0a243170c0bc85baa22f1734444915ea1eb188426d9218a1d701240f6492d855e24b2076c1a101d942ce34985db04721a1a855c34d047643aa847c6651f213f0623094ed0c4600947e080b3040d41b60439452a09b01f48474dd1816202fc282426384c6374451550478bb2176c9d7504586960d0202ec05d00e5410e0ec95aaa05716145205021808a101a80eca650b0a29622bcc14102a203840bb8578a01f0dccaa592669f1f01fc142907e9eef03ac2824f73a166089a7b1c4b3280e12ba7adc6410b8e4e4a74ec48100c11e96a9286dd2479099e11c85db0399054e3d2815304ce3a74a8d4f1ba8720fb43394e9d82a61e94390904d29cd3a6e87a83829d27171c88b4e599d263964ac48b329d2725cc4bb854512e939662a98549163529e6b1891ca8f670b04a7443618dde410a133ce5904ce0d843d981531d2619848858a789d2739641338361214e1eec43287b30aa254f23d9c7a51d261ecc74b91910af6160c5284e978af6290a749ce9302a61e9452281ef29cd3a4e0a98a731cb20d8416c826702a61e9432b94e70a16410c5db857f27693a2e1f691b29d1324d45cd4e5f8d8e4bf272cc7a502a654626abcee7004e176c9a54c118dda512a5ddc665272120767668f25041e3bd23dbc67328711ece3d2815329cd15962bf8a5286c31e941a6815329190cb61f68b9085933ef43424267820a054c3d2924129cd054e3d2815306c230441648267065a041492087b7177615942918a5c8acb0d5440e87c9065e0b743d9856504191ece39087b2997316ec2e185871cb12eee08292410a46299a57dc4db090d1ede39089ff150a1edc65c820d0aca29ba3dbc35505ba1ece0c385bf0b0e4082196c2c906c2099c16e8c11065a27fc17787b30f7a4914542432d85920d841338721065a19743db481d8e421f6c438838328124eca3dbc6ef06aa487c383818710b216fc7d5858727662802196c35505ba0bbc3d987bb20821ef443287db2155099e164834d0e420cb4608836104ce1edc40e8a2b248244e42c38359208a4f2c43890410cb6193c57d81ef29622c0a57dd02715f52c1e2cc85be8f6f2eec58387b7204e061c3d985bf1f56574a133c34d0f4a041413342c986c20cb41a681531822280c50b82c90b0e27ac6ab902b14290b2639085bf030e0b246abc1052482397a164c2c913d530461968d57142e355c1b08e8914020d5493782c122ee0e0460887dd0cc61f04a434e899aae0d345154d57869e1c8474485871aad3a26a2c86bf06c257ac7444d05888e10b46824e89869a0cb41b081530f4a397ca9489eb214e4104737c7db0e65397e2918a0a9cb3061c106432d82460cb25eeca670a962932196c153065a50945ee895f14ce153c54249419282299a5eec7a502a60d845ee832d284a396453b8e5f0b0e0d5c82288770fc2586409993c49cbf) (ReplayFast.packedGroup 6 0x52c47824f4d805a00ac0054d95819e065a5a9cf7d1b29250e9dc8d7685e3250c1788b529ae703ac8f04d6d9ea635b47a68d72a7b34f646b984331add4f6621d93d8aedf039403b53fdaede3d3a9d5c69927f935b69d5842b1ad95dbe6ba84311ea95db63cb8226aed7489cb28482b90561c1abb3c5830afe29a269acd3513b55d9650e857f14415d16ba28a2ea05740ac530576185be11f4773575f90fa4fa491e810d021e489abaec35f28d94bde043808325ed5d6e9f483f7206a07943135753810e020c13f5751a1223502169c66505a55d162bf8a32acdb1c9cb365743a12247c4140574193e615fc4fb55c190fa40d4ae09524ade70d4ca0b53bf8d2a4efcb79495792ae15444a7497592ea151c4bb573d8afe2642b99c6ef257e1c1ab98c1dd299151f638588650fc221843cd82bb219a0754113813128f95cb6b9690ccab6f0194adb572d8262089ab4ec3e92d39566e0328d74a61b1394acd52bfa61a216a789c5b32749267e95f8f13133d5cae0fc8b14ae5307740ec8a88accf599c5a4572589d22feaa67d4cf13e15c6e504857f14195bc6b788a50a37b031c8de52a38de24a8a69ec0c71a79371e00e8dc683eb12fc0fa4c0f8852303a8c7c0d7231d5c0e06b9702a45f56fc917532f8cca4cba8b1d2eb22c552d62eb94b4ad5705f4bb25511869a54428e1c0e9238556fe2e796aa8c5f01f431752d58a1e56fa6d5cdab0d0d441e37c9106866f0cdc96a5629810658a28dec03723795a8e0b796a2847b007411e52a38ca64a8a6e3c0171b8d36ee0b58dba872b04d41ca549f81aa527a17fc16b05fd07d60b581f4a81b1324b99458fa5d6163a607c44f181d21fe43f940ca42f1a4c90b518f897a463ab81c16b2e05582e347960aa82f5caca0b5557aa9a555ab8bca3712b206345394bbf9ea23d5c2158f60933b2efc2a7854b13392efe4cf8557177d57c621195f093630f4c1e889b09387152c2ab89c2ae27282c2be8a0c8a2b008c2118514aacf0afc86442d3a65e55acab3426d84da0b4ab7fc6452dfd5c462c28950a17b1ce485e570f8a26164ca66570d8e72068c98c49839306151c2aa8980ae0307bc8c894fe94eb298c2c08a74ade315ec5295647ac8e298aab9c9f50b0a27caab8c1a3029d378e079814e8aef05f4841457582b615dc2ba86e11bc515de0ad8576a6231b549884b71adae29824c1c9830a9e2dc29d8cc190a9e273a55bd6cf276253e24e2cab713892f2eab9957097432f2c1aa8ba0addb008c28ac5152bad5b8e533858514b55b7e5188585145d5366a6c8a0aadaf161452a4597833a165ab67ca090b06283ab65ca0b0b0a2822997c6fd265d571eae38a72accb599413c43698e060da2b1fd63f24a15b2634c96fca48b172c37e850b266a47341f49244ad8f4fe49e056bf8b965a6a21ecf55087a35d2b5bca6b0afe2952b3ac1150015056628c81590aed168e2d19674ad5f155c2a589bcad5b414c31856ab87ce5c3204bc097096551d6a3a89f48b830fa42e0569b87ee5c32ac7c5112b1d5a4e2f7811cacef02cc0608502ac1b0fa444d82e10b83172c1fe960c8b2f165c2e0567382520442b35c6e70b9a5812b33cb0106ae2c42437d2dd10dd4ace39092b2accb530413e566187fa5946773934a9d1f35d471d81311d1d59266d496590bfd591e2c28a56a2c749448b1922a938b27142a389bcac875bec088563f8a1a5c42b1bc0b1016a167ab19c6e90a1a1b8ab0cd6fb004d583e0208530ac1b1ba42888b68a38b0c541b7c36f238958260a9827ea27b5bec89e5607ab8214bc29683e5275d57062878511275e0fe4299558fa75e14ba04ac4b30ae2025428c558b84f243ac13e49738a9e152c4b955078dba14e4b214b3d8a1a2cf2a69c4f32b1e030a30fc4e10c3d4a06a4794c4a32b164ca69497d86ce25f28b1c3e1275d40ae2be8a6a97b3429494090c896db0804b214b3d8dd2458a590c34d2cd50da65f48368963b1454ae04369967a0da452389f12a4e2762565cb1b0afa2c72521c57d159528fea6b8a40925b28fc5214633ab1640ac5ec4369967a2db452382fb164221843a3892d06d2465452443698d2656cc39c90030c660da28cac23b25121a4c1a59679125e1a6c35686af232a52248cd847f055e411496a97288c6708ec1a596790c661a6ca448faf055e0d4c85583ab26270124989492d90c21d1c42d88310d3a517c496948886d308ec1a586d50da20d0487a921906d21ac259ed60717d52c8617d8a07149a2c843278a46964328b485688650fc221643de8fab06b252749f183810d362c845d2820f16792c86590874315152c86b3c8b20a61b4104a839240a117153c98642fb85f6292a197c35f1f56422c8198587065e0544a1142fb97d2286c5038a4d06be0b743778b6d10b21ef417d5607ab922c929b5c2c12b9d42d611490b49f1b3e345204b6d8e0e42b43778b6c9b7f1ab435780c2926b24d45af89351b7e2e22744c6ad26d6135c90249359d120d5449a8b6cabf709f47fb90ea9f373e6ca2155d98d225bf2ae9c2af27d95746288852eab775bc47024a3f8afe28faad9ca450b0628fa8efc0b323bd56b605a80bf034d56ae3298ec4ab3f5434912559b963e160c58c55918cea2fa466f558f834a170a4d2c3d51349562e2c28a3ea9af16045224103820615d2a40c1dd0b8e0b5ca6b94809f77)))) (q (q (ReplayFast.packedGroup 6 0x1c0c40e830b06422e44a1c868f07da054cba18f8b0b9a270c1b996410b9a2e44347881d1386098a081c4811a4218848af84e1017e040a4e1c34d047636aa185c81d0d1e50e45c892ef0dce1c0c71383731386054c75983211f163b1c23383f52c822d8c48882390a9e4ce408f830a9d8f0c8471383732aca405c49a82e90ce65df402296409d6720740a98b910d1e50e42e692ef0e0631941f48b630472009c1f88eb29d3308e485991810d5a121a4e1cb91103a389ca1c85cd0dce1c0c4e18ec70a263a64ab2901705d2554a74cc81d02a61c0c4e18b910d1e50e42e692ef0dce31941f48b6304723a640134ec79722207471385cd0d1e054c6d582290cba1c2c42d87c92e893ace37385cd1d33490474c95f49c4f485c5f1c04b1ae1270ea1c8b9108ce0c847c58be2903b2e4434794390b9a1b9c713881d1d660f9c1fd84811a4218644e18513254d270e2e692ef0dce552c4e18f669d672e44a1c8e270cca3acc7c582cb0e060c849c388eb2baa5b8c7634eb39c4e50e47c5881d05961c0c19086650d1e2e442e692ef07d24e1cb2c9251275e270c1a896fd282a1cea52dd24528292076713943905963e2c38183210cca2e442e692ef0dce296c93283e707f64e1c47595d5103a3b1c75989349e3b1bf4a3d4ec79d8e3bac1078f1c903b50e47c5870306420b2c40e4eb38dfa270ca3d4a5b9c4e50e41658f8b0e060c843328b91270e23ac02280b526ce296c39d94c3246a1a3c3738eb317220fa4a1c85cd25de1b9caa589c30a22184a52dd4391c4e2e443328f8b0e060c84165865d0b9a4e1c47580b526ce48d430c869b1f8a0114b2c868f25de1b9c52d81a10b7a161c1de8c61254e49145ee4a5b8e06389ca1c8f8b17220b2c19086650cba1c2c4308747270e23ac05a9367246a1a6cbd38a5b2ab6276a4e1c2e513855eb64fa89dd2a5a282abd5c1d51749389e71387b6af535c6c8139740ae8b5d14b8d4e27a8721c0c1908f8b1c4d3d8e2408d2122be19fc26a8f628f6f1c0c3db57a7a6422764aba8a2c9397151c4e5537b8c363f4491a4b57a91e4dea49acb571269270ea1c8f8b223d26be4e18be10a9e26ba713d4391722119c70ac2cb270d34067138d0104223852b20d6411d8d4f9e9f38a1caf4b59ec91a824501824d9abcec2391b555b1627784b6a79b489c7b352f9810e020c05780b925f13fa60228fe92d89351e75193cd1a8d56e6160979c84a7094cadc954284ab0af412a57a399d20582bd0c71f0bf95e7e1f393be982b194c60a426d809209b2b10c5552c412ff62a7899293732ff45f9854913715e7615e8ac2af3729bc2bf8a58af3313cc2e14f1b9e362e42bcbc68f04123e2c90f5795a1fe52cabc9c58313b55e4615e9282af1f13c4259577984765de2bc6c3fb0bf9529615594a4ae4b1394b92578b84722d8abc1d217008e35c2ba2d7651f425d12b22c5c524515296a5296450ae52dfe270915e96cb27742be89de920b2dfc4828b64a15f08a40a890aeac7f5434b1f5779868e05f419d41cd8b9a0734bbc53b58d364ed21bcc34106f205f61a0817d068d5b8eb7197832dbd2e2e9318fc70d0926964d389a513552d8605f93fc834f44840d385c28cef176c33b4b5596aa0d7c1ac8b8a96ab2d541ab8b608cef453433b80870d111086210915ea95b164ca7e4d1f818252b25e9c5d91a3e5dfa5bfcbb317a60d545bf467f816602d43584677a29a19fc33b80b91ff14bb6379872f25da21ca8bcc2412efd2d8e8bc827896af2d742a5891192222d8c1ab835916ad5e2634891b71f061a12bc3c58112a5273632d89ccaf0b1cd438b578386b25b2abc0c8330d92178a969c6f125a52206440811c9ff317643448ff90d615dfe23f91b69397153c4e54b85970a1c1a605cfc710852fee60583cf17f52fc61e883d317e15dd62cc85bcae0f11fc8c056178b3a488a9f0d0ff1eed4f7e9f08426a7b74f6cbba5327a64e4f7c223844d1e694f7e6b1843f1abd4c9eb838d649d4f0d7c4af4c058dfa30148924d998ace36626c6cd8d1d4e1144222844b1b0d3df62e6868f264d2d4eb0b8f7d27be2d4abbec5d31639256e0fc895a963b589458e8026a6df498c9b79234a7fb4d9c8af4e419c82390c2188e46a75b4eb46834f878ba6226a6cfccf7041e33e26c6cea71b1a111c21f8d9e9b1b36342268f86a7c302fc8324f9780461012753cea71f2e11042218da29f2f366c2248f969287250c7b253d98d2212d29d1d3d927453e2eb5c8e832cf53d667c58d40939b19444e64607a7c24ff2302cd47085a3512301c6030c0a181c7ac46039dde180c77d577b9ec23d4424a8deeaef32e446f49180a7b74f6c6a484471e014f6e226843f1a894ece4a7895d12a21394a1b53a39eaa4f6c6ba4f8b9dde10dc779421d843a1a1a7c1c2a504891a26343868901124532753cf8b1f06113c6c44d399d4e4e8c69c82151d813a9e77293b31d4d3b5669c8ed5086e3b4ab83d7071e795dd6bba8d4aaeef3b2421b8ecaaeeb3c0c2218f089adb17d46b65069819241a2bb9cea11bba093476c4f4b888e10ec7a54f059e0a35242198d469e0b10ec2268f04a96352c46a54f079a963c1c21b8f08a3c33c8478f84311ab53d4e7a991e0aee3076469854b19e0610c478353b9816602f40d450efa1de06a28f0cd491a8a10ac6a34f539ea6110c21b8efe9ea7) (q (ReplayFast.packedGroup 6 0x43242b986b702a254c45d48e750661445e86895c913da280437583570e8b1d144e846578d3a3aca197d0d12b92195c4ce974113d62804856835910b2219419787e113da550c31689d0a1a31264ae489eea11f2e9416b95cf202f083c80c4f7d8a6648ac08297a893b73b444ed49b5ae22254a4b9c9732bbd26ae4da89bd079e26aa4d2c9b113493de68f4926323293b364ee858513b53b1e7688b649d67190c8ed4dab8bb6447a5fcd2ef1ef902de00a80b696ef1a3c5bb4a0f8bae283a5f8c5d922f1165e39c859697c71764bbf450f8a1e570a36cc6d924d50256057809482b31a4c6d540b7816e05623e2c0470f892f2e98f94fc978b5504a8e4b778182445a08dc0f502350cde042833696e30374b144b27ab764942284c3cd0a11259608285328c5b08ec90b8e272f06005400c92550c5a1b7cbd19236893312644b2462d8c4243d424344998932148431695c916e125f63778b76903b0c5c4be462d893253e4ab985218dd2302224ccbf12b9228045f884990cba3aca24ccbf10932207432e90ad10b620c499183cd17f112663168bf109321974a908be289332f2c5e2865d05ea42b442d883103b2510c99185a110c21e6c3d58499164e148415e955b2ab255f486882270d4621ac8ae935a9d67548440e4e998d8e3a644254bf183322fc453f4e99a08254d25fdd3f905e52fc60cc89e316e21974856885b208227ecb5b81d52a3d2dc60cc8b7097c31a74990462d8cba18b45f889e917c242fc5004be190b62f825f8c62d03322d3c5c197ab15c92f863838ed119b90f561ea83d117c118b65948bf1215a216c41881990c5a56649914bf9a4565d025f8c199103a278a594c199165112660ec87ab09320af412d4be3ab922f16547858515192ca65b8899dab9255ca4b2c9652b9253e24b2c19929fd236e46d840e903b57244e8462da15a216c8208a1129ba27ea2e0cbf117f513ee6448c9d042230f2076c4fb00da03b21e4cb712b925d02168d71f079106660cc830b0f6e259416885cb0f024be437385cb18ca0fa44ce8e990b810b465f187b712ca1a5c5dd85cb0f020c2cb8581990cba1c0c168862d26f6048c19389af135a0b249b392350d3618746308faf0b0e0d4caff462d8d2e2eec3818123282a26b2168c96502a619743db85cb12ca1e0418582d117c62ca434b8dab04522fe45e290232ec90b463db85cb12ca1e0434b8bbb202e207408b96590e060c2c1938be30cba3acc157963105a2039c3164eb38a26054c34b828124b25a7a5f1c7b70b9625943c086971776066437f86e705be2f8c8e9496583321edc4b285cb25de58345c8499da5d614345b449658e06207418587b70d1e0c9c5c88bbb2cb20b2c32e8eb312ca26744d782bf0dd61b346ad844d0c653ace1858703103a1edc347832717222eecb2c82cb2872066437f85cb0cba1b9c9c386230c3a3eec16f93492dbe55cc9e2947d16c918a606686288b2b16542419224922f4bbc5ff8b908f6f245c3db4ba993fa2ea45134ea58a16423a751c1230ff90b26ad685990b7a135416447b7a98620749778b910f6e0fd40cc83e31dce50e423185cd0d1e0c2c373934927fa56b4bba4d479d46351c6994e8f8232053a5ffc12914a70ff41f4976a922f245c0cc4a0f85c24ac248bc7fd103b048c0cc47fda4824cd4b39430b83324bbc5c885cd06160fa4b3041fd83fa0872316ce8f27650c2ea618b910332207434786e720061c0c0cc868f0dce1ce45c894391b8a0c2c33290170ffa18b2185c6e70e72173497787030ce60fd41f1830b1dce1c04ab1481d8b9a0ff497783e92ca11ff659891e5153d18b62e6868f0ce65594bd286ad0d5e4d9c122868a8be31da4b7b430b88c616ea0ccc1992d9606642f8830b0c5a1ce432e86ef0e0e216c82086e72f5a0d3c92f45f18c5a1974377870710b641042f882d706161b9c2c29535122e276a316c199298517c6ab981998be25b3c377819907e248ac2f8865d0e0e216c82094f90c5a1bbc383885b208254b469a462d8f021b7495641998be25b3c0cc85f10c5a3b1c529462d8cba1bbc383885b20823de42f895012ecd06662f896cf0cba1c2c43087fd03321a5c185834f0e06529c1fe8b632d720f342f884fd0c5a56cc2748455286e086c10a8ea48c5b18b432e870b10b61f240cc869706160d3c38194a707fa2d8c2f8822904762e7cb7b8bfe8c5b17c4b6785f12b661c0c0cc8f790d2e529c32e870b10b621843fe9041079a1bbca6484e50c5a1b322b2d2d10f7106662f88eb31d8e17c47598565055e19740cc8a0f0dde1c1c42d90412a5a3b320ccc81d15e64c340cc4eb38cba17c47598f798be253e22b2c5f10cba53e475985651d9b2784763c5512b6515962f884fd0e060af40ea8eb51d7e0c8c2d795b309ca11342b28d2b02964942759c70b10b64104759979313c13acea9696ce9ae71bf44584bf79d9a35d410d8f248be307bc2f84b198d2e0a022f8c5f1061642f49b884d30a02490408796cd015e02cc0759009034649841d2834b06f517c60f7830b0e724c2c381832306161ce43738b1925c243fc6b991ad0b8606941cd8f7900ee1ca42f88cec96330c2c39c870306462c64a1c8f8b270d17c62f891cc9633596403b934701c259b41d745658aca2fda40ecb2b0aa22c62185c703103a0c2c75981530dce48ec39d91009d67) (ReplayFast.packedGroup 6 0x12ec245886a92c70af4160896295770b0415e8abaa55b0b044eb42538576094a944d3fb0b7943ee06090fa92b7256c4a4526580ee4cdc07096bc835f06bc05e90c2a4c3085c6b2525fad72510413b4f97802a3e5a917c07701ca5a22915d5f3291548a62198d62a25f135435847b7a7d21eda270c4e1225d489632e8faea42f250434e8ba6851b015c14651fb80e24ffcb0751e58cc61c521e2c3c509f9476e8b18c650a59474e356967a851b06e414687a0a35b4b74b0e8340a3372f5c01381e5245d46560948026a2fb1a5c0f283fd294d458e34b85d103c617f2632c6dd18ca14427c9d26922c6143400b8b719fee2dc272ad69d2b1d1cb608a8e551f263c2c4a0872d174d45e6240960aa2bb1becbc2511f8d2a17347b14be18c8e2f8288bd5310b4a4e62733ce672c4543462e6821ca16b1204b4f508f97fe48aa843d75f033140fe1fb93be9e230934788502f8d363f862e68d209f6b06ec4374fa187ce0fec7734ec7983a19b47624e7585962fa433a8ec49ccf546c93495029c9b07740ec8a8a96672ccc4f04e4183ba0764548496183b207744b04dab9c824eb26b8cb8725a90f9638f8727075d0f2e2e9842308fe0f941e5482f905e4e4a66ec1291aad2ff698b9574978b0b7cb374ba3a10e4e4a1eac3d52b512dc696b8b628a0f5d9cb7843ad8902141c99f9789002e0eb2599c58113b92b166df929895835d2ca434aaba12244c42eac0e5096d0fbe04c83ef0ba92aa6a09802694570d9ca234a19808a10124f9c0c92315272e5bf868492eb11fc01345d988fe0f7c2ec95829243272caae48938a26408a447c69108f6135425748898b1e40da3ded4132532090c013455592ea153c2aa8b328e8b19d466f458f804a51e22bac70328a22482253d62117fa2e8a1c1c1e909310cbe0ae810f075a163a0e9c50d25d61ba41a58691232248cc91f8fcb012e05747f080df0b1d02563278094816f4b54286925517da129a04ac095016e074c197809513e62e940e7838309df0d3411d93ed1ae22f8c04180992a96555c68f8b7087073b44377870710ca1f8442c87bd1112275a197c6ef0e0e21943f088591f5627bc50095cf293a4f8c15f869b13fa59e44e841d3816e074c4f542dd85aa073c19741d3812a3b444f98a0513a6285c449823b215a1ed45f18865039e1f8423e40b7816e0b740e980950dde1c1c43287e110b21ef442d87c9174a073c4f9869104c60e0c2778153297913be8478a2a87071bbc38388591f5628f450c85752d29074e16e80b7048e074c42d838283a7074c1c1d0ad142d074e43287e103a50d5675896452045074e3e4904106aa02541318a03142e223c1c1838127963ebc8be90a501aa0ae40b586a303a61e821aac09514090b7605b8247012a3374383885b10b221943e48fab0f7a1f844f589ef13da3e84a5b83552ce20b7481783830702015c0dc828d01aa1e8450086a3293902de04a89f3016e1c1c42c88651f561ef43f084ef1da2268c4e987451113423c4f44745958a2aac56085758ba63b1a277c095016e27bc04a82630e8911f66b8832f0132552a05bc6eb0dde2aa466e40978a1a55dc28340958c9e0252030c5d30d2214c42ba848108fa2224030849d0472009c05b8dbf09de025a04ad5c9012a2802554ced115511cc61a787391f6a14b22f0d0412e6115d604c83ef267d14c624086212a221b745e241ad847659bc87a92892335025604a8dab2b92546204ac9f3215a21647d5885b10621bac2408095035a143491290230b0e17143988c6106a61a6c59092291d6106b66d590ad10b64104a6c973128e902566d589f3035a120434890ad10c21d1c29885d300c21274811869b0a1a3184a6c85871cce288c35d834b0aea090c27180951b7d14c64f984811b561a4485688591f56216c41886eb1ec61b742e285d90bb648cc2c3873106a639342f083cd1d624f64298834b008e21fa726d0ad10b23eac9cc8a749b5727cc3488dab20061b4439c834f1f6a408c29090ad10b64104b899731206136ae4f98dab0ba6393473a4f7d8a1a408a73ac9f31cea3b1c7be4e4d8e721a441a58dc52dfa1b4c72690239a4248cc34d96029efb2754a9389ec9d8f42b442d87c91cce5bdc34d8229253136ae4f98dab0e721a441a58dc52dfa1b447b18e4d9d8e40c26d5ce750bba39347688daa9c9b27f472689ec9ceb274ca9389ea9b57274c4e8941117492ca611d96790d5e0de24f9c64f13e62c9e0a88a2f839e1ed24f9ca010c9e05440e790ad10b620c42f383cd20821ed47be957293cb0b946d5415182a20664a7f8b29033205444f289f32d6e048c2c98b2693e749040828151033227ccb5b91e90b2654348fd96fe93e705440cc8361142127960cc815113f5276e16f832e8c5b0d845bc457382a60d42284c2292b9905460a885092b922cba284c99d02a2197485688591f56216c41886eb093228bc4f989db0c5a1a4c50e85730a1217824edc9db13e50cbeb37903f27d90546197815105be19742bf899d1cea3b44811934f05be18b44ef89e50dfe174cb1950238cba3b442bf83cd0c5a48ac4ef4e758cba2804ba090ad0a1a216c4189231269e17844fe85c50dfe58ca0a8d5c902a12ea62e98b688ae7408c1ab90b482a3445c868865d13da55ccba08a010a1a42b41ab885b10c221949e58faf0f921d1c3f085870d36))) (q (ReplayFast.packedGroup 6 0x73cb5d8a74831b3aac2e6849d047249241fd851882bb057452f8ddf2b8d05760ae962312160634ae3490b82ba588c32e94c329ce1b9c34a890b0b9651846c682bd166651bcbb093489bbf530ca7385cd16713636a6194e72a661a6c240920494bf0574b11818dab9251d20aec18d274e0574a3094e728b60b04ae38653298651d40ee89c7144614c41d6c1e905963b120c6c6e5031a530c1d6871122010eb61d6903b16660af40ae95c703b20b2c0f48eb4875b539ca61853129865184abc945b02ba571c5118ed528e90576a73818d29861a54a30902928b6242c1d695bf14be29d49ca835328ba51d416f83431b1a05748cd8b3294bf1a5437d86e52382172c7d0956e875b1b940c694c30d2a1ca4a30902928b61bec331871114ea4e541a9945d05be4794a23418da8ea297c0c68a751b1a0eb216dc1d505760b6a6c6c1d50576530c24486491bbe571c6c682db9096213442987ab20821e643f0825b2a6a0bcc1139543219a0b6c098816922fe16049c54ddf9b2651826c6d4c329ce40bcaba43ad831a516c1a7834b28ea288c16c8b3314ea530ca7395350f7220d4a21911f2b8d06360c6945b069e0d2ca3a946114462ccc1d695c72362588c32e81d526010eb65118b332986539c0f09527214a588c3dc93a7106a18ec99185e3079a17141d6418d831a297e0a98b32831b091c1be872128ea0d4452f95c703d257240c696232b5e1604a3a95c92c46075415d824706fa1bfc85f87970fb6584c1c081f306a6511c18d811528d20b2c708418d848e0df40c6835094bf091c1be835105be1c94a7385cb26910636a3a81d505be091c52f947506fa1c9439094e72692172cae381e92b922994803915b03565e1c51f8553031a3a02673d4cf14812c86b189664866f0d3cb37823b164254445f1834509b63f4c19b4c5d869e1a4c11d8b212a22136c62dc67f1fa659922b2c2bd2a5a07542b24c59819e41aa605d353012a29da5aecb5d012a2a7257fc67f00ed2b8e0709192926324c42a14a2b98163632498c51722a5213e30e82a9109d218e2b696a4903b56c404747d196220afc549472d8dda4f94a5c43a1802e40121b3c07f23490c2e7828f0683a7159cb51415b82b6173438086e705be5314371817b26923ea20adc81d0cba0d2c93f824305be056c8d6974d298a40ec33681e909320d9c6448ecf22020c5c1d0948f0a2648cc0e985870a7a0c2c39643678e022074ba681e909321a4481d815b0cda24c41a591010912197493f824305be46b41b3832906fa0bd45158317073e0e844318efd1dd23a1c90487d10eb24f5c6ef91190436353a431c65d10c6083c79848638cba0bd4149886306c605a41078e8c90c707a432e87d10eb2083c43181d71d1a44649f78dea9263207432e834b24fe090c16f815b235a0904498974d298a0d9c38e8c9d24e2083c27d9795195d20760ad974d207620743738c1d0cda2b460f484b319112076a62948f05be056c673812312625d3481d93490a2617348a68c1d0cda07a4b7d8e0514ee504470f44b395fe2b8a0add2810ba61bfc93f824105be24c4ba694c506ce40ecb19815d02b612cc240868127ea120c2b780c325e61b8c0f4871d02a2207453b811518a231648218ae28967144ca62815b0dfe0b7c2e9963324fe0904498974d06ce0d2c81d857125e61b8c391871d03d24814b828dbf103a04549e483ab038a448c259815114ee314462d8c5d00162b8c2478ad0a793045439180e72cba484c07084b302a229dc6288c550436308240ec19f103949c6878927095c74f245714aff83ba2bfaa39c7032f3e066281ec6f7207951462e6811ca8271a6c91252b3ad7259ea0d6c5cd28de1b9c1a685310476486431097072aae552c60d9237035a33a45948fa91751479638b903d2565389e37b91e493871a5c2e6823b1722270c24e8e2685f31bcc17c95f720654ffe8e6852f07d24f7c89253fb83f254b415d9714a7c7198c93753cb8c920af40fc97152a594bee85f953c9dab07744e34e99af223a64ac04d378cba5e42419c1dd2ab21eb480f88332a6a1b2497d4abf85822afa699ced51a6e11342198d32957f0af455f4b9b964a42945cd519f869a08ec8cf4f4dac9a2c2a5bec1e503c6009a5bac31f0df60c9a4c3cf4d00cd260e4c3898316ea15245be53c5ac6a04b29d9d54b06913b763718ff702025a626c0cd812766088410c8edca767357410b8d42a75b125496dc42b25b54e3e37185ed0ec14b6e3ad87e920f60ecc84c83d90c024b6a9a7c0f321b240da99cc71f096d4c7eb948b1303aa2afa98bc4672cb146861078d5c95ab2b540ea8b349ec7020c04484b297b314d47fd4b539b1a473c5a94ba397464e6259cc69102063d8a4e3c2c117b1223e1f685cd29221a548af888f246926ee32f970892f71a54a3945558e72455a253c97b168e152459c430ba34215548d089bb1306248498b89c50cba42b442c8fab0a26271c2539301039e492418549c78dce46844dd89830cba248485688591f56218441c87010a260b7c9a492f30b8a5cdc4e353178cba4e3ca9084a72e9a25a24ddd1a10aaa26ec97fc1cf0dde4bfa4ddc2f5012a27144dd832d0931261e4c18986a343164c8d0530d8a6e14fc7fb530b8a7614d47fb52e184ba07a27eac4951faa4262437c0cb1f1d07f696e81fd10dd4b46afa92a0a563) (q (ReplayFast.packedGroup 6 0x3504244848f092a038c7788eed1db6011435c8ef908ce21b2412c6a10cf63bcc25f9033104a35040718edb050a3b64746880f20f61a04b438ef09d1b40cc33d8ef3018a13b424786811de120960b5867b1de612fc81980c5016a3a04407882509da122424784951de23bb4bab93669d0300ac8198751200d1a8633d8ef3097e40cc06286a11de2247e1db848f09da203440184768d433bec8028edb01c6039c02c891f200a3b6c0738e8502d619ec77984bf2066031405a86a10d4a3f547768e81101e2094276858d0912158c9b34e81a06637ae83d9292923f35040158e8500f619ec779903305fe1d34803440f910a3bbc77b840f1de203646a0867b1de63bdc6f5891f1dd937ae958880d10064dca48fcef1076e036c742816b01ba3b6c02c867b1de612fc81980c5123e3b64a008f8e923f012c06e80d9270e09940f585f52c15103e06d8e8502d6037476d80590cf63bcc25f80c5081e1d447c786b71d19103e06d8e8502d6037476d80590cf63bcc25f80c50d6e3bec3408ed91f1e247c83d840e923f036c74280d91a8240cc0039006881f40cc33d8ef3097e103a442c8851dee3a0448f8ef11bd635040718edb05160a14746ce8d1df537ae19e8edb01ce247c77880a90cf63bcc25f9033018a37ac3a687551042204cbb14deb9d0a00ac8199006923f19ec77984bf2066247c407880d0ea2200c3ac8deb1db6037407380e31bba3a146a0802b200f5d1c77a4deb8cf63bcc647828905160a147758efb1db2401c6ee848f27ae3a840de909f1dda1cf402892cf1a8203848268deb1d09427ea0e85630ace5aac731504d816a02bc1dc845b004e109c7fe86252be9401e15780d912fe3bec33d8ef30e7a4dcc776491fa06619ec77980c509da123c2458ddd1dda037476d828b123d3a0603588859bba037476d833d8cf63bcc35b86b91df63be430d867e80d701ec33d8ef31dee12fc06280b5016602bc0358e8501c258f46a08edb00aa01b477883c1110a41341b28e63067a3baa48fc6b91df61cf477c433d81f635040158edb206619ec77980c5015e4b3c9c3891f26a21d3c3ac8e810d6e0cf248fc0fb191e04bcb1387010a723bd481b81351c492216819867b1de6031440584ed0d6e4b3c19ec4951df61cf4776406d9a8200ac02a8edb00f619ec77984bf20660314059848f0c5213b4123824b10164e1c76c904d06ca4adc731833d1dd501ae77b816b00f619ec77984bf20660314035882d015a202c2b184ed0912123c803406b830e40cc33d80af191e01546a080e3123e1184036806b1dea16f444281332dd610642a085391c4a3fdc8ca90b0923f16f448f50338cf63bcc77a844d087e10cc2258d411dda3bbc77c80e30e7a3b6c817c6b71df5401e7e88ef0a00b19ec35b8ef29c3f1adc76d486d87761a042018ed90bea4a1c750467b818a03ac06f80e51bba3504015867b1df6387c43680671f36587a436c67b1df603946a0886d1f363bd27d7c1eb1db13e6e223845108763bb477c873d1ddd3cc629e8eee90db19ec77d80e501be37740758edb10da1d3c3ac8d410d0234f476c4f079ace3bf61258e8d8d023b62436cef122263bbc778874f0eb219ec77d80e51a82037c6ee80eb1db64b3c39e886d1dd9387e0728d4101d23a146efc1371de919ee33d8ef490db0af4901467b9bbe3bb40758edb051603946a0805501be3774015807b01d23a1406284472e8e1d3433d8ef7099a05ac416467b818a03ac07280df1bba03a47428ddf1dda350401584472e8e4e1c3a987890e9e1d643a8813700aa3b6c05a80b3191e387c7318167237a34f4047808d031e0e549b18ef11db21224123837f1c4a132c2b492b71dd6013477783390d0619ec0f583c110da3fec2fc4e1f8e9e1d643a68ddf1dda03ac76d80e51a82015406f8ddd005601ec0748e85018a387ca4f8eeb01f63a042488e87ad063bc2740c09104964b2c76c4e1f816202cc05784cb098e3bbc778935d0ada13c4b1b4ddf81d63b6c14580e51a82015406f8ddd005601ec0748e85018a323c6ef8eef09963bd421d97470e9a1fbca4f882d1dd605ac0b38ef71cc64e1c07d80e501d202bc70f91e70e020c34986928a9c3f03ec057853f0a6e103c1d890369bd7518c7124ddf8a7a03946a080e91d0a3bd409b80eb1db60a2c02a80df1bba01ec0628ef70b5613340b5906a9b1b523c7314c63a43e55aa599c78301a216d40cbc2c1032d29d663187288a131eac284868694bf18f497d4a3f8dea0d6434e953694470af40ec8f9a8b630d5c8a545af8b6216cc2d790c68b6350dc2d8910e92171becaf74743a2c62f5c33495648e5f078c0f293cc82bb057434d94612986539c34e8e9d14e905760ae890b2b8e0254b11946129ce5364a6186910e5e288c2988b33298e516ca4e88770fc251840ae874329b11cbe379835f0e5d242e0ae94d928c21bcca7394c30dce1a544858a3f2c461cdc9a68a2306be297c397c72f10e21f24b7b90af213d297ea61902f29cd28fea6194e7205e530ca30815d29b2297c1af8a23147e539c9db858729763aac2e6849d04860fec5e54a5f82ba5364a3086f32986539c51f90330e5e161c9da4a3f82ba5364439885d2de9242ea30815d29b2530ca73945b06b2242cb1184811fc2223c34d8a3f0cb63eba485d45b02ba5364a3a946106b2530c34a9081272a) (ReplayFast.packedGroup 6 0x40cc062807b00d613b4406880b10221d643c497030322023c0978001006a00ac17f8ea11a82404476d82b3012501ae33d8ef3092a3bb4035867b1de602d4244848f26ce3bc2036c0031dee065405a80b10166484c0738ddd1db601b4712819f0efa06cc123824b01da3b64731816f0392091407891648367067c3ad80b1016602d49098ddd01c23504015806b0cf63bcc06291e315de02447768ef109124d9a0cfc06d1c4a02c405980b5242637740708d4120661d449a880a9826a3bd2036c0b1016602d49098ddd01c2350401580e7032a1b6c37090330cf63bcc0578c8f01ee01b405481bf206e0ec44bf81ed03ce17742fa82471dda12548f196c107b102a607080e7270d01b607380e1009a4e1a035c5630cf63bcc0018ef7081e067c74280e701c207ac6ee80031dee08bc054806b00da3bbc0d98ef0845f031433d8ef300063bdc25f81eb1bba067c74280e11a82039c76d858b0056208c3ac82bd0119067e33d8ef300063bdc25f8195018a02c42d6822f033e3baa142c4952b6a45ea117c0031dee19ec77981eb1bba08bcb81837f1db6038c6a091551de908be0018ef702d619ec77985ad00f612fc81980c50f061e2c41088130b1a13b4395848f1df63bc4340828f00d620b402c8eee83d719ec77980031dee12fc0ca80c50162037406d8edb1d0a16b40b5819f1dd60dfcb8187831042162a0cfc0fd02d60c34096858b025e20a43c5819081db065436f86db0dc202cc64782470496067a001c67b1de603b4776800303d63504b9f874d0fde463479841eb9e6203b477680d91bba00dc33d8ef3092a46343f887591f1d000e09780ed1dda065433d8ef30a7a3bbc25e80fd23723bd418694051dd6000c6ee40ed8cf63bcc07684bd1e61067e9c28ed881db3bd4076819503d635040cf8137026a3a1418691511c4907ae06c8ddd008a065436d86e1206619ec77980af061a03f429e95d71dde04f4712803324163bc41dd954b20b1067e0768195206619ec7798d41033e3a142da830d01fa14f48f38eef009e4dfc3f3855b0a3a04620cfc195061a03f48dc819f2ba903b605a80b3015e03b474280e12586350476d8195259e4e1c0df928c81db3bac0c381eb1a82038c02283a51dea07ac6a080e31db60dfc14481690006377403d8195206619ec77980b1015e16d4076812f0266389429e90651dde3b9c02c83b111b503b603d9069122a244c076888283d705a40018ddd00f60654819867b1de6031402a802b1dea16d409b97470e9a1d4c4168789051e3dec731833f23ed000e819867b1de6031406c80dd01b6350476d8e8506fe05a477a81eb00060a120f5c5b5026e4234ba34195a06619ec77980c505623bd40ca8d4103d6377406e80db1db63a142da8137067a0ae411797471dd61d4c1bf81692da90cf664784c1097a12ec77d8eef1de214d429d9356845f07ac6ee822f1dda012c77a81951a82036c742867b1de616d406e8edb056240cc0628c8f05725d1c3aa86b70d72204c77d8ef909da461424483bd0c250ae61178eed032a350415880af191e00b40178e251d4214fc29b934e850b04dc02a8169293e2cca117cef5032a35040f58ddd01b63a1409b80dd1db60cf443741eb9dea0ac433d8ef303d63bb411794051e6108be0f58eed045e02bc05a82b101660ae474292c31db606546a090330cf63bcc9a88d670e9a092c3f18ed90d6e3bec34093731de107ae11780af016a0ac405982b91d0a4b0c76d81951a8240cc1428d67048e093c1258ea11db201440f585f510490e2e25d8ef0850b02bc05a82b101660ae474292c3032a350477a8c8f026a3894079853f0a6e436481b9386845f02bc05a82b101660ae474292c31db619ec779902f09120ac433d8ef3091e3bc424a8eed0776218c73196e10ad202bc05a80b305723a149618edb032a35048198c8f0d0219f433c8ed9050a092c1c5822f0f461d449679351270e04bc8f680b1015e013c07993c48717323c194832b1dd60e2ca5242b9832a35040158ef5056240cc33d8ef30b6a5d1c09b874f0ea61d643c48f7b1cc60ae47768efd0912123c44242b9832a350477a802b20665d1c3a787590cf645ec7794195832a3bbc29e82b0832b03646ee807b01c23a140718edb1dea0ac433d8ef3018a02bc6478e8d1dda01147ea8489091e3bc41dd85692dc2218c2b18e6302ce06540aa80ef0a7e53ea0cac4bd00b216d4838877922561e0c15c81949fab19ec77984bd01c23a1477a9033231e203c406907b0eb245b47c7c0d91bba3bf6062808e9d1b038474280d91bba19ec7798495262a463a740ce63110b5b94778486f81b235047779033018a00c4033874d0cf63bcc436c7ef23190ac633d8ef31dee103c15848258cf63bcc350c6b91df1103e2d48ef4856319ec7798ef720662214777840f1bba209474280e101ce350476d802b03663bc403682b10c5106ce0708d4101ce3b6c350867b1de612fc81980c5036613b440687591dfa211a0d9c0e71db603846a0807b00b219ec77984bf2066031405a80b1015e323c24484950d0219f47768ed907764d9c14281b30f4642143a8876326a24e1c0b7812f00a2398c07d93c48367092c1428059045a4a1c0d9800f1d425a64a00886f02de03ec73148258d4201ec02c867b1de612fc81980c502d6209417f907f0ec6202c740908509da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d343f7968b1dee5a0c01b400380063bcc0038eef1dea3f146a0843b00063bcc7e28d4126623774027803926a21d4c3f381470a3a43ca0a3cef50362168401c855a8007001c7778ef5007200042198003101e1d441de8ef1028e37749a890c51a81051e2518dae8007001c77781f5028e3bd421984bd09c6013c0d885a10072000c6a080d3073613b46ee848926a2597c203875308e21f9c2fa81510abd051e77a8433097a00041dd94a31de20ef4407840f1a8223ac0a383df1d0a483c132918e881f06c42d080d30736099427643bd9dea10cc48641f59dde3bd421984bd0362168400081f50776143c778920f1bba033448f41f58a5614747778ef5086612f427181b10b4200e42ad881710361fbc40796871de20e8c2c981f4874751142de41f589b25a949b484891bba03342764007809e00040038d4108b604f4038400781e606c40038ef308ae51646a9852b074654940fa43a388ae13440008500800f001c6ee80f3009e06c40cb8489091e3bc404484d71bd23f441d18efb0d663be422c91c91aa6296c8b743a389c6000439e8ef90d723b6c14f80c30b2e43a20cbc0391dea11349a8875510261d4c3c480c70362168427684bf098212ec77b8efb1de24fd40448f071cc63b6c7bd81971d09001e77a8039000236bc99884a309123bcc77884bb07463504069844d0736203c40687511006019c00384768747013c000845b00e50e6e9988ef3000236bc77a81b10b42034c226833e845f128c77884bb0852116c22c8d411df2034c19f880b105a0a0c11795e28717111c77a43659f8a350219fc48909460e2c276402b818e00e49a8802b0ea63bdc3c49406867b3b6469e8eda86733bcc6a0844d1de900de73180370362168401c8447061a46fc8de935109123bcc7788753099e1e247bd8e850b6e45443808d3b16623f442a1430da6a2031c8dd42ff89964de215cc0f31aa90ace14180c28563350401c935112fe33b48338ddc84cb123c6ee402b81ae00e401593510e9e1d4c3ac8789011e4a947bd84891d0109860008489092a36bc6ee422fa16e33b20fac67517d23be20d8c15d045e3bd40d88ef3000207d421f844b089a3bb477c8d410a5604f48fd41f59dea06c4779822f04c23bbc29e8ef70b5200e44d4813d1a823bd40d88ef3089a034c1308eef045e147401c853d1dee16a44d4855b0276048c40b881b0fce2c7c7428b6b10421e1c3a9816b03ea46a48408d9484c33bd40d88ef300020ac477a81b11de610cc117851d007226a42ad813d0fce4dfc6a0422f836208bc1308eef232210a477a8ef30a3a00e40008daf1bba099477684671a824dfc3f3855b056316d42d48e851dee05e409d81a884cb463401b84951581098622c91cc845f10a477a81b11de6147401c80011df2044c11791911b5e37741308419275e09943f3875326a2350422d91cc84cb00e4647855b0aba16a40a8930b1ded098609e8470845f06c48e683f1045e55a442f8c1d1df108be11791cc83935cfc24583b5273a1d3a0d8d1cd036200040e484cf0a0507260e484651a8210a40d8800126363bbc77a851d1de2098477b84d30a0509861db80391b8601ac7428db11bb907aebac855c839313f40d8c00103623bbc268953a8363473477a80390952126c6ee8ef1015204f47df40a99a8201ae21d83b709864ea49a840398072350477a81351c4a04bc71f403981523bcc0358e85036216dc77b8ef5025e3efc77681eb08d2117c77c8eef2d161fc439f9079256a389401c8ea081f3045408880f90a5906c60358feb1d0906568fe93ab03b502a60ca812f223206540358e850392389484e80471b623504054812f000205d48d581b10e6206a2054c19500d63a140008c8f04c202a47124261825e36c484e84ad299508be000917083db0a7c26d9136839302a46a0419fa5e222220cac1951dda00040979171033e35020d7c2470c51067e77a81352dd238920cac12f00020654214844300ee35020cacddd092a0f34271806b1d0a06540cf81af0172469c0e490c2835f01ac74281971a82015424a80cd00f604bc64791a71dd607b412391e30ebe1d64409886b0b4206bc1d1839b0fe605943b1828f04c21ca20f6c12f00d63a148d38eeb032e350402a8495019a01ec00081ed101a202c40182cd050620b41b2816d1dee4dcc7438e6283db21ac2d090ee83933bac042808701125cbc7318ed909620cac47f419f832a350476d8ddd033e12543ad8805108e1adc1258efb1db21a04a0c8ef0833f35041e6812f20f64e1c0548e25009a067c8c68eef0a724dda0cfc0f31c4906566ee8195008601047508e25033e3be42ef8495006e07243f483dd0a4a3bd20f5c12f00d907263ad917a836721b43f2419f825e000403b84611dea50147774195825e06520cbc4c1097e3becb2d8ef6832b000403740ed892a432a035c06b1c4a04cc77a406d800201da035cddf1a82000e862800180da3a140008ddd01b23504001812f02623894023900c800700046ee80d91a82037476d80031dee01b4742867b1de603140768ed900d609949c340ed82d616b425f938d0f12065a035c0011bba03646a0805501ba3b6c0018ef700da3a140b5867b1de616b425f81950dbe1b6c37080c50166323c0e48245270a0ce47318eeb00fa0dfcb6c400180063bdc0368e8502d619ec77985ad097e) (ReplayFast.packedGroup 6 0xe4214800d04c211a47768ef90a4a0c3477b968b0fea1f9c32e855c861b05048e18fef0a6619744e042b9ad063fcc9258fea80db050403641ed88e60a640018e2500663bd401c8001019205ac2d5918b001a064424482610f0e3bb483d968b1dde117c0f642999a82031c05241ed89ae140209dc49f2e9e117422f8ef91a82034476d826d19d5029677a8ef1000638946a0802d00720294779844d00ce1d4c3f385a90006389401c85230ab5029677a8d410002133c05285030006389401680390275029677a80031c4a35040168039014a04ee244849f093637747768447061902966a0800103da055c5b3897f19da115c1368eef1bba029409d8e6283db168477a80031c4a00b401c8eed088e14949aa41af800638940168039099e134477892ab1ddd023e88980668057091c750824f1db6022cbb9829900020b32006c1af005625fc0158edb035e350419e800d00a200e42fa833910ce091c1258fae805706bc19c81af06d2091c6a0833d001a01440018e25011e03c47318085001203bc77980cd006600e4000830d26a2122424787511de20eec6f48863037a3bdc76c84bf00563a140f683911df63bac0b88366835f0cf400680510006389404780f11cc605ec77980330002456477c8073213610a47428ef50b6a1acc35c8efb1db6475414f8ef1035e0b32006c08b00023a8400682472ee6093c95e8eda801b3bcc06680031c4a00cc046875b20f60db477c833d0572011404780f11cc602140068039000201cc84d842908b63a1477a8eef0b6a462425e841102d205ac3018eeb232e3bda1b6c2b9067a00047ed42b985720da66a080390672219a047c0031c4a00cc01c833d06d205bc0478d4126a21d3c831810b0a3a219c123830d09120ae402891350bde0db476d824b21c23b621b6c68f0002595a15cc247011600049c392bd2ee5023e19e8001250a3bcc19e8ef506d205bc0018e25006600e404784890572042c3b687750ef2207c1b68ef70b52156a1b6c3bb0006389443196e11cc6158cb4293651d0a05b42bc8eea85733bcc1b4833d0776023c24480450a3a10042338ef920421acc35c8efb1db64754a1c81212021023e7798eef097a0cf477a836902de03340018e25006600e4000808f0eb61d7c83d87711026042c276918f0a3a16a47428ef7082a26cc15c84671df21ae4301829f1db50da677a833d1de6000c712803300720004778848f06d235041b6842911d50db619e8039000638940198ef31dea3bc424783691a82000490592851ddd0da6226830c867b3bcc776833d087e3bd219ecef31dda00e40018e251dea03b68bd875b0ee203342929167001a03b2194c08900063894019803926a20c342448fd110c6158c0aa8e6285ff00045b9402b8b5a00aa15cd2591bba0eec77780031c4a000402280710802122477a81411d0a518c860918e84f710cc77a416f88520eec000816f04f62d9c779427b89c610a400193f1067105be2148001093623ac19c415580063894078874d0e9e1de43ac8155000205bc0b68ef71dd613649a092c7067906c60018e2501e200e477a81b122ce35041308eec84cb000483b84cf000638943be914f04ca3b6c882829d221109960018e2501e2059c3be81550ac6000483b82651df600e406a81911dea3ef477680031c4a03c401c91670b561db477b87ef0a7a0bfc777426580720a7c1558edb028e3baa130c3bb008a11949f941b1800638940b38fd71de6033c8aa83951dee3bb429e8fbd1dde158c21d8f88832f158c7de414781aa4452052c4c9099e168404480030072000404581471d0a05cc8f58ef50506065c05281711dd60a8c96380fb1db23b6c125815f06520dbc8a48d410876261c3a6879f0fde460c86941979dea01ec2678089000600040cb80c70196350476d8417220a4b1c77d8eeb0e56503477683bb1f7a126c928967b2041065e264805920fe02b483d85632d163ef4776414780f6132402c8039000205ac064906b050605ec83b413b8b423bd40018e2501e2132401c96a30ac63ef4776968b2af6459a054c11300021ae43598edb04f63bea003d73f21da4ac2001c0031dda03cc0038ef304c24734a138d41032e02a2003c003000e473407980031dda3bd4a138d41088e051a003c0071dde13440018eed1dea06c42d080390ea61f9c13282b9239a509c6a084470abe04ec32e8ef88277000c7768ef50362001c77791cd284e3504223853d084e03cc30a9433022a04ec09185bf2f420da215cc0071dde000c1e1852d1a3109963a7873f000e3bbc0018eed03620004214845f09ea11746a08daf1df21c6c0188ddd04ca0ec41e0841b1de2124460183d884cb001c777845d1df2044c22f80f3191e099437086db206e33b2132c0071dde00040d884f51b5e377422e8ef902261d4c3c487510b4200e41328e851ef6398c29e81b107260a0c8fb8001000e3bbc22e8ef902260994742845f1a8213d46d78ddd018e01ec02a8ef70b7e05ac390873920fe09042669505068215dc77d426589a205d489b9151027616dc2dc8b7b0a820db418a41f589a211747fd414780724d44054cd551bb900de0189746800f001c00191cc800f001c15c8ddc800f00dc001808b000e4f6201bcef5007200046d78ddd006e3bc4a1380a8806f00046d78ddd000f3bd40018eed085a00e4a138d4126a2)) (q (ReplayFast.packedGroup 6 0x3bca004c0091df63bd40158f9b1a8200cc7e28eec80673bd40158ef7085a3cc2015c0091df6027c77581691dea3bdc0088ef10102000c71280010056350401680cf0276042a015c0091df6027c7758ef7000200cc050802b02770a3c0c1906c81433bdc02c8f3080673bdc06b80c901aa3bcc6ee8edb0106060c20b402b80123bec04f8eeb1dea05a40088ef101021d8c3ac882d0f0600ac6ee907f0fd200e4835814722ea168476d8ef3233a413c2328ef902c63bb2015c1690006389401c800d28ce051c0c782471db60df48d74009813e3bac0b48ef500223bc404080031c4a0a5c0048eed0142377401980c9001a00ac1b2810b80aa0552015cef51dee00ac09d8d40805702846ee800d00063894064809f1dd60a5c0b48ef51dee004477880810a7a3bbc02c84390ec63be43ac8fe70056519a050c0091dda3bdc05080a502150556830974681430024776809f1dd60a5c77a8ef70a7a3bbc02c80a102174cc477940a180223bc4040800101ae16d4b778813007f0cfc9074009813e3bac14b81691dea004477880810006389401c83cd0a4a02846a0803f0012016477781671bba0554085848b1de614cc22f891c8217004477883b50006389401d803907ae1fac3b9810a82cf12448bf403f80223bc40408ef5013e3bac0b48297014235040018e25007e05546ee80c9092231cc3b141558852424201fc0111de2020477a809f1dd605a414b80a11a82000c7128525079a055406b80c901aa3bcc6ee8edb007e413c2558ef902c61f943f7842f1dde117c7ee8ea10bfe14cc49b416380223bc41da80031c4a149401d83db07ae177c244826d1d4105560088ef1010205a414b80a11a820ed40018e250a4a00ec83f87e907ae122424891fd1bb9028602a8447019e418401b409f9dea3bdc0c380111de2000c7128001030a027c269929d1db20284776803b0a4a0ed40aa8d41029e015422380cf006e1d343a787510fc61cfc1eb84911bba020c8cb8efb06ce51940b385631cc64ccc07d836f237105560018e251dea028477685251dee004477880390002055477d8ff1232e3774042849122fe03c47314155800638940508eed00763bdc0c28001013e134c94e8ed900223bc41488155233202140418e631bba21e42488ff482ab00447788ed91dda000476d815508d23f9c75092870f5220248868e0a82ab3b6c35a8ef88143027c1b28ef71dea028409dc43b1e61028606780031c4a00b477b81850002027c269929d1db23bd4ba3874f0eb24cc46ee808d1a7a091c76d829d23b9027e77a8ef700223bc40018e2500720004779800d01ae16d46ee8083232e3bec0508d41005a001c22697471dda1d343aa86b700961e7c4098edb067e027c966826d048e3b6475081b71a1502860068ddd1dea3bcc77b80111de2000c712813b1dde0284776848b032e0552050cef300023bdc0068ddd0106465c77d86b31df2119c050415589165a02050c00d014104ee0008083232e3bec0c284dd01860a7470f40a59dea10cc79840a1a1223772036c11300021ae43598edb0c3e3bea008c06d1bba028401f80111dee05547318ef50006389401c8001013a127c2518ef31dda10fc2d485250ab6000c71280f10072206483191668143004477b806d1bba3bd42398d41014a05bc0688ef31db6127c09d826d1dde10ec0018e2500724cc40a88eed0a4a07acb454011800638940368ddd1dea00e40088489093e128c7798eed01423504b9f874f0e7e5a0479840a1802201b46ee84a31dda127c77984891dea000c71280a102c63bba050c01100da37740018e251dea128c77685250076127c779843f0a6612240aa8e6301e200e40508ea122ce29043ba84610fda3be42ef83dc814300440368ddd093e3bcc000906720161a8476d401180da377400080a1000638940d88eed007613640aa8e6301e201f40368ddd1dea00e400082470366006401f8049090e3504750856300aa111c7c48e8513660a0c11a8ed9036e08b43d1875100225cfc03383b31de604ec77741b380da3774000809c836301b417f8ddc82c706ccb40415580da3774044800102aa3bdc26c856d02fe030c9fa816300420054080809d013659bc2528233069a465c14e933d2b15065e3f4880f231d05560368ddd08e60554779816f007e3bd42d484bf0112000c7128039000247f424484a31dda00ec292843f032e13b4407907b0fd2206cb4583d707ba158477783b1012a135c8fb85411dce47120cbc1551de611cc0b780d705723a120b7cd4101a602920aac06d1bba11cc0008c8f093e055477b91fd286a350405280d1019e3b6c742869323a209c47e78c7482ab15b4b3e406d80da3a140f68ef704c201b474281ed1dee000c712800d1dea03c40b3818302aa1dc47d981b11dda1e147de877b284905563c3826480db3bd404480031c4a00e40368d41018e05bc777843b26a20a64731839502aa00340cb8eec853301b46a080391dea05bc777843b26a21d4c3f3874f0e7e1d343f7847305323bdc0018e250ada00347de8eed0a4a0ecc9bc84130aba0f6c265863f0e5905be239806d05323bdc6a08ef502de0986b418e6282df0f0406380031c4a0e54194816f1dd901b6130800d08be01b2186c00125090986777826100e33bd40018e25007200040a08071008a3bb4299893884c33bbc77a80031c4a) (q (ReplayFast.packedGroup 6 0x2a8c2de81510b0e122453f8fad09d9029e214846308ba357c8378d60814b33f406b8d6308c614cc6af852515a90286214813f011f18040f48eb51ab600bcba382110e9a00043f7861d0c463ca49498f208107061c0f482f50dde0c843838eb5029e356c4308865263e041402a802f019e5d1c3a387e106c21d441c08a9511d205a4bc897691f4501c60358675085219b43008abf03d20b2c233846908c20514036ceb51e3e3c8c790803d1b9a42641d98de50fe245ac5e6406b957e00cc1658f27064e0c840358f27028a35a2035cf2703d23b1418482111dd100fe55f82cb007e0c9c792403f957e0014019803f263e04bc38588650fc20e149fb816910c21d1c3cd885b0f5650dc35e85b309820a5c035925300da015cb0988e680db035c835406b81ae2324465906a807f2afc0f4803b85963b02019c65d000b00143298a7c800b0b2c0f495b9096639d4763803314fa56e41658eb51d820c8417a84290c0200ec54c8ac311a6234457389270f2e1f6c425822704464e941c086bd0d86033c14981690d465da40858791000900eeadc82cb1d6a0c8417a8327025e10a4300803b162e42fc01f879710961e3411386c30e9a034cb9f961527a500fe85f88330f2e4d6c111403b8b4204bc4ff90bf10661e5c113807f00aa42fc97d88330f2e1f6c4258291044e4334aa18fa301a605a4260906a806707a4adc84b31cce39d2015c6e11f52506a008c153163100262de815c800f352c9308da280071be4935926f02b900060048e85000612240008eed0076001c22b8ef3002200ac7784003807200fc6a080070852000c712802d0076000477684571de6034c03387551026004477884bb08b23be477a80091d0a13b42d48ef702f201b2000cef5000e10a40018e25007e3504016803b00223bc401c852503923bcc22e80010e9e0ac2000c0031c4a3bd42928039007e35040088ef1076a00ec003802d08520724779845d1df2087c75080010e7e0f5c244849129823772003c03f1a82001c776838b000e3bb401d80091d0a004477880031c4a000477a85330a4a1504019848909223774035848b22e63bca035c4892f0a2f7c9898150806700e400180070a6638947768ef50a4a269c01f811f0242004477880711dee13141da8d41005a0f5c3f287e308ea36e42b181611cc5001e0358ef300223bc401d80330e7a3bec263803f1a823bd422680711dee16a400340718a7a00ea035c001007613440088ef100661cf477d84c70006389429e85391dee15c428285a11b1a03c40e9403380d63bcc01d8fc91df2044c01f8d4100123a140ba853d0066217c0388083082e25fa041ceeb1dee3becaed872b0b960e3c5f7809517d501c601d84d11df2044c01f80091d0a4b1c4bf406b9df200ec0048e8502ea02a201fc03b061a3bd40048e850006389401c8eed0a4a0504299895280773bbc0048e8500223bc40018e25007200ec779803f1fd635047ac802d01a6023a01fc03b1de6002474281751dde00447788001191e168401f8141032a3774066848f2e9210a4038403f80763bcc0088ef11dde130c6a08f59000d00ee77780091d0a004477880031c4a00e401d85a10b6e3bd477b803f010605046a0806b08763774b4393310fea3bb43f392948107004477880392c4e47a4731856712a900fe0048e85007616dc091800322ba3894a4a92412bfe1c044a08a7706a648947d892168077002474280111de23bbc1db80031c4a00e40008feb1a8200b477a806b08763774b4380a726621fd439f8eed0fce5a0429284890aba53040a8400780123a140088ef10006389401c802d01a6001c0338eed0eaa204c27684890057123c98e8ddc801b16dc27f4009805600346ee803b00120154ba84009801200ac77985ad01ae004477884c502d6020401c906b005600346ee803f1dda012c01d8083000600046478283014a04ec0938efb0516028476d413b80563bcc777827b00223bc41db907b0056512c779412787723f1c39e84df0dfa189406185390dc604ac093913b2a9606fc17440a58056002477985ad01ae05ac01c878703210286141802b001a377401f8eed00960004647829705223bac76c92cd04be12b41c482ce807f00ec015800d1bba002477985ad00223bc401c80072ea100ee004802b1de616b406b80111de213140018e25085200fc776803b076a122c276880f0fd259fc77a403f807e3bbc015800d1bba002477985ad02d6004477880810002116c6a08055045e483a01fc429005600346ee80091de616b406b80111de200041db80a11dda512c83d880f007d02860088ef1076e00240158ef30b5a035c262848b09da203c83d944a813f12449c5402b9dea00ac77680111de2000c7128009013e398c9cd802b1dda002477a80031c4a14942d580390142205c05284290ab5029677a80a1102e000c71280111de200240158eed098a14942d583b5007200046dd855b104610b44018eef08ea134488640a180223bc400488211b75027e07885671f664facb42402b9f8a35040158e63010a05ec77a80cf00aa00447788009098a05ac0408039000216ac0d782b318b100ce2288ef48057350406780031c4a01540088ef1001213140b580810072159cb4290710ef244ac3c18283031e0df415a91cb1db5002677b80111de200242618f3080133bdc0158009014a) (ReplayFast.packedGroup 6 0x2a8c0f495aa85730a445a386630dee1b94472868f1d12174c0b394392366582c908893f29f6144c15c83c6865b2d241488b470dee2a4c39b832d00720cf418c8af322b60d7c58f82bd0cbe51241488b47063a251c39b8aa303d20ce41c383971d6d0cf61488b470e6e2a4c71392bb154607a458f82bd28ae251c0328eb5119e34b2196c291168e1cdc37b8a9306960af41968e270e2a4aec31d8b1f0672515c4bb433980ca0a3a196ca9305222d1c15e834b0e6e1b9418e894722b62c7c32f806508120a3e5498b431546089c3cb88312b8a0a3c595432980062d0a186c4290c9a0194b248d4e85ff1c1c42d88610f561d1c167cf9d0ed255d2148c291168a1bb45498b490d3a1914bc842b3a06e493a148c29116860254148870316860acc007429195262d2416786eb0cba1c1c43087470d1e2e449928b1f057a26ec5958291239a2722167d4f905730fdc0ae42b58dd2142c1e58ba885672d1c2ee865d2a320acc5a286ff0ba62d240ae8b3d1efa1262159cb43168e2a8c85042b18ad63a5214cc08f13850a462e6849d037a45e4b53847884db56fc8cd4233a6ea01dcb2c85d4845f0af40ea8f732a6906de32981dd297e179a01cc03902ba46449f3403982ba08bc01c8bb1036e073c81f8198836f2c0401c8bb1173219840db826d175e1bb4382885b208208bc119944d0f6d08ce1488b0100722ec45cc8661036e09b45d786ed0e0a216c82082ed05aa08bc0f181e504661b9c4839450852300e45d88b99036e08cc1368baf15620af433086ed0e0a21843cd822700ca048c4c9426d80722ec45cc8661036e1c2c42d9041160200e45d8822f0b96074c0e782330dfe0bb416a9633291908ce01c8233176100e6117826d171e515c81d803884db0a44117952316b20df4117826d175e07e45cc81b7173e13f427297971e1106de0db8291920e08bca91908f173909c616089ba836f09c45d8822f052200e637c850b1326241c0db8039175d0a465808271176208bc1488baf16b24f2c55895c127cd0a468f9826c84e32e642ab8993024608ce5ac822f2a4606640e78b99160219845d2422f845e08cc5d8422f84e22c045d68b99045e194414c899305222ac40f090bf0f2e56da14cd457045d0a461a78737051f57640ae422f96022eb45cc8b8f045e264c145c65900ca0a160ee82c1044e249c3cb422f975a048c117428383ba0aec85f976c84f74b6413f427184662ec45cc8bad16022e7c1e8865903ba179c418884b13760b0415e8b8f1b662ac2132c1dd27a25cc2119cb012b922eb2117c27104c900e65ac81f90c0204bc11783232f2e00e2117cb59045e2e3c1608a3f176508be0018b9900ca057400186f9025e08cc28585332cb208ba138c26d175a2d645c789050f662c02136cb59171e198c1608bb32872073ca758b0084cb2ebc58095ed2741098639b890484671b6409793471732019481d850b0df208bea928b9f16b21b645cc86e9120e06dc5d784fd03f21394b478d48845b1a74322953283f7033414241ed92de2a640838ad883d7267c4f741d7869e49720e9d23d03310726244815083670fc40d941b78dd2198c81e85cb0e26406c39b83fd07d22da418f40038cd2000a0dacc652a4906ce33291b2836357d47024047a67e143492a8047247d06be0e78150832f056c04a4195ac6244fa0c8ceb324e64ef207cc3f1249a013407c418f830e4e920bdd6b920ae09e20b7c04d2281059eb1685fa82c70b7c5ab4155a15a216c82082f32e81051e7a38f43087635aa09dc5cf0bf9049e1b59388823f1c04b1d410ba0862b940ea8b4e81af12cc63f402d92c200b2055c50f2c3102a653b9674814f15bc7d440a58e063c6c0cc40a1865a0662047c5cd0c42078c0f293c3090a009a023c0472951020e376882b0c1901c6223844d2b3901b615d803f86b254da019c447089a3ae47e48ebe801f0b2c0f4941100da0af475a8327059607a4a08806d000a00cc00782bd1d6a0c8417a8e7508523b1476390a1025e00fc2f38eb92856567441b845908ce13043ce8ebb1a56105406982230fee1fe414a81f10eaa02aa01fc2bd007e17242f188370f3a1ec411181b92ab100fe0978eb506420bd476280710d8a178c41b88310f3a212ca4486c3007e089a038c12f1d6a0c8417a8ec525061b3401f81451a5501b60028033001e5044035c7b513a100fe30084c101a64804b9f8ebb0e9a188c3c692c11d3d003e002803303d20b2c55f803f00d619b433a8601001e01b40418071028639fa038c0050066003c55f807081072afc0f482cb1d6a01c698f83850fba21748568a7e80db07a41938eb5263e00b41c287db0fba410442e90ad0e0e1b1c0368d5b026a0bbc5a7406d8852119c99b846100d9003e0358675007e2afc00281e90596003c1938eb5005a153c09b8ad51ab6119c8e6402d92d607544bc400f80d619d4214866d0c0200fc55f8033000a07a416580710106023c19080a11a5600b4ba3874d0e9e1fbc3c6873f061204fc1838e9f1c223adc14981fb001e0f6c75c846308b23afc4288eba805b00b409f8e108143075c214808f0c0202841848307014a033cba382110e9e1d54711873f1026029c771846308ba3b7c8378ee0814f061c21481e909c602a2052c187085207a467e8d3f1aba06d414981fb0f1e1e5439f8813014a029c6b180a98b6a)))) (q (q (ReplayFast.packedGroup 6 0x252c26d801500ea34e409a88cd13a9136e8a9812d016201dc2848d1c868f1b8407e971f0ab6575a16cc34b068e3e041a2405b8a263ea2019c1d51bb218ec16c82bd045e375402d803320b5049e96f831d2076049a004d2df063a40ec00481278412082c01096b0813b026c04e8153228d002639b86f90e264b7c18e903b0dca136c00481270aea15bcaeb80fd0ae115be024903b25be0c7428b9029069e026c1ccc0b10259060e84b83aa824f002481d92df063a1be429f853b0896049c22592df072e1cdc389831d207604b405e80dd28e219ba093c0dd0e6e1b9400a908901361a648ec40098df21cdc389866f20764b7c18e86f9024e0e743728399058e15bcaeb812d0a1602fc21a8183001115be2e68184873340ec96f831d0df2049c39b87130dca43c4096818506f717a41cf42a3a1e204b20c2c5172bd1049e81d92df063a1be429f853b0e6e1c4c372844b0ade15d41cc81850a861b840934185a5be1cdc37c87130aea40ec18e8577030a48448dc41858e6e1be438985ed0bea4b7c18e903b2dda1b940a9930722c6079413e83ab28f60a8c0c2837a8aef1cdc37c934287331be496f831d20761b941cc89308aeb17cc337439987323f32093c6e50df21cdc389903b25be0c742b88517025a454c84b80bd024e0eac393834f202643440f44571a71e575a2b7c53f089602c4096851701fa4e3a2b4c5f5230d14ee03b80750162005409644dba5be0c7481d85610a76136a2b0cb8727bd136e37c92df2076136c0a9903b25be1cdc38984db0e6e4c2433744db863a1cdc3728561025a454c05f842709b6449a2b0c0232422109c87f844a8abf02c405a91450259157600a80190ab757e409645419d4e252229fc417022914ee03b8075016a37d2295ce2d1c5e10fc71445099a7204cc2254505a2a613fe07e962489b743c409344d99c5a002c715932b1c511336aa688ba898f04dc43344c5a232458414044bfa5be0c741c68d3909771d8484b44b19dae08446d244ad88b2575a255d1cd0a1614bc22c8416894b1d84950449f9c2e387421f8e1a891f5794ac0448ba9621814223843b1dfd11e6296815c88e70c8c6058e3c88e30b0451b444ba8a6367c10d82151c1910be05d905309c1106e15e9586882f142c89242f985ae56941ac9397041e0be2207d317268e14ca204c5cd28d6434433f8b2087bf1f6c42595bc87bb1cd4334871316ea3f921edc33f004d07be4cc865d07b62634b9e899913360f6c4c683df03de253c430874707ba2654990869b246a160c01c8be1132e1bf42e681990dce144c5988edd239a10220f7c3db131a0f744ca81ef081316144c743df933642b44cc43db87ba26544cc85cd07b618ec9478661129d0f6e1ee89950b9a266c4cc83db007215ec449899087b70f7c4c7923b07b50f7e1ee952313290f764cc95c9128d0f6e2be899087b3217497e43d78dca1cd40a9925c87a3340c721844d1c890f2e80f885d1cbe0bb21e1c35f2abd0ef62d0815c87774d4c1e883d3149d0ed669c8d470876350c8d08d2e8763073c08293e903310e6e3d28198872b1734b4d4299a5de0a62130c73504c101b6379806c87271bbc69b43919d06318a1c7d43b24bd0e2e1f891da8713142c1e543878c9e1aea1b7c6e9200500de2238036801b03a4006436d8bae2db21b5c87d2eb50496356812486d3174c7fc41038d26040a1b3c73929a50d96b2996c4867f1a4cbce433da5d252b219cc57513710cde2e98676865b0b7c0478db4865352840ae43198ec20582186cbed05690ae619b8c5c852346440ae428f8b8e1a74438887310ea20c441d87472726182c21586ba80e301c45a2828f0b9a2d0c5498d9316910a3e0388b4516920a3c58f8291168e2a4c6c98328851f0a3c5888071168a191c3e88a9316921bc434e8bfd147e599c57982df26960572147c28f163e0a445a3873725ca01c45a2864905222d1c39b8a9306322bcc511926d16850a3e54982bd00e22d141488b4708520ae41478aa30d1e50e45c88b8b061a0c6418e8af31f16251cb2c81f900ca34fc6a593e11e090c3615c828f154650e43478071061a07f47c5430d80020ae41478aa300e22d140fc8af3122e057215cc42900e22d141488b4703d24144347936f1f6a0ae49f08fdd061a00040fc8af31ada4e9a186c42905723f749f0807103d241449b7868f168a0a445a38319063a2bcc4a381f9061a17d47a942b988522a4c15e8071168a0a445a382b906320c7457989471b5207e40328d3e857301c454982bd168a0a445a3903b21ae2bca147c42900e22d143248a93057a0a445a3832d1d8a0ae4337828f1f150cb6214807105222d1c9f0833d06724e9c337868f17222e2c478832c867310a49f08071168a1924579944103f20ce475488f1172219ba19ec42900e22d141488b4706320c745799441128e233c0fc80651a4d0ce6214807119da19bc34785fd17160cb6bbb8d2c85732a4c15e8071168a0a445a38e9f03f22bcc147c3191d6901c61488b47065a0ae4038833d163d01c619f82b9065a174c5a186510fa22c441488b4715260b2c55181e906723b0475a80710e22089c14787970e4e142219fc2b916860cb45888b490ba62a4c34d87d1067e2c7c328957502ba21244298fab0fc2527457990c92a1e00e219fc32d05720a445a3833d8cce0ce63e88b430596) (ReplayFast.packedGroup 6 0x1b941ff812709fa0f4441385c10c2a14f4b9285051c0e341c03289bc824f1bdc28a86630cce1b940c181270a0a185449841838a7a46e42cc81851b561d84280861701d6112a093c6e50b7a5b34096851701fa07d4a41409d8d7e4b7a019c7370dee1c4c33192df063a04149209352802340ec96f831d00121bdc39b87130cc6199c31d86e5002202740938ce700660b5c1178e490306002409387370dee1c4c81d92df063a1b9404e863b04ca00ca025c3ff080a012ca044183aaf20eea093d2df063a40ec00486f70e6e1c4c333853b0012049c96f831d0dca40ec37b87370e26198c008809d022a077467b957903d1049e00892df063a1b9481d86f70e6e1c4c3338663013a045428a81dd19ee538468181e902a6342431d86370f2e18cc21f8d051a0e10943ea8182813b142c920809d082d03beafa954b05d1004681d92df063a1bdc39b87130cce1b9400880ef248218cc520869125be1b947c694d70b264f72077c115082e142c04ec6152bea590a008c7370dee1c4c96f831d20761b94008850b2482301408282d5246206da008c7370dee1c4c96f831d207601940ee863b0022179c41b87bb29922522008c0650cc610c41e9844713621a4400883d702b900462e981dd03d2259c76988330c365622004c00925be0c7439b903b0df22104255801080a7015cb6940118022002439b926d10821be496f831d20761b9408a805322324c5c2348461013a5acc0c8409d80121cdc420805308c211a496f831d262e446481d8115002249b40934053a5be0c7481d96270546014c08a801100121cdc93686f90dca5acc04e81e908960e348788d01025a0084077962f05ca0ae40dc877f19ea08446fb409da5be0c7481d8011022a0a8c0298737001249b40a9826904e60272172cdf91c420b94195894a813b40ec96f8737063a49b408a86e50df25acc04e894b05ca09bc51381f91d262d6a137cae91609027696f903b063a045437286f92d6609bc4a382e5013a27f2172c2e519f109be96f831d022a40ec39b926d02a609a412386e50df25acc420863b0852429c3dc879b05ce07740c1826f001638742638dfc84df09bca554269875609a484b418399ee089c3b082af03050b9e08a82e705b233e2173c11512b20b9416cc2d914f50b9671781371bfd0b660fc8a1084e709cca5542b999f608447074127848e0e3c26c812703f227ac7498a1085474b7c18e81150022002439b926d20760e748a9911b04d300843b082090895049e53185852af2295a029d2df063a0454008800900a60ae4004873724da004496f831d022a014c1c684bb27d9014e81d92df024e1cdc9368841063a07a4029838d0896446498b846908c2064600581e92822383470e8e1b1c2e3864a02895a80a74b7c39b926d03d240ec093834b10821be418e86e52e5e064402996270685014e37086df05ce0b94aeb846108b21064225947b038a014a0c8d2df20760d2c18e96270689049e7cf83012176411204ec1f913d5004639b8009108218ec93686f925be0c7481d8105002202742998ba700664d4caca8a231c92049c4a092170cae20ec42695d30d79049e96f831d207600cc4f6894101b70d7ca05409d8e6e0024420863b24da4b7c18e903b079a4fe45d3803326a6485c0c84011820a073c3b080110a1612b42994011974e00cc9a981f924ea2502004d2df063a1cdc81d86e50df21c4c0048105024e00446d4809d01b614cc5d388a319ce00cc0fc93db0916498c8e7912729aa414206dc5f50cdd027600881050e6e1be43898049013a17d42c7943c813b4b7c39b86f90e2600442ba831d1b52049c082903b0a662e9c673803303f24f6c06f80492956026a019c9491416041c4f54011a5be1b940088033013a09cc1cf409d820a490409392df063a004488c8d39006640ec5d38ce7013a25242a68a0a813b1cdc37c871325be0c7488c8d3902a618ec81d86e503f21bd404e8d1d075604cc1a99097128e0bdc28b80fd0f7e1f0c37185e1107217149a9860f0bd6102c245409d82a6036c8a9876f002a027413494a080674b7c18e80112232049c082903b006634e492082d91a3a2e9c1518e4885b34d7c00a9152854704cc4a393cb129100ce96f831d2076037404d80150545004601992df00220e341cb86f9063a40ecb1382d9068a0d0c37080fd2bae157c95e42d9a5be004418e903b00661cdc37c8713068e19bc96f831d0e6e1be4389903b0dca43c4096851706f61b8a019d2df00220e341cb87370df21c4c18e903b0dca19bc34b960900660d1c1da8b9105b21734371801507f6144c5b0812c876b049c13342d9a5be1cdc37c87130cde40ec1c68397099a1b945c885cd171a06140134033ac4e08dc1a186e10dbe03f4aeb87810aba5632008c7370df21c4c01980110cdd00ce01981270e6e1be496f831d20761b9416c83b522a6425c9c443b58dca40ec39b92df063a1be4389812700660b640438021002a008ca3d85cd0cdd0b66082834705b2008400a80230a2e156c12280751c92339c0608d39084e1b8c6a385cd087610b49a9943f2ee10b66096909709b602f4058894f12965b9c03b85390a820ed2019c127020a1cdc37c871325be0c7481d962705b214242b784db128e253c01989448adf041400a80751a72156c7248ce7119a00cc09a89468ab7145c2974509820a)) (q (ReplayFast.packedGroup 6 0x191c45796bf116503762bd88a881b31cd40ff403981b222a445a8735007222942be81ff1141036601c857b114900e645c82c9113200e406c85310545036601c889501b21f3443b8513116a1be437295e70b0622cc44f85d3247e1b8cb0b88fa80730b2444c8693116a00e41a694a1115100e645a82c901ba44e401c40dd80fa01fc19887c91cdd0366164807d00fe22541988898818701e4061807d00fe372473480d901ba0c1473042e5866223ba164c00911690ae691c94548547160c44f41478e06051a104c1f502b9065e32e81971da228020cbc209032e126412385dd03d1065e10490b910b620c432e815d054614340cb83548547549ca8c4273879a3ac2104c65d2a4e42e443088650e8e1f844f795bd13f103de381800e81df177400740bb810e022405c80bb25c500463748153239a490499a80110d2e548c1f485cd01de4f0c07b810d2c4a505416493fc81df4bbc34b8b7d2f16009a008c2090112051c287923b266a49048e68ea302a6142c37480110dfa174c7c3827301dd00468e681470412126c0fa8d830112143c91d8699266a490475181530a16498c33582310746166c19d900f27220bec42180110546581c1178fdd067d0a8e1928b5d1e91004636b9047002108260a3923b266a49048e681f51d46054c285943f0d32082419b88bb0d1608e405542098c421b7cbbc41479d460c8492081f51d464734a8482b92a160efc104814723d25e6a0a3c0950c42291c1b98a9d1e86051c7a3843305463d1215cc3b92a110a8e09e893a84e73fdc2ed833e84d357ec13c42659a660c2c10782111a7248a46a341ff82a65b240fa9309220d07d68c88ea303fe07d413280950a42540a132c1f50a425c02117d0e7050107d6132822f03fe49040fa91cd07e6044407a8b311d4602548c8979a84cb08bc92081f5239a0fcc08880f516620fc48c896b6845f07fc104c1530dd21cec92e41ffa39a07d4751850b00121be4920912508b20c7c38c41f5a39a490408683e10a164ae48c881ff208e07d4a0141ff8d26007404380b925d60da40c841f58d260f848c881530dd208e4859868b0322120c7c986fd18b506a634b91cd0352054c9a585ef2ea62ffa0dbc66f10bd06c60c181a985c6490499a8654833f02244ba41918d0e2bec3454183a48204a4380934b0b9a1a4c0a9850b0dd2067cba996f929f5049e4e6894e815f1b9c7d0969281530fd41f18ee70dce107c33285cb06da2c7204ed35303b23922037d0dd075d00ae01581b10352049c9c0809d01fe0024b5c9119228e01bc0c19491032245c498b80af016602c405a836708e619740544191813a446c88c9381074a0f9494b84b7002e33c20c1d1192cb25dbcacb9339075d01be29983eb2cb100ae09381830056081405c81908057049c92893812d7206c404e801703fe01bc05880e1074a00ac2974183a70203fcb5c911904ee002404e84990362049c0c18017003a07fc0378075016202d407083e506ce2eec0544183801203fc9c0809d024e5ae488c8277093206dc0d48205252e02cc1d391710e72060c4c18339094e59dc4c585648153302c0548e331c76384c1278ae083db315c39441b98dfa14520dbce3b1e2e07b20c1c1ed030506a60d481b18412082c00b96b4835306a400b8021073201ba0d4c34f03b6236439381272702027407f80090322081494b80b3017a0e9403b917103522eec4c48c0b093212cc70941918a660114ae8418395c238ea093c09d270241e41d283a1252d0276004832280674eb48f1401b837643aa008c5610a7d002696f831d0e6e40ec00486f70e26199c008853b0ba6006c96f831d0e6e40ec37280330a0a13fc09691b9212e43c46e083aa80671cdc37b87130cce4b7c18e903b0dca141427f812d237202c405f84350b79006e019801b25be0c744a3903b0dee145439b87130cc6199c37289f9013a1d84093861b0c46060c92092df03d20c7472c94e11636339cabc94e31c89060e96f831d00ca154c6849241097e250429e8868824f575c37085130a1615a4aaa8127104d027696f8033063a40ec37b87370e26198c333809d0dba185430b94952bae156c7cb8e591a721f3c41389f0813b4b7c4fc831d128e40ec37b87370e26199c372809d03061bdc37284ff2bae144caaa418380ca154c0c284e91b36049e6e8812c813b4b7c4fc831d128e1cdc37b87130cce40ec37284250c4614f404e80650aa634e46d085051eee348c2d68d9a813b1cdc37b87130cce27c2019d03b25be0c7437b87370e26198c33386e5022a105c42a84250c4618540d8803313f2555496f89f9063a251c03285531a723ddc2748d9a8067027408a401ba5be0c7481d86f70e6e1c4c00d8115082e1854019409d8a7a471a019d2df063a045437295f51b6d006e81d92df063a1cdc37b87130cce198c00d8947148e019404e80331a1102762a692411669006e5238947119e596403b934700ea36a4207976f0166005c9a98b35093e08142a6852b041e38e2008c0090e6e1bdc38986630cce4b7c18e903b0022291c019801b119e596403b934700ea36a4bb780b3002e127c102852b041e38e471a843f1c6d006e01987370dee1c4c33192df063a40ec372809d022a049c0c1957903d206442df91b90042006c00a80fd2ef906461ce85050c2e112a0c1c09d02b9049e3318667148e) (q (ReplayFast.packedGroup 6 0x5a5c0ae408f8b9a498c210936e8103054c17d40778496093c756407580ea09341278c9e80eb31ec1258c7c80d301a410a82211e1501a613a8f3e808302cc35784270a022fc45e94015860603f48a9400d802a010400680e31e4e02d40598cc100ea36a400b80191d9e109c1078001040a0c3c29c8286808300340708e9101c63c9c0728f61018a42446f78f5700b212f400a80751b5259640148ecf1ea25dec5df824f129e07ec15b8188802b00340728f6101c2038c848812f00d23d9409e8e910b6a3c9c6f78e3d002a519c3ae87890582064a00acf271bde091c1278f1921c23b3a006c07700e623ac0208f511c7a00347b480151eae3d941d9812f0a4a10b46e181411d2100560068f6900e60104475913100ee424409781411ea238f47b285251bde3a440b585ab2716027c244977b03923d747e884d12d1a4954532400d801a14f47ab400d80e6010471e88eb1ea200a400a8013002e01dc8488def076602047b0800d1d2203240478e7302fe05849fa85631eba130c248881d08e9023e8488def00ee01cc00b801311d63d440208e3d01023d840068e91011e44c409780f11eca1494216968d22fe0724525400d801a3d94b0396c2811f13742698f571ec202064758f5100e6010471e8077025e42446f7842b01da3d9203fc3e1282d01f64bd819880f7190c93b40798ba6127202ad3b90ec900e602b80550449002e03d80790072002c42d92fd0dda22cc363865d0e1642e415c8199039e09443c988ee80f301e403dc0390016216c85c893d2b9223ba03cc0390016216c03d92fd0dda22cc32e870b217201e403e807f010223bc15c8199039e0cb418040818072002c42d90b911a901ee01c800b10b61974b7a90ad11ed002e0ff800b007202040e7807b04ae023c85c82df030624aa047c081039e07fc12b803902a2023c1be84ee8103002c820803921724bf47d288ee80f715f40ff800b00720b9c17290b91265002e44587c90f56023c03d807f28aa002c040921d11810206040800b01ba1f2404d81cf01861e9415140c381ba002c04081dd013712243e494550072147482082f305da041436486c705ee19747dc82a28103002c3e4945501ba410404088c1013653240d888f281371f240058039039e06640ee82a281031f243d5803900f601fca2782510546073c1cd400b81ba41043d5807b00fe051c00580810186073c179810524aa096404d40c380160b9a04dc8c50afe231a040c00b028e00e406e815120821eac0e781c12992543c12888be8017051c06e800b01020fdc0f4408181ba410400581cf12ca0bca005c0dd028e002c1fc8b910f5601ec03f88af289e221a005c0dd0a1e01e482080dd011e00e416481470f5620c403d807f06321b2404d824301864fa431383cd0cba020400582eb0bca0c72040c0790136090c313807d01020c142518dfb05d63972061c0790592026c121802705ae01f4040810501ea0bcc06181db03be0c9468a821b1cd90c9637480390d06074cafa87010665030e03c8243004e03d49d7808f06fa00e4381807d00f618bc6e586832a1e0c9204dc2d70d9200e403c83310186026c6e480f5229a009c0e9832b0665030e03c807d010201fc73591b701ea453204dc07908f6128c5c883330656009c07a809b20be0d2405980c286670cdc01c433185ae1b2401c807927d20cc419984a30c4e0cac19bc09511e90cce040807f1d5e0bac718433180f601fc6e982eb00150cae01c865d00f200844f285db141e1ef40f988b30d36020a18cc147011e00e406e904106fa1c0c177810527d2003a182c079048603ec01342c98dc20b54177810525aa2fb4aa54147811e037443287e1208201e411d814717c611f41a68531059208ec0e782ed05aa48dc0be8318828f410406e808f00720b241be81468593270c0e782f305da041416a836b053236d206ec7c900f20c140ff832b124a0b24480853101ba06b449440dd80720cac32e81ff10ca1f8446f8039145e0372195c30503fe15f444f82e51149037601c808f01ba276c04a42e58a62095e12b87c9011e01f403f82e511ad07fe0ff8886863b487446543058b0a228215cc0392922548c491854b1255023e01c808f25fa00e437588ef00721bac37788f705720c1444c430b9d460572182c0390dd6056c48742b9857200e4047865d0e1604143758523248224aa180c333121d0b26a2a88de854723a4a2a890881bb1f2416482a328aa0372151c7c91202515416440dd8afa240a047c0dd00720254457888b0546216c12b904100f206b44e1808f039e54e46da42fb847606b420442f791fa0dac48042a38546221a173c15100710b2646f857d11c1037644c80dd1116572401c4255822a1ba445840dd90b609543d5807b00fe0b2417380dd11790b9e47788591f5600e403c891913f2160c2bd88dd031a2382164c85b02b6095a151c85b03ff1eac0ff42578f92515444a42558f9223a4a2a815b1211094603d807f04a907fe03d807f01bb0af412b407180e2568c4a34039807222d403d807f110e0374450888b03fe224415181d504a21eb480f82f3020e21ecad1815c85470b2444c80390576221a0ffc88b0592226401c888705ae01ec03f82bb03aa1e9a06ec8b51b9e037445282c9113222a401c888700f601fc1519269113a0afc90e84e90f62214caa395cb0c76) (ReplayFast.packedGroup 6 0x30c02980ad0016002455c400b8186002c0569429155902b600580cf015a281c300941500a624b47c69345206a21f40da41399d2e2912067c0530e6a02b6182815c8017030c0ef80530dca531c0058ab916be488439a830a80731a749648b9304ea21d2005c69d01861bc402987030c924e5416086bd06a60d741ad884b109a212442990410eee1e6441d8fab0fc200e49cc93a5140e169c16f8223019e0bbc364860b0c1a13240f982111216253c0c581390016205c056857d0ab1033e2d3803902c6184411284c9019e04c40ed4163820a0b7c02981f312162764673925102c5088e02982f3064a088a061c6f100a60adc34e89f106560cb415f8a072a6e0b7c1a980c30c920754426848f29d21e64b098325864a089a196c1df00a60caca638a2c865727c415b832b0d3a014c06182bd0c920754503884b109a212482087991f565844176961328da2e2416a81f306a6536a195c9f10d3a1bc419480c30c92075416d848f0afe16140828b9724a22e52194c2bf2ca90c9609881f31216253a15bc6f103f21a740618649109a1f0441d84f70d920bf20efc9f103be1a3c52341df8d26077c56783131786014c32982b7217e2f943ed884b0507433404f8fa283bf0c4c19281df0d222ef20efc69303be0c943488ac683bf077c32992fa83bf0c9435286a30d220afc0f086930bba0c4c48d8653056e42fc0f482cb0fb60a0c9d295431d8204dc0b481de864b1a4c72685dd03d20c4c165841b0ca6249c42586c3092e12342498dd51d7a360c75c431d9096569a189c00900a50c167518a0682ff2e941d8836080a7292c0298a472b9227c208fc2430681014e525811f00a627c20acd5810ed25562029c1d500a5047e52581590d1e173497786e7060a047c0e781d304ae51cc56496351485047e525830502b227c456786eb03fe21943f0885b20821974176817f05aa056c55c8c41215207cc08f4305949a05644f88a4b031b173412881ff10b23eac42d904125de1b9c0a9966b031a073c0f18304831b173412892ef17220664a39818d07b5056650381590582292cb7a88650fc2573c52641599496281c32e96f5062628b4525868f13e22e940e78499294e276452585cd10b23eac42d87c925de0d3c4e18a4d031a056411496f714350c662f883c2862717341c996f50d36216cb3d92350f564104114952d2ab22c2c0e7849903a6120456543018dea42a48169024823f0d4c08f40698e060c84000830100d10c3e0438089236d0c1617682d502390c0e5b290311da240aa180c65d174a2812136c67304d903be077885a85f7378c74741a5a1c206420cec1a5033a13c4bc789b324950bde890836685d713543ea404ba9c2012a173d2412d5d0b9600c9051178e56fcb2742c983fe2e1215cc35905ae1f843dd87490702405ca6442b7a17e0f7a155c6692d2d0a8e32f9546846f0574a50901c83cb08dc0f28199069a1a5c1948a64846f23e411b8129244d08de16f88f90dce08dc0cc81e3023908de11b86fb203908de1a682df11f21a5c37386e305462fcc2bf8c070a361464397823716c50a8e16f88f90dce1d0c08e42878df65a5a13ac6f10d3a18f42e3883510725214a2f422d8d3a18f42e38083045a083c850425b8b964acc3184069ae562baa003c069000d09665e393af0ba217e491685fa84af5e340cc40efa08254a45b296112061007e381801f01dd094e3998bce840b36a4b2c85fc83ff3a8c10281fe84a30794a378198849b19c409187611a99081632e90ad02ba1f6432e870b215a048cb8789ae83ff4bf4376865d0e1642b409193b0815302a499241fb83d20542062c3850702096c0b489f280a7197474c83cb0d361eb4062400b8016014a0efc00b18b1076e005906a8383002c18940ad801602b20c9c00b0ed50626005912a82c3002c3b140ef8dfe0b7c18a83530cba172c0ad82cb01de1994793863128260212077c2df25e6541c07786ff02b60b7c18a83530b964bcc0b08199277e064c29c82cb1f6202147908d5b087610dca95416181de1bfc0ad82cb05be0c541a992f30b9617d429c8fb1010a3c8478f91e1085610b47f38f3c810b0af484a401f8cea03bc00f82df02c2021404383110691058633a816103324efc1fd861728e65d541008f1c803f188cbaa86ff05be484497380ff003e181a0b0c67502c2056cadc82cb0cea0b7c30e86ff1946172c311820125de48d40c49349163a2e447de80452745064e09193168313484407f801f23c103be077816196462b3437f815b0596106c0ea8eb5031205843318bc103261a6c0e082292cf507060ea8f9d04a61eb41a98799288e07ccb09419397263ca41a9884f288d06260ad841b05be4bcc2e586e70c7606242fc871f1c4e292a0c4c6ff022618ec16581d51d6a484494581838a720db2077c9f101de291c32e815b02c20b2c20d8183159e2f0c74c81d51d6a0f2c2d785f50f5a213478f8dad1f4613040fd418382b642e442d886110ca1eac3cd87e103060d4c854922515721a6c062c0c52cf5060e2e586e70cba0b7c37f944710ae07cc30e82232c26073c461819917220fec3de40ef8e06056c077417f95162e6c9808aac82c30b2c20d8f26828f592c10340fd855644ba07ac59326e103c623f888e81db078498294c881bb1e4c7ce40c5845253ca061c6492b01027e0c392ae8137))))) (q (q (q (ReplayFast.packedGroup 6 0x1d84374867128663082043d7550016035c61e8093010d035e37386e517d1015e02b80bf1969033637386e908ae43e205fc051000a1b9c39286e90e4607a42c79207080e12a41174057800a1b9c3728ca3185a02fc66086750cda11743008cb7197a015c10a800081931d343f7841280af001465180d10e4a1c74391884f00ae330c0f684cb026a480205fc0050442328a049c451088e332a043ccc90892337a018c031005e320202bc04d1c01014e31a8c1c800b032405f809300a61b5402b86cf010e0c541ce81290256048c00286e70da21b9437487230da60334a4c949b053e138433a80d701b619c40738c6918a204dcac9811712ba04e61b2849881cf19c43748211022a314a06dcc9b0422321a06bc6e725e2598c0f440cd8192001437386e52e39032604980530daa015c3678087062a0e7409180050da21c7437286e9265a18d429e85bf135a033466f40bf8126014c36a80570d9e021c18a839d0246001438e86e50dd202fc20f853d119e16fc4d68c38817f014c36a80570d9e021c18a812b000a1b44369949929360a7c27080bf01c6417400994b2817f014c09186e9187219c408a8c20810f014c049838d02461ba405f4057810e04bc02986e9061204a402b8c7f2542349202bc0570dce1b940e7867500a60c4439280930e3a0c241d480e70256021c097829b0e460b34ba996632e6a4002043c0570c76014c0f982af0dca048c18489470192077404340c992ba433c0ff405780a60c2402986e70e4a1c7437286e90e46330432e927d182a048c4ae810700ad030e37386e503d2035a029c0db0dce014c0f480930dca1ba406484b30706025456a80c32e1a0572064c0c918fd030e37386e5001619d45f480c281b71b9c02981e90dca1ba41918c7f096600b404a8ad50a9e32f205fc1151a49014e06d8093058e0b14b9386e900a602fcb9a815c80a7024cb9386e52cc6048419186e70e4a1c7437286e90e46045402940db81265c9c37386e50cea2fa4660832301b60484b3140db800a1b3c3918e88819b1b9c36886e50c764cb45f440c9827e376a049c0c9019a43ec391872525ee43a4368871d0dd258c453c94b3227e430c20e815d2f32024a066d0e90dca0c8437381e918fe4c7c9e3929102160d6465940c98d9e1b5437280c9053a0a6cb1d40c9a186001437386e5001e472c89f93d5048e0324066975517d2036a066c6010dca1ba4214841f02460c9c6258c6f197632dc25e932b082a32d43f881290eb2045ca338d2881931b9437386e902460c9c6798001042235641268cbc81271b94373800b0cea2fa466c8c3d181e13ea002c6e70dca19b4002408d8e3a05d4b9d40898dce1ba44e2819712d1021e37387250e3a1ba4391935300af04540f640058dce1b9460e800519820e7463b838d198a05a4372808915021b443918093048e0b1404380bf1fa608748af8ce525ba07140b18c9d189a322402b8609006a032466883c10d3e0a5c05f8fff0326122441484870ac616742c88ce2810f00140448093058a091c660839d18ee0e346628169010e1b4439196630972087496e81c502c632746268c8900ae0a4c01a80c902c21d6404640938dce1b9456840058dca1b9c60e8cef21d2022400286d10d9e1b5439196a903fa486486a963a81130224b9082c910ca1f84430874710b61b443919631043a04e40e28c4d02ca168496e8c9d055e5224361818b0126033454b81d9036903360448b512e4204e40b28cc10da21c8cb18821d25ba0abc38e825d04762c148648b15012a0e7418b8499263208cc27d4093819a130414a90bf0b0a024c3ab875f1002204c35584ed0dd607747db418b8dd2306459b952715ae09740ee8c8882cb1ba40ae413981121b9c53d40c38a96337a044c6e70dca307404486d10e4658c410e808701861a04672813925ba32743408ce50dce05940fc818a836b058c644418b8d3a2e0a0b2c1631912084461e812b2965058e37392e08273135c6688609193a3e7c06dc3091981030e36887230d9e1b4c4e5915f223a1a12044c6d10e4658c436786d30c7e022467286b124f64472044c63f0b8e1bb436886e90e4658c410e8087055e0224a5c885b1062030c34e86cd27262cec5fa84e3079a42fc25b825f15b5030e7dc81cf039102262c2863f0112216c16440898c7e1c8c368869b0d0a1bb4b18821d055e0224123825f04ba3134644803525ba327402b82950c12334426b86cd28420594a5984fa811320c4373869d0216517a043c6d10e46021c044868a815b12cc6284053981607b2005c053001228b400580db00a61bdc05687352d2e59a431d80c30582291c49387db10964e94af086c281b72c94056805301b62bb4004913916162b2c02980ad0e6a471c2c395ea81b7036c1898b0a81b70df406d8053015a44e456540db80a602b4ad187fc815b02b409180ad0ffa0572067c2c1124e194c3ed884b1e261b0a061c1df00a6073cb5d80c2815b0c4c51680ad1499030e0ee8a46815b281c1ac80ad13f2057409c95b30a1a54943d98a46815b281c00586f306b2014c37b95eb058242a401f87df0d361d1c0568a470cc6096a056c6530b4a1b0a005c00b1491020605d8080801729340298009001602b457680c315162c2c9ca8353178a3d32056c0db0159002e00580db001602b650d81df00a6531c86d8a2c8017) (ReplayFast.packedGroup 6 0x314c09a8c9a806f10a464e8601006e324cb9f874d0fde426420f8c94806f1ba41358d51192a325c87b81190ff20134629403580521c8c00287250dce006c01981e92b16005c13e8761005e180401886e50dd232ac6158c9f191a328c41f8057195e19d42148037194a31c46a88cad195200d487b81190ff23154026c7552c2900de30080050dca107c65384bd213248043fb812f03e20c8c17a935a806b001437386e9025e04d42528c54805300c400286e7006a07a40de90e3048e481c028804d005232ac6158c49194a315424a84431ace04d46564029806a06f4903804d00a200a437381e9048e438c017801b00621b9401b8221042a32646228c9318a632748f1849508864b6c6b38c95026a1adc30d8ce0806f00c401a90e3037a481c02880290dce07a4123802f00361b9461b8c29183e30c402b86b723c6125461e8c3f25b6186c6194035803600ce019803500ce309a01ac21b28ed00ce0028c2b006a31f2017c01b000a1b9c372866d183a30f40738cae8037001437386e5003619b460e92dd187a32bc04380050dce1c9439181bb00a9006e01780370062013c01b806f003600bc01886e703d200cc30e808680671b9c0f4803280df00bc01b80310c4618ac66c86b719c9006e01780370062006c027cc3d0c3a30fc35b8c36803700bc01b80310036333c668861d0d6e334a00dc02f006e00c400d861d169a002c236804f010d006e123802f0c0200c4373806f00ea022c66690990fe21d648f1821b189e006c645408b8d6e00ba03ac005107e1b9466d8cc70996480409780f3197501be02780338066086c64240338d6e086c645402f800a00c43008037185632bc3118ca70c3a32c4655802f18923cec3688723194600cc6528d510d0900ce06986e5240204bc079402f800a32bc65580d3006631f401784370dce1c9438e86e50dd21c8c0458281001e12cc24c84891ec6024403a82a12d7205740ce806e812302446f5875a8067001437386e5009e380400d81e9194a00a46248247006500de0028037185600c4655844f001618ec3598cb10c5611b4002804f019100de1108036809f0144700403780621ae461b4031817e00dc018863b08de107c0274037818e00dc01880050442032610f8c7c818f00dc0638c351aa2126c06440c7806202fc22b863b2e46031c01b80c9984e00146158c1f049e1c8c39282810dca05444f340c7817e115c61983b7098600dc6138005185612242548c1f27ae1d5c3f18476817f035c0184093800a01d46248c430492311a027d72100631b3c369803109a20322018c0370062032c6434031818e00dc0028031009e001463e8067842a31e2027c21b006b08446464031806e013c01a80c7017e024c0668463006210a403381c320e6034407d874d0fde32dc2098cb481f70014ba38c6d043631a2068c0e92681019e153846308520014392872304f203443a6806708525d1c00286e70dca1c8c10d8c6d02ee484c2598139001d034623187ef01a210a46418413190103463f78429000a086c6538413194903366448005019902fe0638037000a02fc3008c0c8193134c2a140c7806a34348728c2c809f00dc37386e50cea30f46448cdf009e058201ec62b253e00942134035807a180401b8093006a10a40638c271912320c231803119020324033c00518fa0344372821500ce31e40978c7f01e70c2419140c7806a10a4049803d0c02001436786d3018e30ac61e8c2f1866118c02c8c310766083c614861d187e132c208907b0a86001461584d301e607049b18c25183e05e49098d0d04064542079c4d30dd21c8c0b4816d184a308c0748fc30b6e03ec2b685031a1a355425a40c78126001409b8035000a031c23180cd843632ba063c03d012600d4065800508de031c10d8ca4818f00bc2148601000a0ecc10d82111946323430e8cb1099610443fc87552e8e31b406680c7022e05243e240cd89960014900813518aa03cc41e40cb800a30e410d8cac806b024c01b86e70dca002c06687450016001437386e902c230ac6178c33051201642168c3107fe126c2548489186a307c26180350196093c7ff816902e230947f18c3a82c3002c002843b026f086c65340cd984e320c21d8c86812700f404986e70dca5b42049cc3d19be107c027c7250e3a1c8c0058093019a013c094c67114e9045e3388c54818f001406880c7189100f601b8005181a045a018c031186200f46134117987a02fe65780878436322201bc0bf006d015e0028219042e30aa01bc0370dce1b9460e8037010e107c31d846e806f021c00286e70e4a1c74391803708ba30f4657805714ea4834073c2151939015e043803708ba344201bc08701b600dc2374055ab1607a201bc6e70ec21ba4a1986e50dce015c0f48761000a1c9438e8723006e315402a832122a60eac10a817b18a501560028c550612085462940378dca1b9c02b866d0ec24bc404380050e4a1c743698037064e425c1d594cd0b6e015201bc6e50dce015c33686010dce07a4002814301ce0c2401b8c93042a3292073c0050e4a1c74372872306420eac0bd867101cd00de0028309006e039e64d8215195900de18482f502861b9c0f48247000a14940738c6d191a00dc3a6874f0f1a1d649ad9467193e438c62440e782861ba418b8309060e08545188c9106fe31aa06dcc390dce)) (q (ReplayFast.packedGroup 6 0x40acae480c2809f01d406489df00de297445381ff10ca1f845388055009e06b412995288193027c32e80c3176e075417f407580aa01d451940c78cba0d8203ac06f00ea5c4a061d03100df01bc026870300aa004402a80878bba03da037cbb700aa019c0378b0f167e251c84381cf0cba1c1c42d88610f561d1c04395c1059e2a42043d74100df2edc033895514d6421c0e7865d0e0e216c8208bfa80cf04bc033800b010e030c037919102a203e4535406f93ee01bc0618067010e2edc0058a6b14ba153ca5781cf0141030e033800b0186031c8c89030818f5d04061c0870cba019c00580c323222c9a061c087012a29c4a9389df03fe21943f0885b2082027c5db8a5d00de422c17982ef05ba54a204fc0551465021e0438a6f13be019c538800b009a412453686f100aa28cc4fb869d057e297c01f8a6b141a024e3348286810f019c005804d14de4124538812f00aa0f745358a3314da18f4378869d010e28841ab8cbf013e4b4a043c00514de013439a834d24b9019e033842913ee29bc5db85570e12216c40a808700de2974a57930f039e013c3658529079a0f4c9df8a6a810f019c5378bb70aae1c2442d904113ee04bc9209335020a59cc8138a0c80cf0134a2c806714da015451989f7025e0c7c75182c1022a01bc52e8a710a9a1a7471c96a91cad019e02a8a3313ee013439a9669051629aa026c0552a2a54640338a2114e20d5c0268a6f138e3b549ca81cf14d629b43319438809b019c5348a2114e20d5c026803114da41f42a88547001629740918095036629aa033c30b00aa28cc506806714de01d637783d90fba0b04ae78a7080cf0154519830b141a27dc5348a7106b2420403387b3039e277c4e18a6a80cf27dc02a8a3303aa033c535858314a23a2c00582a30cbe0b6a02ac08714d2030c03a806714e2015432e809302a2073c980815b1441024e0028055018e1a546e28ea3012601d4033805501de07fa063c05502b6030c049805500ea019c0ff885b2082031c56e96111755031e061809300ea019c32e8e410f69030e02a80bf9d4640c2056c00523dd024e02a80919d460574046c0051811022e0ee892681134bbcb3585cd0a1655446ab408780aa4a0402a807500ce197453885a12a2e07fc42c8fab10c21d1c0ae948d0a0e445c453850b221629b4082830c80eb40ec02a406f820e2972033d2151d460156004805514dd015e34b836e80ab001402a8a710dd6015c0ae9713009e1a541ec8dc50f9621cc18c952880af0154538806700ae002a033c65d249a4644082839b039e055202bc05500ae548cb8d40578cb601540bf95232e81015604a8a6a80a71ce417b405183b258aa027d43114b901365108a692146255201bcd3523222d9201ac5db0042005c85987bd06a100ce17a8095146e0bd404a8a7f0cba1bbc38388650fc24daa018c64523fd00aeb5c97188037191c32d8a80800b00c400d871d006a11a400281410b860592002c01b0da200cc018803508c21b3c37286e7000a1c8c234866d0c7203fc01b8725223212dc140800f00560e0c18480c2806b00c4026803300361b9c392871d0dca1ba4391804f022a00d422f94df183a04a201ac033000a1b9c37280350066343c018404f806600c400d86e70da21b3c3728145028233040b28c1d20ea319a01bc0310066006c00286e70dca119c22d846529be00d660e803680631b9c372975517d200c400d80351b220134392871d0e4604a201ac00b009a1b9c372804f006a5d545f48ccb087e3362027c0330016013437386e52eaa537c1188cd108663362026c6e70dca56440198ce1000a32b400d804d08d21adc66a404d806633840028cad0d6a337a01bcce5195e1adc66c403380361c8c3928033006e1b9c0f48043240e0014849822e806f013433880370066006c00286e70e4a1b943918c870966424c140404d806e00cc00d81450036001437387250dca1ba43919119022a0a0405640378066006c01b814d01c2001437387250dca1c8c026804f0cba131488c9171064e0e0c25b846919bd013e019801b15c600da026c04d0066006c01b814d00a2475c027976e80a30134019801b006e44a40a680050d9e1c9439186d3011205d42a1828104f2137c1529212809f006c36786d30e82475a026c69b0b0e013432e8c60809b001439287230066006c01b912901c205e48368279029a1ba4026804f225a024a027c9710a9e2b6a026c04d003600dc83c8c5e809b00cc00d8037225203840bc906d0b0e0534026869b0ce21d2a026c0050e4a1c8c13c86e90ce232b46438ca1049225c456d8107153500de374869b006e161c026865d18c2013c4a0404d8066006c37387250e3a1b94391804d001601440a5865b0cea29d2028c01b0e4636a41198150809b00dc2c386e900661a6c00d87250e3a1c8c0268c5f009e197453a8c6108d2170c490404f8066051400d404d80361ba40a58114806f059438e85be806700cc0b2403580361b9c3749738806700cc38e85c300360384701403380361b9c36886cf0dca00c4234845f1982014c00d803108d2330408982a9011a13ca018c6e70dca19d437286e7234500be21f800a805319740ff87ff08a5006e014802f003600c4019803501b61c8c00287250dce07a4ac5801704fa1d8437286e9107e088410a8c99193a19d401b812f094a) (q (ReplayFast.packedGroup 6 0x24d485441bb8bea002c34782cb04ba06ec6f6918081471c0c190807d0016198434780790186174c7b285f50146394c53c961e837758c49ea860680f32eec03c407d8b9601f416981bb265d07be8fc803e83db1c0c0f790a5128d06a60d4815c832b2d4c00541298bda4b9c828812881af164c97485131cf902ee030902a812b1a4c13c819504fd018604a8ea300c101ae082815c80c32674ae4806b0e06018405d81530e7605a205fd2f125f102ee04a923b017d018604a806b03ae27e434c80bb03fe21843a38a01045a27f406b80611d3a002c34d84e9070d021e751923b03d901ae32e8211010e01aa108c5dd2821021e108869b010e025432e81ff10b61eac41885dd070607642f185c5253208a4aac4211812a19740ff88610e8e56020f9c017003209140c841f1951a2c3457e9567165d011e6b891910a1a55b402341ed8cba0c0a0efc2f516aa2e820edc3cf0015075e34c810483a7054c07941c9a27200fa0e2c57d29e1070616095a1215106d668985671b0906ce413846b0015067627885c2800b0014168419b800a09a20c2c0050309065e0028b7083270014158418b800a075a0bfc00517b105ee00295dc82f300145d44177800a49720bac0051f9505be002888082db0014bbe4169800a44020b2c005254d0476002811c82c7001481b4161800a37120aac0052a25053e00294d0829b001444b414b800a5a420a0c0052d1d04e60029604826f0014abf4135800a4d22094c0052c69049e00295f482330014a0f4117800a4ca2089c0052441041600290028203001482540ff800a4d8207dc00525ad03e60028ff681ef00147ef40f3800a1ca206dc0050dc5033e50f810713d9028e03c8fdd01b61c0c0058f650bea3f9c7a786731ebe10ac7aa861b0ecd0106002800b01b601e42fa860709a217b402b9571029e066c0d08fcf22221f54977933f0ae613c45fc81530482010494d40578e06036c03c80130016198419180570146033c0e78ba51291033e0028da9001601940838d7719fe17b433986fd25a1028e06780791b521c0c191800b2b36251a02bc0cf00f21c0c191800b0146251c032805681471c0c009800b019e01e46d48323039e566c33080a2819f002c03c865b0026073c2ab854b12e6028e5d2898080af36a46ba401380f2004c6d480790026010c02b80db0016196c9778511014600342fa936d0c4d028e0a5852e80af01e40de80db0ba20094009868f2cf6015c0c883f71555015e0098079037e1c0c28680cf000a184c339401380f2036c00980a301e6015c0b7924081e7490403c80f3002605ba079c7030022028a066c5210021028e051801300f2073c0798ab68147004c03c80db0e0600141fb91b30b9a19cc051917d1ae60daa051c12507ee35c490880f901ed004e06d95230d7e036c03c91cd0bea004c32e84fd001635dc7b0844d1ec9004e00280db00f247342fa83e90bde17dc009870301464bbc07d8e550a1a16547fb83211ffa0332051c00501b601e48e685f50bee004c02b8739034642f46e280a3160e22ec2808e5501d606ec17840fba5de06440de8e548027036c00b801300320ff475240f9800a21f47fe850b056503be856897d0e0d01e6002800b01b619742e681d303322e441f3869504ae50e497780ef2a9601e407c87d90a9605748568dc510ca28c4b8982b9206103e60cc92ef0b9a50e434a825703a62e441f3954b00f206b432e870b01f22d9203cc005167201e469082430a32184a07cc0050b9a074c0cc869504ae4bbc32e815d1b8a03e45848a3d167201e481182430a3103e643287e110c21d1c2e681d303321974aba95430d363f84b8983590fb103be06d85cd03a606640ae923b01b617340e980f90cba1f6407790ac81f3002c06d85cd03a606645c883e70d2a095ca1c92ef01f203fc2a58bdd0cba03ec85640ff81b619742e681d30e162e440cc92ef28721a5412b83e701f200fc2be80fb90ca0574b8990310fb2246415c8a3081f3001459c80791a4208e430c80270a323d9c080923e81ef002c1918606819b002c06780cc81e7002c2ab895681cf0f5400540db812a031e06380331421034e2be8b34818f002c06980c701ce0254b5780db10b641049a990271421039e06380d3012a1c0c00580e70aae0b9c4c28105024e0d82073c0d32d8e025450840dba0723e9a063c095018e039c0699241020a4f0450840c7818e039c04a80db01a6002c2a89251020a197491d862c81cf031c07a815c818f0254815809501a6490408280c71421036e1c18095011a034c005815d01ce036c5c140e781ce034c046815d012a28440058551257e40e2073c00b01a602340ae809516f2036e330973281af15ec01f40d3812a27ea068c3210019033e0678703001a051419140cf8cb6002a066c943087a10e42288d6e81971734347816728724bbc2408fe1093a06f428c8b7f24650326298829881871a3c1c8802a813f047c43f4075851e4e62033c6530116503a02ac6530509013e44d815c809b1394005403f809e29bc033804d2b46283404f8a7106b200fc16b804d0e6a01548bb8381272e1f743ef85870f821d1c2dd901909c6084c36140558582027a01fc005013e0b04033804d009e2d04ad18af10e6a238c02a8a710de600fcba090310d36581c01a910080cf019c4aa406f87a6002a027c06f009e) (ReplayFast.packedGroup 6 0x24400040298062003c349800d010202940f187030b9a0944977800103fe216c3e4966b02a605bc5be833d05aa00a401f84090afe08a45978afd2bfa2c32018c00f000206c40ae4029a5de176413640018002280200cc693010100060149741001a00044fe96a113d50006007801901920034014815128761a4c381826f15fa2c14000864b18220c84430834f0e8e05d427389f8803300a40a881cf001e1a4c006806116962bd43b080192d420abc58190ab04765304024867f0d1100a6007800d00c200a40188b4b15ea2d3c29896a1160500c6007800d0b9a040a014c00f001a1c0c01f802925de5e5ca8c89190cba02940d683210592073c000886500d209bc3f090a906ae28d2014c061018e4644069401fa9924294501400f801a0184014800f003e2a54ac28b4a803f003c01b800d0e06173459c801f2061003e014800f0062504432e800d00c24c045d2804b2b0a2a940ad8ab280972e040ad8bb4806300dc014800f06fa197400682c910c21d1c41c879b10b641043d587030b9a029459c801f039e00fc9808159174a0bb417986c91c9204bc0188aa702b62ad2018c65d0062525c34e860b02e21624041805903ee0d8c3e981890586089c9bf86c0806f05440e781fb0cba003416488610e8e216c3d5803702b2274201bc151039e00a432e930103f61a3c007800d059221843a3885b0f5605645d280370b0627840b089d4806f2abc0ad8aa08053197400682c910c21d1c42d87ab005202940e7815913d100a60308a7e803f4644014400f8cba0034164885b0f561c0c00788610e8e02940e781590b9a007c88f8b65006e00a6339969a803f3b3469a850d29ea4384b3d869b255a1af200cc64b03f2433c608400d801a00a400c400d80f20034030801f018e049434885d3061e00a438186fd083e3eec357804b09ea014c007407980520034381800f0d220584025c00d00c2007c14880c68053012cb3c869b0476174c31090f5069a1a4c0068061003e031c37e841f00f200a469d9311033618ec157953314fd01e62e9804b0c420d34497800d00c2007c063847f00f20fbc0eb954b1651012e349804b069e05d403cc00d00c2007c02bc209018d013e34985d3046a58c435782ac8097003400f8061153a012c34d922500c22f5432e94ec80971bf42e9801f28d65ae40068061018e107c31c401f801a012c0fd800d0616007c16f869300960b540ff88650fc2216c8208105009e06bc176404f80c22d3c58987331605012e00f82e305be1b8485a800d0176174c187801f05c60b8437080aa8053036c87a8621078e0d34310823b029d007e00f802900ae012c2e9804e80af174c18780b3017a08d4562404b803e00a40a985d30dfe075c348830f113604dc09c800d0e06015cb1d8201023a0fbc04c8675025613c4bc784b72d32012c04a85d301b64df429a928880af174c09a813903ae015c095837680af08ec674919e8053007c2e9889b02ba0034043401f8ba604d444d800d079100660fd800d8ba61c0c977868f001a1bfcb3580a90052066400c889b026e036c09a8b7d248606449bd90e1011a07cc00f815b2c710066014800d03fe216c820868f25de02a42e982df0032048c0cc81cf00161a3c381820503da0c9c2ab959a8033003417080290332174c37f868f25de02a403c80191232079a00cc2df05aa1b840cc81cf001607fc43287e110c21d1c42d90410f5659ac32e868f00324cd4128816500ae01f439c8a9f05da40c203ec199039e0bb40ac81f104e22a2202bc2df1b7a5b340af8b308053003403c868f25de02a42e9805700fa0fec12882570092073ca7284e301120b5409584f1011a102c091800b03fe216c82082ed128e25cc032802881131bfc34792ef0ba6022406d408d8ba61abc1019498811313e437f85d3025614e42788ac51b7e09047dd407d801a01e403e868f25de02a4b358089011a2e44a398fa102f2009c0e6853925de2e447d08267047e1a3c054800b0ba605543408123025614dc10284f12f1e492c86f8264811b01f4b3592ef0ba617d404682e11dce067caf8408d8d1e4bbc054807d0bea2aac0b681bd111a59ec30d81b3025613c203ec68f25de174ca1c91b302ce56fc057818302f101e6977800d2cd601e48d98a5302b901e603e819900f20234a7b815c811b01f40cc8079008617d434792ef001a02a49bd84fd036501e603e81990d1e4bbc00680a90ba606a403c81290349022630e8201155101f6006805702b901e6828947280af1a3c1c48088801b01f4009815d001a1ce40c5868f00f2174c061807d001a01042fa80572422414404681bd21c6028c09284b502c21a0417494ef02fe4dc2051c68f00f206f402b81a30e72028c91a8161256e03042df8593090d028e0b08f82811b1a3c03c905100fa003402b967b2302474c357808d01ea121a046c1a30e724bbc2aa8bb90339010602b81a30e72004c34791b302ce0234172960b0802126c2e1400d80fa002c33080c30d1e174c381832101460104006897f1aee29e42268f60808301f4009800b0d1e1984051854b01de21943f088610f361c0c1908079039e174c2fa81bb008259ec30d8f4b0c0e089c8488211157501062fa801300161a3c330854b01de21943f08703064206f4871821121c2211455d804300824c9a108c0130016152c51887032156)))) (q (q (ReplayFast.packedGroup 6 0x1fe023807f1afd02f67b68d7900ea3daa05dc05b24cd02e60ee8a36816f02641de40af81320572055c15302ed02a673d8f990ace3e5201ecd071c9600f472740998002026492040a394fe28449cb8a3681433afc04fc03f1a55026675186f90142105c04f80990012142cb7d831f10be19bc30a82548143028406c80a102a60434087850b013e026437c80091d4602a405f80ab2936402409092e50e3e053405191cd015e450c6f48d8304f502be82981530df2142c8fb81930232143c5b140ab8012026405080a9017e108c9d7810f0a161be480492e510be1c7c96c861b2e3102a6087809f013240240db40a59b2e159c6ce40a3818203fc217401b9bb2233403a801a8143028409f94588143028c04c9411014204fc04c81e9057a3ad2051c0090595028609e809903d2043404f86f91d46142c05180a1014a03fc08080b90156477a052c13f270d028e04c81e9013e002405193871a72052401f8d1d1a5616d455e40a3821e142c04f86f91d46050407f810101724ebc21190091d92020c5fb40a1827e3b2a04fd1cd03ea026437c81e900120b2c2858ea3013e3fb442f814108ce4e1a04fc13f0df200247518417239a116418f885e8133027c04c86d90df23a8c28593fe813f026437c8ea32cd2198c2e581b90e3e49049ac85f90bf637c491640998df2002404c96690cc6172c38f8721248209642fd92f725cd026628595230df2473492096fb07d2043480492e510be1c7c39085f50132002475191cd0a164904b7d86f92012217c0a085f5027a385204cd753032e009a04bc037009a1b0a007d051001d004600889aa812b033c4a540919b4e366468d408d8c763074b4b86fb0c92194c5c04089899e50ba005c4550015021e206800a810710cc005408189d6002a03fc431001501de21b800a80eb10ec005406b8886002a02fc05f0015018e031800a80cb113c0054061888e002a02cc4390015015e032800a80a71104005404b8892002a024c54d0015011e216800a80831114005403f889a002a01ec451001500e62a2800a806f197c00540338ac6167a018c481007d00a62c9803e8047144c01f401f89be00f2009c30f0f7900462ee89a4801b078497d869b2e3208a47ce80dd2f021eb2000c00100964cd4006850f00820044aa58f868023012c023800d000200a400886fd0a161a442e980cd02c900460258047001a48ec01180410a1e000437e91cd0a164cd49208fbd0942128c15a85d3024e058c00980ab0de6044407d90bd0d125824018869b065200ca006c00d00021bf40258047239a142c99a924100b24bacb8791e9090a174c09381192c7d00360258047239a00041fb8059282a4bac92240018096011c008805925d614349209335166247a42c9800d227a33748e387210002486c91192632a96090c1d1809f01fa59ea00dc06b003637841248de6803701dc788400180c200042e380110046016402580470d3a006c00f800b19ae014a00fc50d006e0d4c975852d2df60f341f0954b17461f5c2c384e30b761c8404f401b8022000402580590a1a008c03080470a5e14b41e68ba30fae161c271811b28450046025952300964644005801100c200042e3864100663a8c00f80ed0025004602580470036075c008401b803601840258059004600e4024800b17c2212c4188f5b01920002024c50d25d60e2c29680012df60f84b7980368073011c00d804b00b21434011806100920d4c01c80530a5a5bec03f405398020004030800b00ea161cacf4039808e00e402540498a1a00dc00080399232004201bd231105d006e030804b008e012402c92eb0052008c00d838b000214840188c1d06ae00e200dc00b009200a402380531232018437880370062006c34e84e50b61014e02c963f00950126014804b004646440058061009250b4000828f2eba3a8c009404b80a6011c91d805680930124a91805707da3aaa024d52300ae19cc0654047808e012c024956102b9011e024815d009602048c8850d25d614c491f80b7012e0cbc0234081800201240ae804b0052007c8c8800b0cb207741398f0e80fb19440054079822a06acb8b93531c1101ae7568dd704963aea000c00114f901a6000823680c30004540405980025e6a02bc0012429014e000901c80970004a8d40498002540a020c001116d00de0008a58806700044f34031800228ea014c0011451008e0008a84803f00044ff401380022852007c69507ce04ea006c02500462f2a000c00d001e00a400c801f0002004c0d8800e8003000400f800b0cc2003c34980290b9a003401887030ce6057492b8041246a2ddc068912f1455000600f803102a2073c000800d03fe216c82090a502ba3de4a94401f8066003c0148693001a0204018815103c6073c2e682510002197401b82c9007e216c06b9041003d00de0078693001a00a4040803102a2073c000865d0592216c82090a50afe2872019c209001d00c601480310142003c97780f116fa17340d6928f0c76073c000800d0592216c820966b003d00c600687030ce6002c33080290b9a00040078693001a50e41ca81cf01022ce4164803f10b615f48209601031a007a014c061001e00a45088033000200c40eb92ff02a100c6030800f00ae00a600781b10cba1a4c00680610e06048c08a93530cda38f40358326800301844fd800f0052) (q (ReplayFast.packedGroup 6 0x552c08f4005803e03b401280170806006c38f8005036613f4b6d8537003e03b40128017080600140d980df01d6008c03f81210056045c08080fb01f214b40dc8277006a347402d837f02b5001600d87270e3e007c00e8021002e414c0908025279e00cc27e96db0a6a052c0148117000a1a32019c099003600ac7c8815c8047048400d871f01360c1c0a3401b803a008400b90530242009400d8ee70066036c011809901af13e40ae4023804602640e2404b825e05ec0b44033803a008400b9053003e006c0128ee701da026445581b301da14e407b401b806614e400f80ed039206cc07580df0036054c117401b8366037c0758033003e03b4059814700fe012c0b0815f03b2006c0f4805b9a8e34e403a80471a61006eb5c90550035012e0a386e101da0074010801720a602d405880b3004a07a402594992d7205d49d98721014e15acb6d8052809718744f240359abe3ccc03a8f36806702640128017003a0084829812101b6552c00f802b016205ec09682fb025e03ca00fc01d0042005c8298121026a04ac00f810101f218d4b5680d708f1007e0c18121026a1c7c01a86e102560074010801720a602d405880230066007c0e181bd0c6a5ab406b82670d02012a00fc121003a008400b9053003e14e431a401f8162048409a80990dc21c8438f8035028a487c455805b003e5c62025c3c50095016e0a3816500fd00d6058805a805700d4012802b279e01020d0cd81000e05260d2803902b100ae01280b5006a109c074802b01c204f405781a102ce14d408b80d281c304bc044402b804a02d401a8ffd084e008400e8017008a5ab4a5a871f005500d601a80e901c202640d988ab0292371a01ac0af039a02d405980e901c206cc04c88ab0d620074ab2812b006a455a0e6c0e901c206cc07681c9813222aa0e3c12b239e0dd20a4c1b30bea010201ec1491c7e00f20a4c0af007a02240a4815083771a5433741b982b201bc0b040e781ce305a087c11100de076c08741b78256057205dc1a3005a3afa004c009017502e600480b8814700240f54079801201e2049c009014500060498000836b00240ef41b180124ab201ac009006906be155800080e301c400041ad80124bd20d5d669000106a68ad8000834f002423841a584c200020d1c00912c5067e3a18000833b00245ba419b801248aa0ccc0090759065e00490fa83230024861418d80122aea0c5c00921d10626932800082ff4574000417b801215ca0bcc0091a3d05d6004837882e300240d3416f80122d520b6c009133d059e981800082cb0024131416380122f420b0c0091539057e00489a282b7002498f4159801224420aac0092d510546b5e8000829f00248e5414dab4600020a3c0092ba90516004926682835284000413fa676000209ed2e5000104ee004908282730c6c000413780120d4209ac713000104be388800082571cd400041298e1e0002093c70d0001049637d800082471be400041218dee000208ec0091409046e0048a388233002451e4111801228c2087c009179104360048a36820b00244eb410380120dca07fc00906e103f6004894c81eb002458a40f180122c4a077c009134103b6331800081bb199c00040d980120b2a069c009063d033e334800081371c5c000405d80120b2c0f48ebe80b3026c000404590820002021c101028d00f6000803d0082022438880aa807b0024000803d008219a41658e3703d2386c00482c1263d010604c80cf02b900f604c8001011200f47278e4b0086391c03a8d0700824c5c18d91f11c6e011471680590bea2b4a022c0011fb602cc022805d0416198c45540438012010401e8e4f0086341c06c80d3013209ac70d821b21f638da06cc099000200f472786231c5a198c02080431a0e0ee4a7093ba808700041dc8fdb016a47243318099143101060448e4b1c86018468391b5008238dc01e8e4f1c96390c0308d07008e391c7e08e2d008601661078e1a8083390c0448e4b00c2341c0a288ce807b037431d8059008238dc478803c80b3391c02c8e4a808303640208e431f8e18ac10b8e2c81bb390c020c0411c95036635a8e5081af0ee47e380992265000e001800081a7392c03080751c86472472340bf801202fa060c0090002034c0ae8a3114c2035c04980c1030e5af206bc001001228c450593e306b2502c53140d3811a019e004806714610346004831f011102361de808c819b0024115408d93f200de000808d01960224066831b128e015c16089f50092366c4678f3c801700dc16080570d8621343fd89f5009201bc005408d8002032c06686fb05ea1cd48ad82ab011a5af40c391f4819f49bc00040cd93d60324065c00913dd03260008735197102860e381fc810b00240f4810b010a0b2c050803b801207a408580850075031e00085cd0d1e1cd4b34923516ee272c8979302818712dc257909124c606ca060c2c1006e443a02ac05700a901360268b2c817f37cc861403180624812054c0571a110296000800903910246a2c800081130004a2c80ae80cb01f4991400980120002029d54509f900160bd80050111012e04880a900a6019402580a51a2d01967bf85671ced014e0328053036902a6054806500a6362a054cd9d00963e12048c0911cf201ac05440bd8002510c418884b106e1f84141407f817a01fc6bd80611ee1) (ReplayFast.packedGroup 6 0x496c005959d00e24f1a018c09913e900a604c89f50132032c01895a710a605742be87e1274a061c014403180620264ab9403194021a4c34e869b13fa15f4018405180fa0194954805080bf0374020405d808203840554035813200d2014c029000d016e2c3805a802b005417985230a4e3b0487e8f36802b02640ae863b0f7241043a387db0d860e14271801480b70264003815c80b32bdc1ac80f480ab0264533405381320004724404f96964e54078404b869a04ac0bb404380ae359201ec09900022772019c09912a500be09580ac805b2f9ca6440259fd20222011c139011100460948088801b0264044800d008600cc06e8ae301da0ffc0d98623002200940178023005a357c01f8f34805f3c0401f8d4480470224008803301ba2b8c02180ed001a0ffc01182151b0e1adc6c740258112004401980dd15c6010c076800d07fe06cc3118d891e06009410a8f36804b022401980dd15c6003407683ff008606cc311802c8023022401980dd15c6010c076800d07fe06cc3118053004a00440358d65005b03647ec81ad032e4b1c02740118112009401980ed01ba003457180431b36015c0a18010804b00cc07680dd001a010c017803d0a4a0304073400d811200340258032801b02640ae8089004a00cc06e804315c603b409781870b7602b40428587001a00b415e81e901b2015402e402d811204e44e980c902090096044803301ba02640218ae301da04bc0698115017e000405681e91c920094044813901b2068c01680bb00ab027c76040438132010a029c2c1021d01164fa806714c1010e04480e900660374097804309a2011440381d2808b022401992c501ba138c57180ed0c76061c022805503d2014c76080611a550156044804500664b1427180ed0c76061c0f48053006603740748fe301da3b0c75c81571f2e3af40f785671cb605ccb6e4053a21e056a022c033008603b401a81e9011200cc06e92c50c462b8c0228143034501160248d388087022401980dd1fc604844988139011200cc06e819b1fc604bc0b14033813200ca01ac2c1022100ce0908058804b015c6848cfd00920632011c0dd0c360bac0d9401f811202e4a088247039e04e40ee81d1142222b437982d706b20be400f82d914f63a6c97690190d4e1aa40b587bf0f821f243ee8381055e03549f687a12bfa289200fc089017204e40ee8a1128220264530801f14aa1a640d3952f0d365c64b3c82290f8e289200fc48903ba5b5a006c08902724f1c106815a8003022408a819d048e003400f800102ba036415f8023035e015c67e96591b522e42011c1e928223842010c0491c7100060ae8089003e0aec4a381d5001a091c08a80d3004200040f480d91c2100862d08947048e00340ea801f0576045406c8e111b5233f402f81d505e641043ed87b90e8e1ebc15d80970189007e0ae8111003b15f4052400d814600340448ba7003e192412380d9003a0aec0ce921729d205740998131025606bc9178d64803f007415d824726a602743219443106e1f843ce972c803b19244a382bb136a12244a082db24f100360448247033a007c00e894700424d4c329800d0d2226d200fc2bd048e036400f802126a6027432981991d820374024805513e900860769438803f0224123819d003b07a4076805880370264088401793f2152459a4015830e0542004d39f01422f6a003c12b0b7d00160128007000a586c004815d0b7a00540484009800e048c2e8853901b500160048005002e01cc2e88021003a048407681ab17ae1c7c39080d9243e17ec0e596ad037e006c1a081a080371c84081817d027500260928059004a001c076961b02ce0572003c0050012006c003815d025605340b8401b824203b49c14009800a005c03981b32aca1a5490f80ed000e0224097813902e20572003c017000e001400d88ab00e6007c01180330e42009400b801d2a96048c0c080092a7d00ce00d88ab003e001c002801700e6008c85d8179003a008491380450bea060411e402b82223994533401f800e006c45595650d2a0d4c00f8017004a1c84aab80e10395007e00d88ab000e048c09e953f0a6e048c498801e800f001400b801b115601ccab281030046001c0a48032800f006c4558005002e01ccab2869500562f5c90f80d9000d00ae00d88ab006a5592011c02b004600fc0418d7a806b0224097803382f6455a015cd7d1ede01d47ba40239afe01dc7b8401b800a005c03981b2800b001401580e502a202ba009c099036d001604c8013000a19bc0118017003a008491380430bfa001400d8013016a009421381b3006606ec27e96db0e4e00d401280172aae553c0918192808700840ae8035004a005c00e801b037a008405893b32dba029201ac147029a425c0bf4033802e00740109227016a02c438f87210256049c2fe8053202a029ca9f4023aaca035c015801f82a20572009c005004a065400980992ac9004e010801f002e006c00e9227000a02d405986b10025007e00280250392065200dc0410132057400b8025003a006c7738125000a008400f804301f603e4aa4866e803f04ac29b96da8037006c0578099025600ac2e180b1016603fc05a8025000a109c07584f9033e559403f815902be007c0ed82bd0069007e0da816f16dd006e337800580361a44011801b0e4e009400e8017000a))) (q (ReplayFast.packedGroup 5 0x8c00593cb0239002e00880410c7600149fd8011057600140ea80d9008200540054011820a004400181b1002e008c4e98a3f13d1005e04c89dd01b2045402980211289004600389e28017026400840078132001c088800b0d3a001403d88310639004601e80231415002e02a8007800a002c003802328fe026434e86f1000e008c002800b020e077407e80532926161404a8951069a1a640a0815c800f00140058107021207740038a17023a1bc434e94930b0a280c04c8a09023a077403d883702ba16043f087b1025602b44e982bb0189002e7498004800f00142e3864303ba00b4a4081f903ba1bd416b851f0c6e1efc17e40058016001c002800300be2d2a002c099000e0104008803701da23b400b800516a202340268695018617ac1fd83e7030a009a00bc09902ba032c020803701da0b0400b803b0052008c4a38043032e062c0aa80eb220a59ea014c007008200dc0768b510c7600a201dc04100a200de00589fa801300240aa88cf1b4900267a08aff1ac9001e300801701960b04020803f000e033c01b803b1e821a3c004403b813201040678197031606b4881829b000a081a003c0cb0c9202dc4fc860100162d3c027800706ae00ec54a40378082032c1608601002e19bc0258ee503f21a3c2e6803715f2008c4a38205008500de04c8041002e032c160803f1e82180433780b713f21a3c0478f39010e031c60d8f2f0d023c54324800706ba0a3403180811aca00dc028cfe71f8a2e42025c03f0c02005c0aa8f0d2cf6062c0cb9105019a038c258403f8082032c16080b713f204ac300801700161a6c34e8b4f019e1a3c2e680c72cf6498c96e803f2c62053c0c885c2807f3b943048f38806319bc020401794020174020801701da032c0188023150e026401880230082005c07680cf0c7600fc59b8029007227e201fc0cb008218ec00380ae8063026402e80170196010407680cf0c76251c72c8049151e001c59b401781320174020863b0016032c5a78a95166a00c401189470092005c06e8007169500c602e800b152a2d3c02080cb15ea01b434e8b4b0b4600c201dc04b160500c604c80e101960aec005800d01da06a45a78b35009201c457a805b272d00a6065805915ee070427180c8800f0aec378869d24f253a44248187000e3eac923400b8196010431d8029001600c406e8a9b16a202f40574031806201bc065800b00520b04020863b0bba00ec0858a9b2b3a00fc028400b8062002c057858500c2364c4fe40618bba01043378029152e2a349518587027d002e04c815d013200c402080e1035201bc00680cb00520b0431d85dd0b42054400384e30b0e) (q (ReplayFast.packedGroup 4 0x41c0578041031238fc05440259ce24322010c09900cd004e0099156803f004c01240198132591a00bc0132611004604c8ba6801b0264531400b813226fa004c0991825001e04c8041001200c4008800700464d4c4ac811500f2062405440078132001c160800d02ba004c00540118132004c003800900620b040068a61009200e44ac8a730046002e2df8587012500260188013013202bc0038005001a170c271804503ba010431d806f15bd001e04c8041021a0444003806f01ba000408d4007800a0434020863b03ba179c41b87bb01320774b9882f302da008c08e400180260024000800b05ea001c34b811902260594a054007800e0042005c00700160046004810c8017026400180090222180408e802301fa028c08a811900ae012434e8d0915fe395a004c0010012008c0058011142e001400080090046002c300830100320592008c0130d2e4e540898164801700240118007000a002c508801f2101002e0038a7e801300240688001000e29fc9ca835306ae2f145124009813200240ae801d0065002600480d10026026400180490002180402a802b06ae287c05681e480130264020800100060014300800b00ae02bc0c481151a12041c90b80350011002e00980990d2e257c9ca835712960d3405680688003026400280110002) (ReplayFast.packedGroup 3 0xe017c00080af0016000c00d8009000a008404584e30fb6063c0a8400b803a02ba001c003000f001c02080ed0002046c000800b000e010407680188017002c0118007008203b4000800d150600041ac8a12801b02bc00386950016008c160800d0022050402080ed001e071c06c801302f20cd48b4967a802702bc7978f2d008e01d4795801f1ab9004609b8012801b001c0a98016801702bc003804101da0014000800d01de273c1608015001626dc017894b00220092005c001000e0104076800d0b0a002a00ac001000a03bc160800b008203644b681d500290036003804101da00040068049000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36626 : (runProg 6 (evenMask 217) (s36626,get4 s36626 0) p36626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h56 h64 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),Z958,Z958⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨Z2613,Z7070,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3996,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R Z5049 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1905 117),Z6370,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),(R Z7407 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4383,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5333 u90 90),Z1369,Z1369⟩,⟨(R Z2079 u120 120),Z6739,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7607,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4803,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6854,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3449,Z7806,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),(R (R Z4971 u14 14) u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u107 Z1802 107),Z5958,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2648,Z7095,Z2648,Z2648⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4083 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),Z5211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1956,(R Z6478 u108 108),Z1956,Z1956⟩,⟨(R u56 Z2832 56),(R Z7491 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4487,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5358 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2147 46),Z6782,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3203 126),(R Z7690 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z802,Z4833,Z802,Z802⟩,⟨Z1651,(R Z5541 u127 127),Z1651,Z1651⟩,⟨Z2454,(R Z6878 u108 108),Z2454,Z2454⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1064 117),(R (R Z4992 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1830,Z6030,Z1830,Z1830⟩,⟨Z2669,Z7145,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z332 71),Z4199,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5242,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u7 Z1987 7),(R Z6562 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7518 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u75 Z577 75),Z4704,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1495 u125 125),(R Z5395 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z6808 u28 28),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3326,(R Z7729 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),Z4866,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5596,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u110 110),(R Z6897 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3575⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3862,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1106,(R (R Z5015 u14 14) u78 78),Z1106,Z1106⟩,⟨Z1854,Z6158,Z1854,Z1854⟩,⟨(R u20 Z2686 20),Z7320,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4283 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),(R Z6698 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7581,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4768 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1568,Z5432,Z1568,Z1568⟩,⟨Z2268,Z6832,Z2268,Z2268⟩,⟨Z3382,(R Z7761 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z882,(R (R Z4930 u14 14) u78 78),Z882,Z882⟩,⟨Z1740,(R Z5671 u127 127),Z1740,Z1740⟩,⟨(R (R Z2581 u54 54) u58 58),Z6975,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4955 u14 14) u78 78),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1764,(R Z5767 u127 127),Z1764,Z1764⟩,⟨Z2632,(R Z7078 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4056 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7430 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z460,Z4399,Z460,Z460⟩,⟨(R u75 Z1375 75),(R (R Z5339 u90 90) u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2083,(R Z6744 u108 108),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7623 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z765,(R Z4812 u127 127),Z765,Z765⟩,⟨Z1634,Z5509,Z1634,Z1634⟩,⟨Z2415,(R Z6859 u108 108),Z2415,Z2415⟩,⟨Z3472,(R Z7812 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1023,(R (R Z4977 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨Z2655,Z7099,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4095 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5221 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,⟨Z2843,Z7499,Z2843,Z2843⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4567,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1447,(R Z5365 u90 90),Z1447,Z1447⟩,⟨(R Z2160 u58 58),Z6794,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7696 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z806 u78 78),Z4842,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1655,Z5559,Z1655,Z1655⟩,⟨Z2459,Z6885,Z2459,Z2459⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z4997 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1834,Z6058,Z1834,Z1834⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7158,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4229,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5248,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6614 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7524 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z584,(R (R Z4736 u14 14) u78 78),Z584,Z584⟩,⟨(R Z1499 u125 125),(R (R Z5402 u90 90) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2255,Z6813,Z2255,Z2255⟩,⟨Z3339,(R Z7739 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),Z4887,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z6920,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3591⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,⟨Z1112,(R (R Z5029 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1863,Z6294,Z1863,Z1863⟩,⟨Z2706,(R Z7333 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z369 71),(R Z4291 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),(R Z5313 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2047 56),Z6717,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7586,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4777,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,Z5441,Z1581,Z1581⟩,⟨Z2332,Z6837,Z2332,Z2332⟩,⟨Z3388,(R Z7766 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4936 u14 14) u78 78) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1746,Z5696,Z1746,Z1746⟩,⟨Z2587,(R Z6988 u108 108),Z2587,Z2587⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R (R Z4960 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1788,(R Z5773 u127 127),Z1788,Z1788⟩,⟨Z2638,Z7084,Z2638,Z2638⟩⟩,⟨⟨Z270,(R (R Z4063 u14 14) u78 78),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5200 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,Z6414,Z1931,Z1931⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7451 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4420 u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u75 Z1384 75),(R Z5345 u90 90),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u121 Z2119 121),Z6767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,Z7636,Z3115,Z3115⟩⟩,⟨⟨(R Z780 u14 14),Z4818,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1640,Z5515,Z1640,Z1640⟩,⟨(R Z2427 u43 43),Z6864,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,Z7825,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u53 53),(R (R Z4981 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨Z2661,Z7112,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4100 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1183 20),Z5228,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z1972 u110 110),Z6530,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7507,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z557,Z4644,Z557,Z557⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5374 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2187 u110 110),Z6798,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7703,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z810 u78 78),Z4849,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u46 Z2467 46),Z6889,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R (R Z5004 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1838,Z6114,Z1838,Z1838⟩,⟨(R u56 Z2678 56),Z7166,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4245,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5266,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2010 71),Z6646,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7547,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R (R Z4740 u14 14) u78 78),Z599,Z599⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5411 u90 90) u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2259,Z6817,Z2259,Z2259⟩,⟨Z3353,(R Z7746 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1724,(R Z5631 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z6942 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3608⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3882,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1116,(R (R (R Z5035 u14 14) u78 78) u127 127),Z1116,Z1116⟩,⟨(R Z1869 u108 108),Z6330,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2716 u84 84),(R (R Z7358 u28 28) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4312 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5319 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2058,(R Z6727 u108 108),Z2058,Z2058⟩,⟨(R u57 Z3029 57),(R Z7591 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4783 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,Z5466,Z1600,Z1600⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6842 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3415,(R Z7778 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4940 u14 14) u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨Z2598,(R Z7005 u108 108),Z2598,Z2598⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R (R Z4966 u14 14) u78 78),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u107 Z1793 107),(R Z5782 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2644,Z7088,Z2644,Z2644⟩⟩,⟨⟨Z292,(R (R Z4071 u14 14) u78 78),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z5206 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z1942 46),Z6430,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z2818 126),Z7465,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4452,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1427,(R Z5352 u90 90),Z1427,Z1427⟩,⟨(R u121 Z2126 121),(R Z6775 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3121 u108 108),(R Z7650 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z784 u14 14),Z4824,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1644,Z5525,Z1644,Z1644⟩,⟨(R u107 Z2432 107),Z6872,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3510,Z7846,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1056 117),(R (R Z4986 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1826,(R Z6014 u108 108),Z1826,Z1826⟩,⟨Z2665,(R Z7124 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1191 56),Z5235,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1977,(R Z6546 u28 28),Z1977,Z1977⟩,⟨(R u56 Z2897 56),Z7514,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4676,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1484,(R Z5380 u90 90),Z1484,Z1484⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6802 u108 108),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3306 126),(R Z7714 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4857,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5580 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,Z6893,Z2500,Z2500⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5010 u14 14) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,⟨(R u20 Z2682 20),(R Z7303 u108 108),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4260 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),Z6682,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z638,(R (R Z4745 u14 14) u78 78),Z638,Z638⟩,⟨Z1560,Z5424,Z1560,Z1560⟩,⟨(R Z2263 u43 43),Z6826,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4925 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1735,Z5653,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6955 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩⟩,⟨⟨⟨Z194,(R (R Z3898 u14 14) u78 78),Z194,Z194⟩,⟨Z1124,(R (R (R Z5041 u14 14) u78 78) u127 127),Z1124,Z1124⟩,⟨(R Z1897 u53 53),Z6350,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2748 117),Z7375,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4372,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5326 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,Z6735,Z2071,Z2071⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7595 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4793 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),Z5488,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2347 u125 125),Z6848,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7798,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1756,(R Z5731 u127 127),Z1756,Z1756⟩,⟨Z2607,Z7055,Z2607,Z2607⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R Z4952 u14 14) u78 78),Z961,Z961⟩,⟨Z1761,Z5741,Z1761,Z1761⟩,⟨Z2619,Z7073,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3997,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1129,Z1129⟩,⟨(R u117 Z1911 117),Z6374,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z7412,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4391,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1370 75),(R Z5334 u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2080 u120 120),Z6740,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,(R Z7608 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4806,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5498 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6856,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3469,(R Z7808 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4972 u14 14) u78 78),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u107 Z1805 107),Z5966,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2649,Z7096,Z2649,Z2649⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4084 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1169 71),Z5212,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,(R Z6494 u28 28),Z1957,Z1957⟩,⟨(R u56 Z2833 56),Z7494,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4511 u127 127),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5361 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u46 Z2149 46),(R Z6789 u108 108),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3204 126),(R Z7692 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z803,(R Z4837 u127 127),Z803,Z803⟩,⟨Z1652,Z5544,Z1652,Z1652⟩,⟨(R u46 Z2455 46),(R Z6879 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1067 117),(R (R Z4994 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨(R u20 Z2670 20),Z7147,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4208,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5245,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u7 Z1990 7),(R Z6566 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7519,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u75 Z578 75),(R Z4708 u127 127),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R Z1496 u125 125),(R Z5397 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6809,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3328,(R Z7734 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),(R Z4867 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5597 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6898,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3577⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3863,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1107,(R (R Z5016 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1856,Z6162,Z1856,Z1856⟩,⟨Z2694,(R Z7322 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z6702,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7583,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z651,Z4771,Z651,Z651⟩,⟨Z1574,Z5433,Z1574,Z1574⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,⟨Z3384,(R (R Z7763 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z897,(R (R Z4931 u14 14) u78 78),Z897,Z897⟩,⟨Z1741,Z5691,Z1741,Z1741⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6978 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4956 u14 14) u78 78),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨Z2634,Z7079,Z2634,Z2634⟩⟩,⟨⟨Z247,(R (R (R Z4059 u14 14) u78 78) u90 90),Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5196 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z6398,Z1925,Z1925⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7440 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),Z4400,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1376,(R Z5340 u90 90),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6747,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7628 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z775,Z4813,Z775,Z775⟩,⟨Z1635,Z5510,Z1635,Z1635⟩,⟨(R Z2423 u43 43),Z6860,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,(R Z7813 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R (R Z4978 u14 14) u78 78) u127 127),Z1044,Z1044⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨Z2658,Z7100,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4096 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5222,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1966,Z6514,Z1966,Z1966⟩,⟨(R Z2851 u53 53),Z7504,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4587 u127 127),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨Z2171,Z6795,Z2171,Z2171⟩,⟨Z3231,Z7697,Z3231,Z3231⟩⟩,⟨⟨(R Z807 u78 78),Z4843,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1656,Z5560,Z1656,Z1656⟩,⟨Z2461,Z6886,Z2461,Z2461⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5000 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1835,(R Z6062 u28 28),Z1835,Z1835⟩,⟨(R u20 Z2675 20),(R Z7163 u108 108),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5250,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z6622,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7526 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z586,(R (R Z4737 u14 14) u78 78),Z586,Z586⟩,⟨(R u126 Z1530 126),(R Z5403 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2256,(R Z6814 u108 108),Z2256,Z2256⟩,⟨Z3341,(R Z7741 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z856 65),(R Z4888 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z5607 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩⟩,⟨⟨⟨Z180,Z3875,Z180,Z180⟩,⟨Z1113,(R (R Z5030 u14 14) u78 78),Z1113,Z1113⟩,⟨(R Z1866 u108 108),Z6298,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2713 u120 120),Z7337,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4292 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,(R Z5314 u90 90),Z1296,Z1296⟩,⟨(R u56 Z2049 56),Z6718,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4778,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,Z5447,Z1582,Z1582⟩,⟨Z2334,(R Z6839 u28 28),Z2334,Z2334⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4937 u14 14) u78 78) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1749,(R Z5697 u127 127),Z1749,Z1749⟩,⟨Z2589,Z6990,Z2589,Z2589⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R (R Z4961 u14 14) u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1789 u43 43),Z5774,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2640,(R Z7085 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4064 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5201 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z1935 46),Z6418,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7457 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4421,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u75 Z1386 75),(R Z5346 u90 90),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6771,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3118 u108 108),Z7638,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z781 u14 14),Z4819,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1641,Z5519,Z1641,Z1641⟩,⟨(R u107 Z2428 107),(R Z6865 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R Z7828 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z4983 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨Z2662,(R Z7118 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4103 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,Z5229,Z1184,Z1184⟩,⟨(R Z1974 u110 110),(R Z6534 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2884 56),(R Z7508 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z559,(R Z4647 u127 127),Z559,Z559⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5375 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6799,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7705,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4852,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5571 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2469 46),Z6890,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3563⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5005 u14 14) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1843,Z6118,Z1843,Z1843⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7167 u108 108),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5270,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),Z6650,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7548 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4741 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨Z2260,Z6818,Z2260,Z2260⟩,⟨Z3355,(R Z7749 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z873,(R (R Z4922 u14 14) u78 78),Z873,Z873⟩,⟨Z1726,(R Z5637 u127 127),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6947,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3883,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1118,(R (R Z5036 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1871,(R Z6334 u108 108),Z1871,Z1871⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7360 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4315,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5320 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z6729,Z2061,Z2061⟩,⟨(R u57 Z3031 57),(R Z7592 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4787 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1601 u127 127),Z5467,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6843 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3417,(R Z7783 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z917,(R (R (R Z4941 u14 14) u78 78) u90 90),Z917,Z917⟩,⟨Z1753,Z5715,Z1753,Z1753⟩,⟨Z2599,Z7017,Z2599,Z2599⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R Z4967 u14 14) u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1794,(R Z5788 u127 127),Z1794,Z1794⟩,⟨Z2645,Z7090,Z2645,Z2645⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4072 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,(R Z6434 u108 108),Z1951,Z1951⟩,⟨Z2825,(R Z7470 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4469,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1430,(R Z5353 u90 90),Z1430,Z1430⟩,⟨(R u121 Z2128 121),Z6777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3123 u108 108),(R Z7656 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z791,(R Z4825 u127 127),Z791,Z791⟩,⟨Z1646,(R Z5531 u127 127),Z1646,Z1646⟩,⟨(R u107 Z2434 107),(R Z6874 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1058 117),(R (R Z4989 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1827,Z6018,Z1827,Z1827⟩,⟨Z2666,(R (R Z7133 u28 28) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4120 u14 14) u78 78) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),Z5237,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1981 7),(R Z6550 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7515,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u75 Z573 75),Z4688,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1485,(R (R Z5381 u90 90) u127 127),Z1485,Z1485⟩,⟨(R u107 Z2232 107),Z6804,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7717,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z840 65),Z4861,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5586 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6894,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3570⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5011 u14 14) u78 78) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1848,Z6146,Z1848,Z1848⟩,⟨(R u56 Z2683 56),Z7309,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4264 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5276 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2019 71),Z6686,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7578 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z641,(R (R Z4746 u14 14) u78 78),Z641,Z641⟩,⟨Z1562,Z5425,Z1562,Z1562⟩,⟨(R Z2264 u43 43),(R Z6829 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3375,(R (R Z7755 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4926 u14 14) u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1736,Z5665,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6960,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3975 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R (R Z5042 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 Z1900 117),Z6354,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2755 117),Z7390,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4376,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5328 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2074,Z6736,Z2074,Z2074⟩,⟨(R u121 Z3048 121),(R Z7596 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4797 u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1605 u127 127),Z5489,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6849,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3443,(R Z7799 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z943,(R (R (R Z4946 u14 14) u78 78) u90 90),Z943,Z943⟩,⟨Z1757,Z5732,Z1757,Z1757⟩,⟨Z2608,Z7062,Z2608,Z2608⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4953 u14 14) u78 78),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨Z2620,Z7076,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4021,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1914 117),Z6382,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7413 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z440,Z4392,Z440,Z440⟩,⟨Z1372,(R Z5335 u90 90),Z1372,Z1372⟩,⟨(R Z2081 u120 120),Z6741,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7613,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4807,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6857,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3470,Z7809,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4973 u14 14) u78 78),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u107 Z1808 107),Z5970,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2651,(R Z7097 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4091 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5216,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1960,Z6502,Z1960,Z1960⟩,⟨(R u56 Z2834 56),Z7496,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u75 Z531 75),Z4515,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1445 u84 84),(R (R Z5362 u90 90) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2151,Z6791,Z2151,Z2151⟩,⟨(R u126 Z3206 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z804,Z4838,Z804,Z804⟩,⟨Z1653,Z5549,Z1653,Z1653⟩,⟨(R u46 Z2456 46),(R Z6880 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z4995 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1832,Z6050,Z1832,Z1832⟩,⟨(R u56 Z2671 56),(R Z7148 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z334,Z4211,Z334,Z334⟩,⟨Z1210,(R Z5246 u127 127),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6594,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7520,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u75 Z580 75),(R (R Z4734 u14 14) u78 78),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1497 u125 125),(R Z5398 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2253,Z6810,Z2253,Z2253⟩,⟨Z3333,(R Z7736 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z851 65),Z4883,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z5598,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6899,Z2507,Z2507⟩,Z3579⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3864,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1108,(R (R Z5019 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1857,Z6166,Z1857,Z1857⟩,⟨Z2695,(R Z7328 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z367 71),(R Z4288 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5302 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2042 56),Z6710,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7584 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z705,Z4772,Z705,Z705⟩,⟨Z1578,Z5436,Z1578,Z1578⟩,⟨(R u46 Z2299 46),(R Z6835 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3385,(R (R Z7764 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z909,(R (R Z4932 u14 14) u78 78),Z909,Z909⟩,⟨Z1743,(R Z5692 u127 127),Z1743,Z1743⟩,⟨(R Z2584 u58 58),(R Z6982 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R (R Z4958 u14 14) u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1771,Z5769,Z1771,Z1771⟩,⟨Z2635,Z7082,Z2635,Z2635⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5197 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1926 46),Z6406,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7442,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z470,Z4404,Z470,Z470⟩,⟨(R u75 Z1379 75),(R Z5341 u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u121 Z2115 121),Z6765,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3102,(R Z7629 u108 108),Z3102,Z3102⟩⟩,⟨⟨Z777,Z4815,Z777,Z777⟩,⟨Z1637,Z5511,Z1637,Z1637⟩,⟨Z2425,Z6861,Z2425,Z2425⟩,⟨Z3498,Z7815,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),(R (R Z4979 u14 14) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1820,(R Z5990 u28 28),Z1820,Z1820⟩,⟨Z2659,Z7102,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4097 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,Z5223,Z1177,Z1177⟩,⟨Z1969,(R Z6518 u108 108),Z1969,Z1969⟩,⟨(R u117 Z2863 117),Z7505,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4628,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5368 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6796 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7698,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z808 u78 78),Z4847,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1657,Z5566,Z1657,Z1657⟩,⟨Z2463,Z6887,Z2463,Z2463⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R (R Z5001 u14 14) u78 78) u127 127),Z1082,Z1082⟩,⟨Z1836,Z6094,Z1836,Z1836⟩,⟨(R u20 Z2676 20),Z7164,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5256,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),Z6626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7527 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z589,(R (R Z4738 u14 14) u78 78),Z589,Z589⟩,⟨(R u126 Z1535 126),(R Z5406 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2257,Z6815,Z2257,Z2257⟩,⟨Z3351,(R Z7743 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z859,Z4892,Z859,Z859⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6926,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z1114,(R (R Z5031 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1867,Z6306,Z1867,Z1867⟩,⟨(R (R Z2714 u84 84) u120 120),Z7347,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z386,(R Z4296 u90 90),Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5315 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z6719,Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4779,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R Z5453 u127 127),Z1584,Z1584⟩,⟨Z2336,(R Z6840 u28 28),Z2336,Z2336⟩,⟨Z3412,(R Z7772 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4938 u14 14) u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨Z2590,(R (R Z6997 u28 28) u108 108),Z2590,Z2590⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),(R (R Z4964 u14 14) u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1790 u43 43),Z5777,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2642,Z7086,Z2642,Z2642⟩⟩,⟨⟨Z286,(R (R Z4067 u14 14) u78 78),Z286,Z286⟩,⟨(R u7 Z1148 7),(R Z5202 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z6422,Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z7463,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4441,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1389,(R Z5347 u90 90),Z1389,Z1389⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6773,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3119,(R Z7639 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z782 u14 14),Z4820,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1642,Z5522,Z1642,Z1642⟩,⟨Z2429,Z6867,Z2429,Z2429⟩,⟨Z3506,Z7835,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R (R Z4984 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1824,Z6006,Z1824,Z1824⟩,⟨Z2663,Z7120,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4115 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),Z5230,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z1975 u110 110),(R Z6538 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u56 Z2885 56),(R Z7512 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z561,Z4652,Z561,Z561⟩,⟨Z1475,(R Z5376 u90 90),Z1475,Z1475⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3302 126),Z7707,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4853,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5572,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z6891 u28 28),Z2472,Z2472⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z5006 u14 14) u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1844,Z6126,Z1844,Z1844⟩,⟨Z2680,(R Z7168 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),(R Z4251 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨(R u71 Z2013 71),(R Z6674 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R Z7557 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4743 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1554,Z5420,Z1554,Z1554⟩,⟨Z2261,Z6823,Z2261,Z2261⟩,⟨Z3359,(R (R Z7750 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4923 u14 14) u78 78),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1729,(R Z5642 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6948,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3884,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1119,(R (R Z5037 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1893,Z6338,Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7366 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨Z2067,Z6732,Z2067,Z2067⟩,⟨(R u57 Z3033 57),(R (R Z7593 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4789 u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1602 u127 127),Z5471,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6844 u28 28) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3420,(R Z7787 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1754,(R Z5716 u127 127),Z1754,Z1754⟩,⟨Z2602,Z7053,Z2602,Z2602⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R (R Z4968 u14 14) u78 78),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u107 Z1796 107),Z5855,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2646,(R Z7091 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4075 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),Z5208,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,Z6442,Z1953,Z1953⟩,⟨(R u56 Z2830 56),(R Z7475 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u75 Z522 75),Z4473,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1439,(R Z5355 u90 90),Z1439,Z1439⟩,⟨Z2136,Z6779,Z2136,Z2136⟩,⟨(R u126 Z3200 126),(R Z7688 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z794,Z4826,Z794,Z794⟩,⟨Z1649,Z5534,Z1649,Z1649⟩,⟨(R u107 Z2440 107),Z6875,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,(R (R (R Z4990 u14 14) u78 78) u127 127),Z1060,Z1060⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R u56 Z2667 56),(R Z7135 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4191 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5240,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1984 7),(R (R Z6554 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7516,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u75 Z574 75),(R Z4691 u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1487,(R Z5390 u90 90),Z1487,Z1487⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6805,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3319,(R Z7723 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),Z4862,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5587,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6895,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3572⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3860,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1103,(R (R Z5013 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1850,Z6150,Z1850,Z1850⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7314,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4271 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5286,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2021 71),(R Z6690 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7579,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z644,(R (R Z4749 u14 14) u78 78),Z644,Z644⟩,⟨Z1563,Z5429,Z1563,Z1563⟩,⟨(R Z2266 u43 43),Z6830,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3376,(R Z7757 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4927 u14 14) u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1738,Z5666,Z1738,Z1738⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3976 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R (R Z5045 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1902,Z6358,Z1902,Z1902⟩,⟨(R u117 Z2757 117),Z7398,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4379,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5329 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R Z2077 u120 120),Z6737,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7603,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4799,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6851,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3445,Z7801,Z3445,Z3445⟩⟩,⟨⟨Z954,(R (R (R Z4947 u14 14) u78 78) u90 90),Z954,Z954⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨Z2611,Z7068,Z2611,Z2611⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4954 u14 14) u78 78),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1763,Z5766,Z1763,Z1763⟩,⟨Z2623,Z7077,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4055 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5193 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,(R Z6386 u108 108),Z1919,Z1919⟩,⟨(R (R u117 Z2767 117) u125 125),Z7421,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z456,Z4396,Z456,Z456⟩,⟨(R u75 Z1373 75),(R Z5338 u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2082 u120 120),Z6743,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7614 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4811,Z758,Z758⟩,⟨Z1633,(R Z5508 u127 127),Z1633,Z1633⟩,⟨Z2401,Z6858,Z2401,Z2401⟩,⟨Z3471,Z7810,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3754,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4974 u14 14) u78 78),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1814 u67 67),Z5974,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2652,Z7098,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4092 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5217,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,⟨Z2842,(R Z7497 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),Z4564,(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5363 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u46 Z2154 46),Z6793,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3208 126),(R Z7695 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z805 u78 78),Z4839,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1654,(R Z5550 u127 127),Z1654,Z1654⟩,⟨(R u46 Z2458 46),Z6881,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z4996 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1833,Z6054,Z1833,Z1833⟩,⟨(R u56 Z2672 56),Z7153,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4223,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5247,Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z6610,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7522 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z583,(R (R (R Z4735 u14 14) u78 78) u90 90),Z583,Z583⟩,⟨(R Z1498 u125 125),(R Z5401 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2254,Z6811,Z2254,Z2254⟩,⟨Z3335,(R (R Z7737 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z853 65),Z4884,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z5600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨Z1110,(R (R (R Z5020 u14 14) u78 78) u127 127),Z1110,Z1110⟩,⟨Z1860,(R Z6254 u28 28),Z1860,Z1860⟩,⟨Z2700,Z7332,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z368 71),(R Z4289 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5312 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2044 56),Z6713,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7585,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4774,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,Z5437,Z1580,Z1580⟩,⟨Z2310,Z6836,Z2310,Z2310⟩,⟨Z3386,(R (R Z7765 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4935 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1744,Z5693,Z1744,Z1744⟩,⟨(R (R Z2586 u54 54) u58 58),Z6985,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z971 20),(R (R Z4959 u14 14) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1787 u43 43),Z5772,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2637,Z7083,Z2637,Z2637⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4061 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1143 7),(R Z5198 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R Z6410 u28 28),Z1928,Z1928⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7449 u28 28) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z481,(R Z4419 u127 127),Z481,Z481⟩,⟨(R u75 Z1381 75),(R Z5344 u90 90),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u121 Z2117 121),Z6766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3106,Z7635,Z3106,Z3106⟩⟩,⟨⟨(R Z779 u14 14),Z4816,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1638,Z5514,Z1638,Z1638⟩,⟨(R Z2426 u43 43),Z6862,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3500,(R Z7823 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1047 u53 53),(R (R Z4980 u14 14) u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1821,Z5994,Z1821,Z1821⟩,⟨Z2660,(R Z7103 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4099 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5224,Z1182,Z1182⟩,⟨(R Z1971 u110 110),Z6526,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2864 117),Z7506,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z546,Z4632,Z546,Z546⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5372 u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6797,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7701 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z809,(R Z4848 u127 127),Z809,Z809⟩,⟨Z1658,Z5567,Z1658,Z1658⟩,⟨(R u46 Z2465 46),Z6888,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5002 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1837,Z6098,Z1837,Z1837⟩,⟨(R u56 Z2677 56),Z7165,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4236,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u120 120),(R Z5257 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2007 71),Z6634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z7529 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4739 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1541 126),(R (R Z5407 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2258,Z6816,Z2258,Z2258⟩,⟨Z3352,(R (R Z7744 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z864,(R Z4897 u127 127),Z864,Z864⟩,⟨Z1723,(R Z5616 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6928 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3606⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3881,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1115,(R (R Z5034 u14 14) u78 78),Z1115,Z1115⟩,⟨(R Z1868 u108 108),(R Z6310 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7349 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z387,(R (R Z4311 u90 90) u127 127),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5317 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2057,Z6720,Z2057,Z2057⟩,⟨(R u57 Z3022 57),(R Z7590 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4782,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,(R Z5463 u127 127),Z1590,Z1590⟩,⟨Z2339,(R Z6841 u28 28),Z2339,Z2339⟩,⟨Z3413,Z7777,Z3413,Z3413⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1751,(R Z5707 u127 127),Z1751,Z1751⟩,⟨Z2596,(R Z6999 u28 28),Z2596,Z2596⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1791 u43 43),(R Z5778 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2643,Z7087,Z2643,Z2643⟩⟩,⟨⟨Z289,(R (R Z4068 u14 14) u78 78),Z289,Z289⟩,⟨(R u7 Z1149 7),(R Z5203 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z1939 46),Z6426,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z2816 126),(R Z7464 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4448,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1426,(R Z5350 u90 90),Z1426,Z1426⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6774,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3120 u108 108),(R (R Z7648 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z783,Z4821,Z783,Z783⟩,⟨Z1643,Z5524,Z1643,Z1643⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,⟨Z3509,(R Z7844 u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z4985 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1825,Z6010,Z1825,Z1825⟩,⟨Z2664,Z7123,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4116 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5234 u127 127),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z1976 u110 110),(R Z6542 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u56 Z2888 56),Z7513,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z564,Z4656,Z564,Z564⟩,⟨Z1479,(R Z5377 u90 90),Z1479,Z1479⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6801,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3303 126),(R Z7708 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4854,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5576 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6892,Z2489,Z2489⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5007 u14 14) u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1845,(R Z6130 u28 28),Z1845,Z1845⟩,⟨(R u20 Z2681 20),(R Z7169 u108 108),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4259 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),Z6678,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7563 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z625,(R (R Z4744 u14 14) u78 78),Z625,Z625⟩,⟨Z1557,Z5421,Z1557,Z1557⟩,⟨Z2262,(R Z6825 u108 108),Z2262,Z2262⟩,⟨Z3372,(R Z7752 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z4924 u14 14) u78 78),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1734,(R Z5652 u127 127),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6952,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3886,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1123,(R (R Z5040 u14 14) u78 78),Z1123,Z1123⟩,⟨(R Z1894 u53 53),Z6342,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2746 117),Z7372,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4367 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5322 u90 90),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2069,Z6734,Z2069,Z2069⟩,⟨(R u121 Z3046 121),(R Z7594 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4792 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1603 u127 127),(R Z5472 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6846 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3434,(R Z7791 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1755,Z5725,Z1755,Z1755⟩,⟨Z2605,Z7054,Z2605,Z2605⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),(R (R Z4969 u14 14) u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u107 Z1799 107),Z5954,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2647,Z7093,Z2647,Z2647⟩⟩,⟨⟨Z296,(R (R Z4079 u14 14) u78 78),Z296,Z296⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,Z6450,Z1954,Z1954⟩,⟨(R u56 Z2831 56),Z7490,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4485,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5356 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2145,Z6780,Z2145,Z2145⟩,⟨(R u126 Z3201 126),(R Z7689 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z801,Z4828,Z801,Z801⟩,⟨Z1650,Z5535,Z1650,Z1650⟩,⟨(R Z2451 u127 127),Z6876,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1062 117),(R (R Z4991 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1829,Z6026,Z1829,Z1829⟩,⟨Z2668,(R Z7141 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),Z4195,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),Z5241,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1986 7),(R Z6558 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7517,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u75 Z575 75),(R Z4692 u127 127),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1490,(R Z5391 u90 90),Z1490,Z1490⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6807,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3321,(R Z7728 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),Z4863,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5588,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6896,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3574⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3861,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1105,(R (R Z5014 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1851,(R Z6154 u108 108),Z1851,Z1851⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7316 u108 108),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4275 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),Z5292,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),(R Z6694 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7580,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4750 u14 14) u78 78) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1566,Z5431,Z1566,Z1566⟩,⟨(R Z2267 u43 43),Z6831,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3380,(R (R Z7759 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4929 u14 14) u78 78),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1739,Z5670,Z1739,Z1739⟩,⟨Z2576,Z6969,Z2576,Z2576⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3984,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R (R (R Z5046 u14 14) u78 78) u127 127),Z1127,Z1127⟩,⟨(R u117 Z1903 117),(R Z6362 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),Z7400,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4380,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z5330 u90 90),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2078,(R Z6738 u28 28),Z2078,Z2078⟩,⟨(R u121 Z3059 121),Z7605,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4800,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z5493 u127 127),Z1614,Z1614⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6852 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3446,Z7803,Z3446,Z3446⟩⟩,⟨⟨Z956,(R (R (R Z4950 u14 14) u78 78) u90 90),Z956,Z956⟩,⟨Z1759,(R Z5737 u127 127),Z1759,Z1759⟩,⟨Z2612,Z7069,Z2612,Z2612⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36626 ok36626)
