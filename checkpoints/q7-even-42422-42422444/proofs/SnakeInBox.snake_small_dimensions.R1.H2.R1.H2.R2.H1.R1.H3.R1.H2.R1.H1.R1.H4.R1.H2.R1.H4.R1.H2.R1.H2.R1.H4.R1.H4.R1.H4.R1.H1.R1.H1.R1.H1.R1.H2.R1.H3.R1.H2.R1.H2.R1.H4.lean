import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s22555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503878454858579992) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8486421118188385828936) (lf 1368103) (lf 1368103)) (node (lf 1695943) (lf 101166076002340) (lf 1695943) (lf 1695943)) (lf 3227927)) (node (node (lf 900803498022609030) (lf 125357211287616) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226795) (lf 1103492968507588616) (lf 12819226795) (lf 12819226795)) (lf 1810645) (lf 3227975)) (node (node (lf 801725406134829203) (lf 1144019866924613672) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105565801365676) (lf 630578717843881992) (lf 105565801365676) (lf 105565801365676)) (lf 13208364209366475784230) (lf 3391869)) (node (node (lf 6375612447) (lf 918844280247222324) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 765688908372852748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523817079) (lf 1116998270033264704))) (node (node (node (lf 1335431) (lf 12482723880) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9372062992111659581512) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 909828290939273254) (lf 48933972369429) (lf 48933972369429)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 126457528238156) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466531) (lf 1103489670912180246) (lf 1466531) (lf 1466531)) (lf 140202833862815) (lf 3473749)) (node (node (lf 1237015) (lf 1117021358502264872) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 6125039683181291503624) (lf 17114325179) (lf 17114325179)) (lf 1925227) (lf 1138728)) (node (node (lf 14966841503) (lf 1117015860944044084) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 828753600833699860) (lf 48933166964805) (lf 48933166964805)) (lf 2007261) (lf 10200875032))) (node (node (node (lf 9463472261) (lf 116559775957036) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 8634085149367948017748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966907031) (lf 108857557303344) (lf 14966907031) (lf 14966907031)) (lf 3440941)) (node (node (lf 1433739) (lf 128658162139236) (lf 1433739) (lf 1433739)) (node (lf 12819259543) (lf 101166210785318) (lf 12819259543) (lf 12819259543)) (lf 123709958095008) (lf 3375461)) (node (node (lf 48929945346057) (lf 8265042159511796252716) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 765686706665242632) (lf 5033730115) (lf 5033730115)) (lf 7315693645) (lf 15435874315)) (node (node (lf 1008911880453030032) (lf 9150503897146556252218) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 6125039690877872898070) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227907) (lf 900803493189976088))) (node (node (node (lf 1237127) (lf 16643981364) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 9150621013826612281444) (lf 95119165653132) (lf 95119165653132)) (lf 12691792317210304249880) (lf 3522875)) (node (node (lf 1187981) (lf 1116987273641295912) (lf 1187981) (lf 1187981)) (node (lf 11585104749883086422042) (lf 16443179118) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8634112179769926238370) (lf 3342703)) (node (node (lf 720660063086346376) (lf 9150611975841031946284) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042086981) (lf 6124985642184786214924) (lf 55531042086981) (lf 55531042086981)) (lf 1007667) (lf 1026915279751708683)) (node (node (lf 55528088969251) (lf 8265060184905422045248) (lf 55528088969251) (lf 55528088969251)) (node (lf 13758980237) (lf 101165405241370) (lf 13758980237) (lf 13758980237)) (lf 3195149) (lf 1116976278525083672)))) (node (node (node (node (lf 155659) (lf 8634031073187070640152) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 8412670170690432434248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 101166076330020) (lf 14966972615) (lf 14966972615)) (lf 3490073)) (node (node (lf 352267) (lf 139650862661696) (lf 352267) (lf 352267)) (node (lf 35737416622121) (lf 1103472078054785036) (lf 35737416622121) (lf 35737416622121)) (lf 14832804045) (lf 3424585)) (node (node (lf 10182836929063844724740) (lf 1053952271081603112) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705567) (lf 7231790284410349322248) (lf 69823216705567) (lf 69823216705567)) (lf 15503777959) (lf 3506557)) (node (node (lf 4228112407) (lf 1117002666804314164) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 675621313871790100) (lf 1630279) (lf 1630279)) (lf 2039929) (lf 1144024264971190283))) (node (node (node (lf 1597579) (lf 14227767336) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9150539935839179931724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 855775194571587622) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 253969) (lf 123159530176596) (lf 253969) (lf 253969)) (node (lf 29140480991253) (lf 134702523744288) (lf 29140480991253) (lf 29140480991253)) (lf 1843297) (lf 3342681)) (node (node (lf 1252017190694215686) (lf 918828887084269612) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1581121) (lf 6272631650169745866760) (lf 1581121) (lf 1581121)) (lf 109412288176133265261609002) (lf 12482723847)) (node (node (lf 53330676293657) (lf 1117019159478976564) (lf 53330676293657) (lf 53330676293657)) (node (lf 1477229061188648968) (lf 7453250299084138692628) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 2089087) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 128654404042796) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8634103163766457532500) (lf 26941055131661) (lf 26941055131661)) (node (lf 14899789974) (lf 108863999901766) (lf 14899789974) (lf 14899789974)) (lf 3211569)) (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (node (lf 101167016493206) (lf 134701583630378) (lf 101167016493206) (lf 101167016493206)) (lf 6778806339) (lf 3506533)) (node (node (lf 48930482233353) (lf 7822338316140471222316) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 882806691161735176) (lf 15235326147) (lf 15235326147)) (lf 69826438324303) (lf 16644137080)) (node (node (lf 11208532131) (lf 9150539925943575281722) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 747680007421476886) (lf 13758980291) (lf 13758980291)) (lf 3318163) (lf 7379472332187444281368))) (node (node (node (lf 40133852274697) (lf 112162668904506) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9372063007504822370404) (lf 1433647) (lf 1433647)) (lf 14832722075) (lf 3350935)) (node (node (lf 1204243) (lf 109955995041832) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 1103492972534120516) (lf 103916399648923) (lf 103916399648923)) (lf 13134604253569890156580) (lf 3162487)) (node (node (lf 828750302635262088) (lf 9371999926323713490988) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111478853827) (lf 7010429357724455305228) (lf 117111478853827) (lf 117111478853827)) (lf 111830139851395718072385586) (lf 1144008871808172043)) (node (node (lf 55528894308389) (lf 8412724209487914467392) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931085) (lf 738678307201253408) (lf 13758931085) (lf 13758931085)) (lf 3162383) (lf 8412580072309605793816)))) (node (node (node (node (lf 548883) (lf 8486511163792654336024) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 9371900862525073948744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679561) (lf 891802892078989348) (lf 1679561) (lf 1679561)) (lf 3277083)) (node (node (lf 1400971) (lf 125357748158536) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 1103472078591655956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12913288357932668928030) (lf 3293515)) (node (node (lf 117108257235091) (lf 1117004865827602472) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691405487) (lf 5903633718300100444168) (lf 106115691405487) (lf 106115691405487)) (lf 16711999717) (lf 3408255)) (node (node (lf 10805829783) (lf 1035940071326974004) (lf 10805829783) (lf 10805829783)) (node (lf 12027736542807803314182) (lf 720657310145576980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16712106168) (lf 1026937269984591883))) (node (node (node (lf 7158066364012550996100) (lf 15704342568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 9371954907919625748556) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974708232082422267924) (lf 999890383050309670) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522857)) (node (node (lf 647199) (lf 136353669906516) (lf 647199) (lf 647199)) (node (lf 1387172460461588500) (lf 1103473179177041956) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 53332555800609) (lf 3277151)) (node (node (lf 1237139) (lf 7527109346167288709164) (lf 1237139) (lf 1237139)) (node (lf 175926222913568) (lf 7231862342004387381256) (lf 175926222913568) (lf 175926222913568)) (lf 129207851638955) (lf 13422362635)) (node (node (lf 87046201075363972919787536) (lf 7822320309438543102010) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512009) (lf 101165002588180) (lf 13490512009) (lf 13490512009)) (lf 14093884496544902398014) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 12885426228) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 9150639019429028773972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 53332287332377) (lf 3391797)) (node (node (lf 1140957193) (lf 139654620758136) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 134703462531120) (lf 16711688377) (lf 16711688377)) (lf 15772459235) (lf 3359083)) (node (node (lf 101715094462613) (lf 8265096202707324796972) (lf 101715094462613) (lf 101715094462613)) (node (lf 1017924579749298371) (lf 855758701897170952) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 13503584176538449985582) (lf 112155286634507)) (node (node (lf 11476983971) (lf 9150611983537613340730) (lf 11476983971) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 828750302701420570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3514795) (lf 8412490000317058220056))) (node (node (node (lf 79791760533807327459983364) (lf 126456320278586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1103463281693196296) (lf 7449485359) (lf 7449485359)) (lf 122060556288154) (lf 3547567)) (node (node (lf 5570207763) (lf 954865381221548072) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 134703462678598) (lf 102816351084699) (lf 102816351084699)) (lf 15369789605) (lf 3424633)) (node (node (lf 10404224882845061103626) (lf 1116994970222805044) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111747322053) (lf 666609716570521612) (lf 117111747322053) (lf 117111747322053)) (lf 16376414386) (lf 136348770959412)) (node (node (lf 88255274414894044026257412) (lf 9150611986836148224064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 891813892027105312) (lf 1695823) (lf 1695823)) (lf 3293455) (lf 8265042148516679974936)))) (node (node (node (node (lf 1204357) (lf 9150611964845915668504) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9371954905720602493000) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646737) (lf 91265371078694) (lf 1646737) (lf 1646737)) (lf 3244321)) (node (node (lf 81000834017446539126980612) (lf 139651399532616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 1103489670777962516) (lf 3557187619) (lf 3557187619)) (lf 17114603743) (lf 3490125)) (node (node (lf 116558434312338) (lf 1117009263874179112) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953575583) (lf 675614716802023432) (lf 12953575583) (lf 12953575583)) (lf 2040037) (lf 10200743947)) (node (node (lf 12819095707) (lf 1035944469373550644) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 7305649324896429572116) (lf 15503777987) (lf 15503777987)) (lf 1007725) (lf 1144039658134208523))) (node (node (node (lf 4630585349) (lf 102266124582956) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022243) (lf 9371981929517390020684) (lf 129205167022243) (lf 129205167022243)) (node (lf 134155184283844) (lf 12348751920) (lf 134155184283844) (lf 134155184283844)) (lf 3260715)) (node (node (lf 1302673) (lf 128657893703776) (lf 1302673) (lf 1302673)) (node (lf 12819308711) (lf 134701180977188) (lf 12819308711) (lf 12819308711)) (lf 1585320401457315872) (lf 3440993)) (node (node (lf 13745439023113) (lf 8412580083304722071596) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624272032) (lf 828753600028393480) (lf 106115624272032) (lf 106115624272032)) (lf 129207784521898) (lf 14227767307)) (node (node (lf 1008894837821472912) (lf 9371846811632964010042) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490495625) (lf 882786896731209748) (lf 13490495625) (lf 13490495625)) (lf 17114579134) (lf 136349643374616))) (node (node (node (lf 188423) (lf 15033172020) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 9371972933313251541088) (lf 103915460059301) (lf 103915460059301)) (lf 66526963769417) (lf 3522869)) (node (node (lf 3288473609) (lf 918828887084204072) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 8255291440) (lf 34638576050203) (lf 34638576050203)) (lf 15504007363) (lf 3506539)) (node (node (lf 88520954912905) (lf 8634085127377715462188) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042021443) (lf 5534689831825006821388) (lf 55531042021443) (lf 55531042021443)) (lf 974931) (lf 900814488306286603)) (node (node (lf 15235113123) (lf 7822320312737077985344) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601153092) (lf 765696602269892634) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3227913) (lf 918817891967991832))) (node (node (node (lf 684626317392527492) (lf 109964048269376) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 1103473177297993736) (lf 4228243495) (lf 4228243495)) (lf 6510321741) (lf 3260741)) (node (node (lf 12013707411) (lf 1144016568389681192) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 16442572888) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 3539321)) (node (node (lf 1302559) (lf 1026926274868150324) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 7453178237092054122508) (lf 117111747289221) (lf 117111747289221)) (lf 958517) (lf 1026922976333217803)) (node (node (lf 125355869642914) (lf 9150639008433912496192) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 7305658340891777351716) (lf 6375989319) (lf 6375989319)) (lf 3277077) (lf 9371846792941266337816))))) (node (node (node (node (node (lf 286725) (lf 8265096191712208519192) (lf 286725) (lf 286725)) (node (lf 10846892702916925472774) (lf 8633995070778330677320) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1827023) (lf 891802890870849572) (lf 1827023) (lf 1827023)) (lf 3277079)) (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 134699301928968) (lf 12819226791) (lf 12819226791)) (lf 1810637) (lf 3260743)) (node (node (lf 1220629) (lf 918844280247222312) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 5534689829625983565832) (lf 1564735) (lf 1564735)) (lf 13208400242012120989734) (lf 3416479)) (node (node (lf 2080595991) (lf 954873077803057204) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 76971719917580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121147495) (lf 954873081494143048))) (node (node (node (lf 1597575) (lf 12885426216) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 8265096220299510841420) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995625029) (lf 101166210547750) (lf 51132995625029) (lf 51132995625029)) (lf 3211559)) (node (node (lf 918813498284261508) (lf 128656551526476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466515) (lf 134700241453078) (lf 1466515) (lf 1466515)) (lf 1827023) (lf 3490133)) (node (node (lf 10256524826167014998022) (lf 1144042956669141032) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325167) (lf 828750301493461000) (lf 17114325167) (lf 17114325167)) (lf 61030211084331) (lf 11543085067)) (node (node (lf 1318945) (lf 1144037459110920244) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 7305658332095684329492) (lf 40136939708425) (lf 40136939708425)) (lf 2007229) (lf 94568200896536))) (node (node (node (lf 10000343173) (lf 123156845821996) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 9150593983432754987092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1818822) (lf 7382695984) (lf 1818822) (lf 1818822)) (lf 3457325)) (node (node (lf 1695883) (lf 136354743648356) (lf 1695883) (lf 1695883)) (node (lf 12819161239) (lf 134702523793446) (lf 12819161239) (lf 12819161239)) (lf 1859683) (lf 3391845)) (node (node (lf 18143619751945) (lf 8633977040986658373676) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 101164196954120) (lf 5033746499) (lf 5033746499)) (lf 7315693613) (lf 15704342539)) (node (node (lf 2617548835) (lf 8265096210403906191418) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094792527882) (lf 720658409657204758) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3252619) (lf 954846689523728408))) (node (node (node (lf 1368199) (lf 17046683700) (lf 1368199) (lf 1368199)) (node (lf 103365704237196) (lf 9371981942711529554020) (lf 103365704237196) (lf 103365704237196)) (lf 12691900403601361141784) (lf 3162431)) (node (node (lf 10805715081) (lf 1144008871808172072) (lf 10805715081) (lf 10805715081)) (node (lf 105016045559979) (lf 134702925807678) (lf 105016045559979) (lf 105016045559979)) (lf 1876069) (lf 3482023)) (node (node (lf 828750302635278484) (lf 9371972904725949218860) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55531042021381) (lf 6272559594774731063308) (lf 55531042021381) (lf 55531042021381)) (lf 811091) (lf 1026915282369413164)) (node (node (lf 55528894275619) (lf 9150503900445091135552) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 6272631663363885400096) (lf 112713566560397) (lf 112713566560397)) (lf 3244301) (lf 7379535382582227583000)))) (node (node (node (node (lf 286731) (lf 9150539907251877609496) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 8486457146985404858440) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695949) (lf 855774095059959844) (lf 1695949) (lf 1695949)) (lf 3162395)) (node (node (lf 614411) (lf 112163608428616) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 134702523580428) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 3162443)) (node (node (lf 10182981044251920580612) (lf 954875276826345512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11732417495893935505438) (lf 7305577260705321746440) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 127008828350631) (lf 3539325)) (node (node (lf 6375596055) (lf 1144024264971190324) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 7231817312605183361044) (lf 56629748359235) (lf 56629748359235)) (lf 1693419988264583256) (lf 1026932871938015243))) (node (node (node (lf 1335443) (lf 15033172008) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 8412724216084984234060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 7305793449980110340134) (lf 51132995510293) (lf 51132995510293)) (lf 3326247)) (node (node (lf 385041) (lf 125358553464916) (lf 385041) (lf 385041)) (node (lf 1387172460461703204) (lf 1103489671583268896) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 53332690051161) (lf 3342685)) (node (node (lf 1252017190627065862) (lf 954857684640104492) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356162593) (lf 738665108900970504) (lf 35738356162593) (lf 35738356162593)) (lf 109412288176133265261412394) (lf 12482723851)) (node (node (lf 53330676293649) (lf 1144042956669141044) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512069) (lf 765693306419363860) (lf 13490512069) (lf 13490512069)) (lf 69826438225983) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150611997831264501844) (lf 24741897609229) (lf 24741897609229)) (node (lf 14899789974) (lf 891817185730150462) (lf 14899789974) (lf 14899789974)) (lf 3244337)) (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (node (lf 104465954029718) (lf 93466743472170) (lf 104465954029718) (lf 104465954029718)) (lf 7181492323) (lf 3539301)) (node (node (lf 10330573015638421438472) (lf 8265060173910305767468) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624729795) (lf 891813890416492552) (lf 13624729795) (lf 13624729795)) (lf 69826438291535) (lf 17046683659)) (node (node (lf 11476967587) (lf 8634085135074296856634) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 855766398478565398) (lf 129206375243971) (lf 129206375243971)) (lf 3326211) (lf 7527046284777389129752))) (node (node (node (lf 40134926016521) (lf 116560715481146) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 9372063010803357253738) (lf 3288719403) (lf 3288719403)) (lf 14966939803) (lf 3408193)) (node (node (lf 1543675923) (lf 116553870114856) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 134703328460868) (lf 103916399583387) (lf 103916399583387)) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 1269787) (lf 918836583665713204) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 7231790286609372577804) (lf 117111747289283) (lf 117111747289283)) (lf 2007267) (lf 102258474123275)) (node (node (lf 55528894341157) (lf 8634085138372831739968) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832738445) (lf 828753601639006240) (lf 14832738445) (lf 14832738445)) (lf 3211535) (lf 8633941001194523066392)))) (node (node (node (node (lf 548899) (lf 8634085116382599184408) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 8412724213885960978504) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843405) (lf 828755801064947750) (lf 1843405) (lf 1843405)) (lf 3293467)) (node (node (lf 1663115) (lf 126457259802696) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 1103473178103300116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1576329145188204574) (lf 3342667)) (node (node (lf 117108257235077) (lf 1008922871206674472) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 6051207670890045292552) (lf 106115691405471) (lf 106115691405471)) (lf 2040039) (lf 3441023)) (node (node (lf 12819112095) (lf 1144026463994478644) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106405347334) (lf 738671705970737172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1040507) (lf 1053958868151468043))) (node (node (node (lf 872488965) (lf 16643981352) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 8486529206778466173004) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762974726246480931749908) (lf 93464394334250) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162411)) (node (node (lf 81605370723245044590002182) (lf 139652204838996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308723) (lf 134701180649508) (lf 12819308723) (lf 12819308723)) (lf 1585320401457348696) (lf 3293535)) (node (node (lf 1302679) (lf 8633913990591875072044) (lf 1302679) (lf 1302679)) (node (lf 106115691421857) (lf 7305649318299359805448) (lf 106115691421857) (lf 106115691421857)) (lf 15772434634) (lf 13690830855)) (node (node (lf 106113677861009) (lf 8265042167208377647162) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490512009) (lf 7231979442191768993812) (lf 13490512009) (lf 13490512009)) (lf 14093884496544365527102) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 13422362676) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 9372062998708729348180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 66526426865737) (lf 3424565)) (node (node (lf 2214731789) (lf 94561490010152) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 16442392624) (lf 16711622809) (lf 16711622809)) (lf 15369789635) (lf 3391851)) (node (node (lf 88520954929289) (lf 8412670155297269645356) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 891787498916200456) (lf 1613893) (lf 1613893)) (lf 13503584176538181550126) (lf 128652189450280)) (node (node (lf 12013854883) (lf 9150639005135377612858) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 7453205266386399789082) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 8633850929201975492632))) (node (node (node (lf 79791760605864921497911300) (lf 128655343566906) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1103464381204840456) (lf 3154468903) (lf 3154468903)) (lf 14765605018) (lf 3178821)) (node (node (lf 1812127763) (lf 1026922976333217832) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 1103503967784779846) (lf 855787295844221098) (lf 855787295844221098)) (lf 125909316706469) (lf 3449251)) (node (node (lf 12550660251) (lf 1144016568389681204) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 8191020978444014092300) (lf 125908377215173) (lf 125908377215173)) (lf 991349) (lf 139646432870411)) (node (node (lf 125905692565667) (lf 9371972915721065496640) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 101165807894560) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 8412616101106624823320)))) (node (node (node (node (lf 1335429) (lf 9371981900930087698456) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 9150611991234194735176) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1843345) (lf 855785095410728998) (lf 1843345) (lf 1843345)) (lf 3277089)) (node (node (lf 95117487743109) (lf 116561923440716) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187603) (lf 1103490770289606676) (lf 3557187603) (lf 3557187603)) (lf 15101321375) (lf 3375445)) (node (node (lf 954846693886673028) (lf 1144030862041055272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114341567) (lf 6272586614173472079880) (lf 17114341567) (lf 17114341567)) (lf 1876169) (lf 774702701744422923)) (node (node (lf 14966579355) (lf 1117009263874179124) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 738671708655091732) (lf 15503843527) (lf 15503843527)) (lf 1007709) (lf 1117021359777448042))) (node (node (node (lf 1409392645) (lf 105564659515436) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 9150639015030982262860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134155184283796) (lf 104459510726704) (lf 134155184283796) (lf 134155184283796)) (lf 3309867)) (node (node (lf 1433745) (lf 136354475212896) (lf 1433745) (lf 1433745)) (node (lf 12819308695) (lf 90168208588836) (lf 12819308695) (lf 12819308695)) (lf 1585320401323098144) (lf 3490145)) (node (node (lf 48929945346069) (lf 8633941012189639344172) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115490054304) (lf 7010510420318724866056) (lf 106115490054304) (lf 106115490054304)) (lf 7315742821) (lf 15033171979)) (node (node (lf 1008911880453079192) (lf 7822338323837052616762) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646729) (lf 6272586621870053474326) (lf 1646729) (lf 1646729)) (lf 3162371) (lf 139648178307096))) (node (node (node (lf 319495) (lf 15301640244) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 9371981940512506298464) (lf 95119232770189) (lf 95119232770189)) (lf 53332287234073) (lf 3359035)) (node (node (lf 3288604689) (lf 954857684640038952) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 134703329247300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15504007331) (lf 3162479)) (node (node (lf 101715631349909) (lf 9150593961442522431532) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 5682263784414951669772) (lf 46734412161093) (lf 46734412161093)) (lf 974899) (lf 918828891312324652)) (node (node (lf 8338730055520019054755) (lf 8265042170506912530496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285601153036) (lf 828755800259641370) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3260681) (lf 954846689523826712))) (node (node (node (lf 7379382255801213173892) (lf 112163071557696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 134699301601288) (lf 7449468967) (lf 7449468967)) (lf 6241820749) (lf 3293509)) (node (node (lf 10403111059) (lf 1026926274868150312) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 5460866824533992112136) (lf 12953559227) (lf 12953559227)) (lf 61029808136231) (lf 3187075)) (node (node (lf 2214846491) (lf 1035933474257109044) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 6272631652368769122316) (lf 125907840311429) (lf 125907840311429)) (lf 2040053) (lf 1053944574500093963)) (node (node (lf 125355399856260) (lf 9371999937318829768768) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 747687704002871332) (lf 7449731143) (lf 7449731143)) (lf 3293461) (lf 7822338305145354944536))))) (node (node (node (node (node (lf 548869) (lf 8412670144302153367576) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 9150503904843137646664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 90165859450916) (lf 13893198023) (lf 13893198023)) (lf 3293463)) (node (node (lf 106507) (lf 128655746220096) (lf 106507) (lf 106507)) (node (lf 104465350082726) (lf 134699302109192) (lf 104465350082726) (lf 104465350082726)) (lf 15101305045) (lf 3293511)) (node (node (lf 46732801122323) (lf 954873077803057192) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823350956091) (lf 5903624711100845686792) (lf 69823350956091) (lf 69823350956091)) (lf 15504007367) (lf 3441021)) (node (node (lf 4228112411) (lf 1008916274136809524) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 101164465717260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800679) (lf 1008916277022687304))) (node (node (node (lf 1204363) (lf 13422362664) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 8486457149184428113996) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 999900283486847014) (lf 51132995624981) (lf 51132995624981)) (lf 3227943)) (node (node (lf 7527046280383705464964) (lf 136353133035596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 84670650630170) (lf 12550824099) (lf 12550824099)) (lf 2089183) (lf 3539285)) (node (node (lf 10256524826167014998022) (lf 864785690750517292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325151) (lf 720650713075810312) (lf 17114325151) (lf 17114325151)) (lf 61030076604459) (lf 425991)) (node (node (lf 35736342749209) (lf 1117018059967332404) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964745) (lf 747678907909849108) (lf 48933166964745) (lf 48933166964745)) (lf 1810621) (lf 10200973336))) (node (node (node (lf 11074084997) (lf 125355869110316) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9371954912317672259668) (lf 1417261) (lf 1417261)) (node (lf 1818774) (lf 891820490707484740) (lf 1818774) (lf 1818774)) (lf 3522861)) (node (node (lf 1433735) (lf 139653278580836) (lf 1433735) (lf 1433735)) (node (lf 104465954128038) (lf 101166210834470) (lf 104465954128038) (lf 104465954128038)) (lf 6913040483) (lf 3424613)) (node (node (lf 48930482233365) (lf 9150485875051465343020) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 891787497708060680) (lf 13356277955) (lf 13356277955)) (lf 7315497005) (lf 16643981319)) (node (node (lf 2885984291) (lf 8412670162993851039802) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 738672808166719510) (lf 13893214411) (lf 13893214411)) (lf 3260675) (lf 1026904284635398168))) (node (node (node (lf 1630343) (lf 105565599039546) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 9150639028225121796196) (lf 846771849111306380) (lf 846771849111306380)) (lf 12691900407449987383320) (lf 3277119)) (node (node (lf 1187977) (lf 102258474123304) (lf 1187977) (lf 1187977)) (node (lf 105016045559963) (lf 104461859930174) (lf 105016045559963) (lf 105016045559963)) (lf 13134604257418382426180) (lf 3359091)) (node (node (lf 828746454143238280) (lf 9371981911925203976236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926090784102505085681668) (lf 666609713886167052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811059) (lf 1053936877918584843)) (node (node (lf 29140078370853) (lf 8265096213702441074752) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849485) (lf 7453223284083444187168) (lf 121509793849485) (lf 121509793849485)) (lf 3260685) (lf 7822257240352062128152)))) (node (node (node (node (lf 548875) (lf 9371900836136794882072) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 8634031099575349706824) (lf 15503515811) (lf 15503515811)) (node (lf 1695945) (lf 7305793448880598712356) (lf 1695945) (lf 1695945)) (lf 3195163)) (node (node (lf 1155211) (lf 116561655005256) (lf 1155211) (lf 1155211)) (node (lf 35737416572945) (lf 134699570364428) (lf 35737416572945) (lf 35737416572945)) (lf 69825498701903) (lf 3195211)) (node (node (lf 83418980840614172431630340) (lf 1026932871938015272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11732696719070832476190) (lf 666607517547266056) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 127008761233574) (lf 3359103)) (node (node (lf 6375858207) (lf 954875276826345524) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 6051252713483388846100) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 206716307161204) (lf 1026932874555457612))) (node (node (node (lf 1597587) (lf 15301640232) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 8634085144969901506636) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632900) (lf 882796792335859750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3408169)) (node (node (lf 647185) (lf 126458065109076) (lf 647185) (lf 647185)) (node (lf 1387172460461703188) (lf 134700912541728) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 53332690051105) (lf 3162463)) (node (node (lf 10268893331) (lf 1116987273641361452) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028272) (lf 828752500516749320) (lf 175926223028272) (lf 175926223028272)) (lf 109412288167125515646877738) (lf 12885426187)) (node (node (lf 10625612834976808763408) (lf 1144050653250650164) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512069) (lf 882786895388868628) (lf 13490512069) (lf 13490512069)) (lf 14093884496544902529118) (lf 112160387203096))) (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9371972926716181774420) (lf 26941055082509) (lf 26941055082509)) (lf 53332287332425) (lf 3309873)) (node (node (lf 7600842271574581133446) (lf 136355146301546) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104465551376534) (lf 16443179056) (lf 104465551376534) (lf 104465551376534)) (lf 106993846205060452603936802) (lf 3424615)) (node (node (lf 88520954929301) (lf 9150503889449974857772) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 101164197281800) (lf 15235342531) (lf 15235342531)) (lf 69826438291503) (lf 3489988619)) (node (node (lf 12013838499) (lf 9150593969139103825978) (lf 12013838499) (lf 12013838499)) (node (lf 15772262603) (lf 891795195497594902) (lf 15772262603) (lf 15772262603)) (lf 3350935) (lf 7822194189957278826520))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 134699302215688) (lf 3288719399) (lf 3288719399)) (lf 14899970250) (lf 3440961)) (node (node (lf 1812111379) (lf 136347495333928) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 1103503967650562116) (lf 105015911276715) (lf 105015911276715)) (lf 13134604257418382180388) (lf 3375481)) (node (node (lf 1270031589404983306) (lf 954865381221548084) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125907840311491) (lf 7305577262904345001996) (lf 125907840311491) (lf 125907840311491)) (lf 2007219) (lf 116553870114827)) (node (node (lf 55528894275589) (lf 9150593972437638709312) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 747685504979615776) (lf 121509793800333) (lf 121509793800333)) (lf 3244303) (lf 7527172385566955733016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150593950447406153752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 8634085142770878251080) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679505) (lf 101166210220070) (lf 1679505) (lf 1679505)) (lf 3178785)) (node (node (lf 9887652990688889487364) (lf 128656283091016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 134700106907668) (lf 1466419) (lf 1466419)) (lf 1843423) (lf 3391821)) (node (node (lf 83572884127876) (lf 1026937269984591912) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117051) (lf 6124994647185017716744) (lf 140200686117051) (lf 140200686117051)) (lf 1892553) (lf 3506559)) (node (node (lf 14966595743) (lf 1008922871206674484) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 7010501419716539875348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007723) (lf 1144030862041055243))) (node (node (node (lf 1409359877) (lf 17046683688) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 9150611993433217990732) (lf 102816082649251) (lf 102816082649251)) (node (lf 102762974726248130400518164) (lf 855777393594843178) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3195179)) (node (node (lf 1187979) (lf 125359358771296) (lf 1187979) (lf 1187979)) (node (lf 12416606375) (lf 134702523777060) (lf 12416606375) (lf 12416606375)) (lf 12986944728738600517664) (lf 3318163)) (node (node (lf 1253401) (lf 9150422824656682041388) (lf 1253401) (lf 1253401)) (node (lf 106115624304824) (lf 738665111585325064) (lf 106115624304824) (lf 106115624304824)) (lf 15772434602) (lf 13690830859)) (node (node (lf 123708011454617) (lf 8633977048683239768122) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646789) (lf 855765298966937620) (lf 1646789) (lf 1646789)) (lf 2089182) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 13690830900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532857727317475340) (lf 8486529217773582450784) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48933972287513) (lf 3473717)) (node (node (lf 3288473613) (lf 864785690750451752) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 8255111216) (lf 136352328261784) (lf 136352328261784)) (lf 15369789603) (lf 3441003)) (node (node (lf 101715631349911) (lf 8634031084182186917932) (lf 101715631349911) (lf 101715631349911)) (node (lf 55530236715075) (lf 999873890375893000) (lf 55530236715075) (lf 55530236715075)) (lf 1007735) (lf 139646432772107)) (node (node (lf 15235080355) (lf 9371999934020294885434) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 6272640667264605274138) (lf 42336231399437) (lf 42336231399437)) (lf 3178761) (lf 9150359763266782461976))) (node (node (node (lf 79791760605869320014209030) (lf 136351925076026) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 1103469878763061256) (lf 4228243499) (lf 4228243499)) (lf 1810525) (lf 3195205)) (node (node (lf 10134659219) (lf 1053944574500093992) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 134703731114058) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369543845) (lf 3473785)) (node (node (lf 12550627475) (lf 918839882200645684) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 666609718046916620) (lf 117111478853765) (lf 117111478853765)) (lf 958565) (lf 918836583665713163)) (node (node (lf 125905692565637) (lf 8634112159970596012096) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 855771896036704288) (lf 6375989323) (lf 6375989323)) (lf 3195157) (lf 8633977029991542095896)))) (node (node (node (node (lf 1597573) (lf 11543085096) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 9371981927318366765128) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1008919579920498832) (lf 882806693175001126) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3195173)) (node (node (lf 112711552868493) (lf 123158993305676) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840803) (lf 134700107235348) (lf 3959840803) (lf 3959840803)) (lf 17114603743) (lf 3391829)) (node (node (lf 116558232961156) (lf 1053967664244621352) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325103) (lf 7453178234893030866952) (lf 12819325103) (lf 12819325103)) (lf 2040009) (lf 1143997876691730443)) (node (node (lf 12819095703) (lf 1144030862041055284) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 8191093040436098662420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 893021) (lf 1144042956669141003))) (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 9372062994310682837068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134154714382484) (lf 891820483057057840) (lf 134154714382484) (lf 134154714382484)) (lf 3326251)) (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (node (lf 12416508055) (lf 1103503965503078436) (lf 12416508055) (lf 12416508055)) (lf 15101321377) (lf 3514795)) (node (node (lf 18143619768329) (lf 7527172396562072010796) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 7305658325498614562824) (lf 1597507) (lf 1597507)) (lf 7315742797) (lf 15301640203)) (node (node (lf 1008911880453079184) (lf 8265060181606887161914) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 7453178242589612261398) (lf 1663051) (lf 1663051)) (lf 3187075) (lf 774702701744554008))) (node (node (node (lf 581639) (lf 15435874356) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 9150639026026098540640) (lf 103915460059277) (lf 103915460059277)) (lf 66526963769369) (lf 3391803)) (node (node (lf 9731940489) (lf 1026915279751708712) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 134703463465030) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15772442819) (lf 3285391)) (node (node (lf 101715094446217) (lf 9371954890327439704108) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505183301) (lf 5903624713299868942348) (lf 55530505183301) (lf 55530505183301)) (lf 1007715) (lf 954857684640038923)) (node (node (lf 1351717) (lf 9150485886046581620800) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 7453250302382673575962) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3293449) (lf 1008889885857579032))) (node (node (node (lf 900799099506311300) (lf 116561118134336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 134702523547656) (lf 7449600047) (lf 7449600047)) (lf 1567305453124878412) (lf 3162439)) (node (node (lf 12013723795) (lf 1035933474257109032) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 6051162634893771505672) (lf 12685107373) (lf 12685107373)) (lf 13208400242012121219142) (lf 3219847)) (node (node (lf 2214846487) (lf 1116998268757737524) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 738667310608580620) (lf 125908377182341) (lf 125908377182341)) (lf 2007269) (lf 1116994971498381370)) (node (node (lf 1026915284114751620) (lf 7822338331533634011208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 7453250307880231714852) (lf 7449862223) (lf 7449862223)) (lf 3162391) (lf 8265060162915189489688))))) (node (node (node (node (node (lf 155655) (lf 8486457120597125791768) (lf 155655) (lf 155655)) (node (lf 10847144907794660253702) (lf 8265096218100487585864) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966972619) (lf 882806693040783396) (lf 14966972619) (lf 14966972619)) (lf 3326231)) (node (node (lf 221195) (lf 136352327729216) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 1103463281961631756) (lf 35737416622125) (lf 35737416622125)) (lf 15101305037) (lf 3342663)) (node (node (lf 46732801155093) (lf 1026930672914726952) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956063) (lf 6124985639985762959368) (lf 69823350956063) (lf 69823350956063)) (lf 15504007335) (lf 3473789)) (node (node (lf 6375596059) (lf 1035937872303685684) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 5903633724897170210836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1684415537923154022) (lf 1117002668079775816))) (node (node (node (lf 1335435) (lf 13690830888) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 8634031101774372962380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51133264076821) (lf 101166210727974) (lf 51133264076821) (lf 51133264076821)) (lf 3260711)) (node (node (lf 918828891648401546) (lf 139651667968076) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824083) (lf 1103472079396962336) (lf 12550824083) (lf 12550824083)) (lf 1826975) (lf 3277145)) (node (node (lf 1252013892092182534) (lf 900814488306352172) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9371810785588751483038) (lf 6125057697579801018376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 109412288176133265261609034) (lf 425995)) (node (node (lf 53330676293663) (lf 1144039658134208564) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166948361) (lf 7231889370199221420052) (lf 48933166948361) (lf 48933166948361)) (lf 16376365244) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8486529211176512684116) (lf 26941055131685) (lf 26941055131685)) (node (lf 1622166) (lf 107764488273988) (lf 1622166) (lf 1622166)) (lf 3178801)) (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (node (lf 104465954128022) (lf 134701315194918) (lf 104465954128022) (lf 104465954128022)) (lf 7181475939) (lf 3457381)) (node (node (lf 48929945329673) (lf 9371846803936382615596) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 74772696662024) (lf 13624713411) (lf 13624713411)) (lf 69826438324327) (lf 16643981323)) (node (node (lf 2886000675) (lf 8634031091878768312378) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 828753600967917590) (lf 129206509478091) (lf 129206509478091)) (lf 3293443) (lf 774702702281457688))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (node (lf 103365704188044) (lf 9371999957110039068772) (lf 103365704188044) (lf 103365704188044)) (lf 14967087259) (lf 3309887)) (node (node (lf 1319057) (lf 105557411659816) (lf 1319057) (lf 1319057)) (node (lf 103916399648939) (lf 1103490773510832196) (lf 103916399648939) (lf 103916399648939)) (lf 13134604257418382426148) (lf 3391859)) (node (node (lf 828750302635278472) (lf 9150638997438796218412) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115943859833552900) (lf 828743704692031500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 679987) (lf 1053936880133685292)) (node (node (lf 55528357437477) (lf 9150539929242110165056) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832738501) (lf 738678305724858400) (lf 14832738501) (lf 14832738501)) (lf 3293453) (lf 7822284261949826400280)))) (node (node (node (node (lf 286739) (lf 8412724187497681911832) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 9150539933640156676168) (lf 15503581351) (lf 15503581351)) (node (lf 1843407) (lf 882795692824231972) (lf 1843407) (lf 1843407)) (lf 3244315)) (node (node (lf 1269899) (lf 123158724870216) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 1103503963892465676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1576312652513787934) (lf 3244363)) (node (node (lf 10182981059645284720644) (lf 1053954470104891432) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953575611) (lf 666607519023661064) (lf 12953575611) (lf 12953575611)) (lf 1892581) (lf 3383707)) (node (node (lf 10805829787) (lf 1008918473160097844) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 828750302298767380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 206716307144792) (lf 1053954472319729740))) (node (node (node (lf 1597603) (lf 15435874344) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 9150593979034708475980) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400632852) (lf 891803991590617126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457321)) (node (node (lf 253963) (lf 128657088397396) (lf 253963) (lf 253963)) (node (lf 11363716796102272647188) (lf 87969185333280) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332690018337) (lf 3211615)) (node (node (lf 1253527) (lf 7379535393577343860780) (lf 1253527) (lf 1253527)) (node (lf 175926223028256) (lf 7010501413119470108680) (lf 175926223028256) (lf 175926223028256)) (lf 109412288176132714901618730) (lf 13422362631)) (node (node (lf 10625756950164884619280) (lf 8633941019886220738618) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646791) (lf 81369766428692) (lf 1646791) (lf 1646791)) (lf 14093884496544902529086) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 12482723892) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 9371981933915436531796) (lf 59926403915789) (lf 59926403915789)) (lf 66526963769429) (lf 3375413)) (node (node (lf 1187857) (lf 139653681234026) (lf 1187857) (lf 1187857)) (node (lf 12953526425) (lf 134703328297008) (lf 12953526425) (lf 12953526425)) (lf 15504023779) (lf 3457383)) (node (node (lf 84122774184073) (lf 9371864818334892130348) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 7305766411889671651336) (lf 15235375299) (lf 15235375299)) (lf 13503516619794991923246) (lf 102258474024971)) (node (node (lf 15235063971) (lf 8634103149472806371386) (lf 15235063971) (lf 15235063971)) (node (lf 15772246211) (lf 6272613645666841002010) (lf 15772246211) (lf 15772246211)) (lf 3449251) (lf 8264916047727113371672))) (node (node (node (lf 79790579942186610048679940) (lf 125356808634426) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 1103458883646619656) (lf 4228259887) (lf 4228259887)) (lf 14899970202) (lf 3522881)) (node (node (lf 3422724115) (lf 918836583665713192) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 134703328641092) (lf 105015911211163) (lf 105015911211163)) (lf 15369789637) (lf 3408249)) (node (node (lf 1270046982769172490) (lf 1008908577555300404) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 125908377182403) (lf 7453151215494289850380) (lf 125908377182403) (lf 125908377182403)) (lf 1859763) (lf 125351036878859)) (node (node (lf 88255274414891845003001860) (lf 8634103152771341254720) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990904631520952460) (lf 882806692772347936) (lf 990904631520952460) (lf 990904631520952460)) (lf 3260687) (lf 7822320290746845429784)))) (node (node (node (node (lf 1138821) (lf 8634103130781108699160) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 9150593976835685220424) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843401) (lf 891803990382477350) (lf 1843401) (lf 1843401)) (lf 3211553)) (node (node (lf 9887797105876965343236) (lf 136352864600136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 134702523645972) (lf 3959857203) (lf 3959857203)) (lf 15101321423) (lf 3457357)) (node (node (lf 954846693886673028) (lf 1053958868151468072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575599) (lf 7305586267904576503816) (lf 12953575599) (lf 12953575599)) (lf 16711999689) (lf 3539327)) (node (node (lf 10671579287) (lf 1026937269984591924) (lf 10671579287) (lf 10671579287)) (node (lf 15503794375) (lf 7231862348601457147924) (lf 15503794375) (lf 15503794375)) (lf 1007675) (lf 1053965465221333003))) (node (node (node (lf 2483101701) (lf 11543150636) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 9371972922318135263308) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330671253) (lf 891806190613872682) (lf 121510330671253) (lf 121510330671253)) (lf 3244331)) (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (node (lf 12416606359) (lf 1103489671851704356) (lf 12416606359) (lf 12416606359)) (lf 1585320401457348640) (lf 3408225)) (node (node (lf 18143619768341) (lf 9371783753541599313964) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115624304800) (lf 8191093033839028895752) (lf 106115624304800) (lf 106115624304800)) (lf 15772237994) (lf 14227767303)) (node (node (lf 864779649745617040) (lf 9150485882748046737466) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490495625) (lf 7305793440084505690132) (lf 13490495625) (lf 13490495625)) (lf 2089150) (lf 128653061865496))) (node (node (node (lf 73735) (lf 14227767348) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 9150612004428334268512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 66526426865689) (lf 3506485)) (node (node (lf 2214731785) (lf 900814488306286632) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 134705073340464) (lf 1531963) (lf 1531963)) (lf 15772475619) (lf 3457387)) (node (node (lf 101715094462601) (lf 9150539918246993887276) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412128323) (lf 74774173384712) (lf 46734412128323) (lf 46734412128323)) (lf 974947) (lf 837764092583575563)) (node (node (lf 12013887651) (lf 9372062984415078187066) (lf 12013887651) (lf 12013887651)) (node (lf 59928551661581) (lf 828753601236353050) (lf 59928551661581) (lf 59928551661581)) (lf 3211529) (lf 900803493190074392))) (node (node (node (lf 110511187370117) (lf 139650460008506) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468971) (lf 1103472077786349576) (lf 7449468971) (lf 7449468971)) (lf 6510321749) (lf 3227973)) (node (node (lf 10403094675) (lf 1116994970222805032) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 134705073340504) (lf 846779546229620890) (lf 846779546229620890)) (lf 1099004218327990436) (lf 3506553)) (node (node (lf 837756402512576650) (lf 1008911876090232884) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377247941) (lf 6272586616372495335436) (lf 125908377247941) (lf 125908377247941)) (lf 958549) (lf 954865381221548043)) (node (node (lf 94569074278532) (lf 9371981922920320254016) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 828753601907441700) (lf 7449731147) (lf 7449731147)) (lf 3227925) (lf 9150485864056349065240)))) (node (node (node (node (lf 1204359) (lf 426024) (lf 1204359) (lf 1204359)) (node (lf 1333091880732491784) (lf 9150639012831959007304) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1744981) (lf 891813892429758502) (lf 1744981) (lf 1744981)) (lf 3227941)) (node (node (lf 112711552835717) (lf 125358016593996) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532083) (lf 1103472078725873686) (lf 1532083) (lf 1532083)) (lf 140202833862863) (lf 3424597)) (node (node (lf 116558434312324) (lf 1117018059967332392) (lf 116558434312324) (lf 116558434312324)) (node (lf 12819325087) (lf 6051252706886319079432) (lf 12819325087) (lf 12819325087)) (lf 136354878750920) (lf 327691)) (node (node (lf 14966579351) (lf 1026943867054456884) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 738671710131486740) (lf 1646665) (lf 1646665)) (lf 1711434936395595868) (lf 1144050654123114616))) (node (node (node (lf 4630683653) (lf 112161729380396) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 8412724220483030745172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1098999269653250196) (lf 107758045659184) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3391789)) (node (node (lf 1302667) (lf 126459138850916) (lf 1302667) (lf 1302667)) (node (lf 12819259559) (lf 134701314867238) (lf 12819259559) (lf 12819259559)) (lf 15101304993) (lf 3162467)) (node (node (lf 48930482233367) (lf 7822320301741961707564) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 747672310840082440) (lf 4765294659) (lf 4765294659)) (lf 7315742765) (lf 15435874311)) (node (node (lf 8265006124671624741008) (lf 8633995063081749282874) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12175202411205714526218) (lf 6051252714582900473878) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3195139) (lf 83566373699608))) (node (node (node (lf 1122439) (lf 15704342580) (lf 1122439) (lf 1122439)) (node (lf 103365704237220) (lf 9372063005305799114848) (lf 103365704237220) (lf 103365704237220)) (lf 66526426767385) (lf 3473723)) (node (node (lf 10805715085) (lf 1053936877918584872) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 16443179096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15772442787) (lf 3309935)) (node (node (lf 101715631349897) (lf 8634103141776224976940) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042054213) (lf 6051198665889813790732) (lf 55531042054213) (lf 55531042054213)) (lf 1007699) (lf 1008900880973791243)) (node (node (lf 29139809902627) (lf 7822338327135587500096) (lf 29139809902627) (lf 29139809902627)) (node (lf 13758980293) (lf 909811792090628122) (lf 13758980293) (lf 13758980293)) (lf 3326217) (lf 1026904284635496472))) (node (node (node (lf 900803497552822404) (lf 123158187999296) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 1103489669972656136) (lf 11745452199) (lf 11745452199)) (lf 1843421) (lf 3211591)) (node (node (lf 12013756563) (lf 1053947873035026472) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 6272523563778688778248) (lf 12953559213) (lf 12953559213)) (lf 13208400242012121219110) (lf 3375485)) (node (node (lf 4228128799) (lf 1144019866924613684) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 828753600296828940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007253) (lf 1144016568389681163)) (node (node (lf 125355869642884) (lf 8265060189303468556360) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695947) (lf 765702102512386084) (lf 1695947) (lf 1695947)) (lf 3211543) (lf 8633995044390051610648))))))
set_option maxRecDepth 524288 in
private def p22555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af435d46a38d7a1a8a34cc6bd0d311b4637186d68d9f1b8c36746978dc61a5a363c6e30d8d15a638785688cd31c3c368447d8cd211f236ec6690dc11aa633486a88d6b1ad436f46b18dba1ac2353c6dd0d4d186e36e861a8ceb1bf433a461d8dfa18722cfc70b0b3d1b96384859e8d7f1c042cf46ab8e0e167a2e5c7050b3d161e37485868ad31b942b444cd8d7e133223ec6ab08f900562e580148b8f171c00a45c58b8a00522e0c5c1002916ee2dd801499eb035c02b8cf4996f016c65b4ccf81e601646674cfb81ba01046654c8f8af233ea646c091191910ee0488c8e814b023405243d181260f42108c0630421090e04882428477024411d423d812208f211fc091047d09060488240873b15fc21d407b80ca0e7202fc05f00f5020602f80808147023405140a1811a0282053c08d014d13de2be84f6887b15fc21e44398afe10e221fc57f087d01f602f807c82ef023c0bb4ce981ca33a267accf500dd34fe26e80309a7b0bfc12f4123830a016c091463980920452308c6390c21199e35a86669a77169419a46938cd21a4a03cc04300f1182e37d860a9a13021406a824d007a0252314c0151a1218a269cc1c903f517be1cb8446816702cc2f786dd0d62123a69bc05f008a01f269ac4090a1934ce2f780b29a6306442224d2f8042006c696c3b300f934ae20180cc80f3053c03c45f98dba17e2694c67d0ba932de1398cb69a4f05240d74d258cfe1a3637e868c8bd3015c05985e90df61754039800303fd348e22082cc8be300cc04c4553816617c435a86df0aa517b605985ed0bb201ca690c5ab0925049602b813d02490f0e29283c29a3f16ac186468180ae1a02332c0b30bde1b74332830a9a3b17a405941ff83fe0812373c7030dce15a268dc13d01ae085c1368cc085270cac1494ceb8b56154a660c05719d61ad43148203001e000c6604ceb80ae17743028cea998f180430745bf802a02cc66385be8c771ad431d4cc98122332233bc6eb0ced34660e582628d0f19a4343425b8096096c0e581f68bd717ac0594cf599ea06b268bc5d90bc5048e0798122844f0b641134d158112089a680c5731a010cc614583309a270c141964d118e221976381865c8c731b7431c45e78c761ad42f34d0f8de219b2686c85f1a171edc08388ae9a131ad42e34d078b1a34162cf86ef0e061c02681c6550c5f1b8c3174d018b021632378c6f30de133fe2f880b28d3b1c0c34e4cfd8af20a5c1564cfb852e0aaa67cc0df19b51c36387870d194517d62fa86fd0bad172606e85c8996302e405f8cb099cb15e414b8ce48c6b08a40598cc70c6918ce37d863299ef017c07283bb01011896375862499eb18642ecc6eb0bb133b602c812499bb016466e4ce58556325c16e465b8e1e196a66cc579055632742c64cb58c6a339414745e18dfa178262bccb5051d174e2b4859f18ae1b922d8c5d30b61170e2b985d31945081e05985ed0b86189410346238c46188637e86348be7016c67645cd81aa093414745c9811a33622dec687016617342f940058c4218a42de85c90baa1a140024cf38bda02ca340c0b30bd217b42de85c30baa1a04002c00500e533c6375868099df18a435a868499db071c1024ceb80de00040914ce9808a31aa673c5e119cb1bf43244ce3812633861ff80cc99bf337c05946018dd6180266fc6010dd617b266ec0b30bda170c300812a8c9b17243264005800a0e3a66dc08d196117f637d85fc99b301040504cd780de32ce0598cb30ba9335636e861099a70eac1c14cd182ae111a667c1830245333637d86209997017c03c460d8dfa1832664c1cb048519f637d867c998f1bf42f54cc58c2a06ba661c0b30bda170c30081248c07180c36e86269983048c0378cbf8bfa1bec2ea4cbd8dfa17d265dc5c90c5132e638886d38e061b4a0ffc629016617242f841f983f2006c0ff4cb7838e080a65ac0b30c8e32ce37d85e899630124050407f80be01fa657c5810b5e313e627858a995b007401781f698bf011c62f45d38e1a174c37fc6ff0b3d31462c08c5099570b3c09782a1058d32a62bf8371091210e264bcc970cb516462bf859083ab074c0ea8570994f04bc1644ca58b06162a651c5811935324e649865a993b1bbc328c7030ca1173e37885cf0cda0cb225bc59f096e327438042d18af60b442c84ca1839a00c264fc1a9065d327638186b69937164c2d846538ca60cbc2e7866c99331c3464bc70f0c9d32561568c6d8b3e31b4329469f8906169a304c6f30d3d17462e8860899271c3c3764c918de6194a647c2810475323613f823c991712cc35cc6f10de61ae2644c019005a0e02643c4410201321617f82fb1261320e07a811499030a3c31086fb0c8d31fe17e82f68cc71bec3314c7d85fe169a63dc0bd019206e263cc68318ef1b743014c7580ca1014639c39d18e314142b84c6f8b3e1b14636c6f30e0907360e681cf0ae11ab6071819102a606e20e0c6fb0d5906ee0e080b9037531ae02f83bb00f931a62bd859098cf031c0de4c5d80be3172632c4bf0b4d318e2008c6180ca0eac1a2839c98bf017c0728c5d876e01f262dc05f08020ec41ce4c598b3e0cb438087030cd5315e38786fe98ab15cc2c684e70d871bbc321c7030d85094e129859f0c861b8c3834c53890e169a628c58d0b5e313e3768c4d8e1e1c322c5c5730b15) (q (ReplayFast.packedGroup 6 0x11b4727cdcd089539360c98de89c970f341f74e49898a150427283d90d321b22723c54303ce0a2c12b4d63812602446b14c6d8af231b2722cb39183a0e8c60f4e438d9618c410d4e4199220aaa71fc1e709d938f637284b49c771a8c216478d8a8a1e3271cc6ef0ca233f23b1c09301221d8a71bc2ad0ecf196437c858a8ec7150429e87631ab61d9a013c08d002e024401381fb04c938d62738e338d8e1952718c2ff0f1d38be242839c98db31b46474e2d8dde19446474e2b898e139a3c6c093012214fc2a1878c9c53024c047848108e5389e2178e25855a388e32c86a49c43005c01381f69c3f00cc0374e1d8d561b1c2724e1b899e15c26d0c017004e07ea294cda10a511e3e046809104c51e363c78d5b0f19386604980910a6d38362cb8e0c9c230ab432c8e109c2f00cc0388d170be1385617f833a9b5b36b42e54e139b9210b2708c6f90b19383e13f81d10421029602680a4920b2454485835d1209383629f82230dfe196c16d4e0b83ae07642b84e0983920842703c3f7068613ec1ca4e0589f60e4a701c48308dd380604583f50d7937fe0a081289bfb066417781769bf716142d74df9832a03326fbc1cb047537d638686ec8d871b0c2c64def80c237ba6f9c4c709d530fe1a183f3074a30fc1c64df196e205045ac4def80ca11222f3c2490bcd37b6027811a8bcf02542f38d149bd714941e046e58d761b926a5c03f1a9537a60488281019917d61d384290bea01c26f3c0eb01e62d6a2fac5f5021537962eb85e10129330e02c8cc29bc7014c6f0c4f503f5377e02980309bbb09ac0e282470451376e06580bd0422006c03e4dcd880a373266fc17d19be04a221dc2ef08753766648866c9baf0c3c14f82f29bab06d419d4dd3898a139a38ac6bb0e29374624285a69b9f121421c411f81ee05da08cc11f003204626e6c34b00f5372e36286d4870f0abc2b284ea86ff0dfc00e83869b931a8c3724dc789020e726cac53b1b29371634e864309ca158c21643dd88f60d841ee4dc3860a0b7a6e0c4d11b7f0f342994dbd86ee10fa295c53f0dfe19a42954dbb825e112a6dcc6ab0da214b26dbc37709ed36d609782c69b6713442994db189060f342364daf825e11126d6c609085d36ae2c0858a9b531bbc2c54da786a613926d2c4d509a600c26d1c2fd0b4d368636886aa9b3f08cc29a4d9d852e0b826cdc1cb0479365604580891b293666682858a9b2f106c0664d95898e14b26c9c08d01be03326c8c01903ed363e24184729b1b01340514d6581ce3592694c38f1a5201ca695c19501ce34aa185c26f06560c2a6c5c4d70a651996137832b0cc930fe6948070987b30fc62083a7187930fe1d183a5187d362602080a29b0f128c2364d85832e03ec0bb4c5d808e31726c1c32b02fe33d26c0c47f092a11b26bfc0f71afb063c0bb4d7b848e33aa69fc4df1a7d35e627085709aef0d342b844918d6212426bac40100f535ce1dd80809ae301840ce80cc9adf12f40df449d893a16e26b6c0711ad7345c04b4d69898a13aa6b3c0cb0839359625e81bc86270c4c0664d6389ae14e26b0c33f0719357e0d780970bc2185a6aec47b0b3d356e26885388bc717dc2f14d1d81b600ec68e4d59852e0b6a6abc0e518d53556244839c9a3b092468e4d53839a07ea6a8c4010839353e01783829a9b010406e8c6a998b1af46624d4b8852042a65ac0db1969331e6768cc702d9352624485a69a8f07340fe4d45868a01ea6a1c03b012935061a283ad070934b663b8cec996b09ac65a4d21868a0e12380c0490e01347604a85e70451346e3008cec99df039c0dc4ceb84d6071465accb5045133961a485709997064c0db4caf893a16d263ac15918e7010c6654c518d7612ca387c0e708391c2e34c86e48257189c63b812a8e13189465b470781ea1c160a881148e0704f4667470181c2028237eccef071d1bee1fe8cea83ff016c0ff420780b6081a2d8c5930b611bce0328c72800b017400246eb869631d2113c089044d0a4e13782928787022c1e146e987fa34822e1c5930b851b8e2c98c508dc30194696412582fa049236fc17d1a3517c604285f08db7165c67246d78b2632ba039c05700e501be02b806e80e3015c038407580ae01d2297c5950a5d14ae2ca852a8a5b165429645298b2a14a2293c5950a4d13a62ba84e889d715d4275420380b6080a04cc085013108a6044822882db021c0b64171810e05c21c8c05d07210e3e02e838e812b021404a43c181160f021c6c05d07190e5602e8394872701741c9416f810e05ba104c05b0411081602d820482570164095412780b2049a094c05902510efe04583be812f021404b42af8af20aba156c57905590ac62bc82b0886315dc21844358aee10d2219c577086510be2bb842e855715e4155422b811208aa2c6c5730b1916b62c985ac85b7165c16d42e18b2e0b8216fc59705bd0b762cb82dc8b1f15cc2c7442d8aee10b22d7c5930b5d16ce2c985b289db15d427644e58aea1392273c57509cd01e603080788d9b1bcc36646898de61a22362c6f30d891afe38186be8d2b1c0c34a463f8e0618fa2e0c6eb0b81187e375861e8bef1bac2fb45878df6161a266c6fb09991af637d8d1c8b771bec2dd468b8df61b6a338c6fb0d1519be338866e8cc319c433046598ce21962322c6710c8918c633886308d77) (ReplayFast.packedGroup 6 0xac278ec5950aee22d4462884508ee3c727b3c85f1e8237bc42d8413106e3d9c7b4c47710b13d9e2bb8f3903ce207a7b2cc8d1db13d8e2ad858c9ec315ec72b4f1d8b0214fc78e4f458b061632778c4c71de1231e2bb85cb0d8a13ac2628513118d3ade75b8f449ebf15dc46588bd0b063c727adc5271eb52d2e5a5859e9d6f00bc00e8eb68a4f132c2a385269ebb172c3628ebc9eb7144c45f4f5985f60a7c18782f49d6f0d3c1a38eb69eaf13dc28d83809eab3d4444d847911513d4623d847711393bb602580a2855f1b2436586590d463d441574e279c4e3bb27a9c04b1dc53d462b384329e9f14f429d8a349e9b15dc6824f4b8a7a14ec44f4f4988fe368a7a3c1e91ba53d161ff83d09e87195c32c86a30b3e157c2194def9bde3d0679e84429e7f15e46cc4f3d869610141e84f3b8a761afa79cc595098e14ec79bcc6f09cd37be6f782fd07c2098a72ec595098e14ec72e4f359dc21caa799cf150b153cc6244837708713cbe2c986e49e5b024c21c8347006203dc1ce4f2b8ae615d44d24d7f9afe1302794c48907be10e2793c0e500f93c96016801d02353c8e08182ac9e430c842dc4c97992e3562649c3051a02324c6ac4c9d99fa32746804f019e021c4a78fc44f08a6285264ccc990b5d3c762278d989ddb162c37786510d3a3bb278dc567085d39fe73f858e9df7164c77d4f198dde163a74ac6bf0b961bbc6488e950b1937266e484329e2f041c3dd4f159d161bba783c53b098e3c1c72a4f13820e1ea2080c13102013c4602981fa9e1f07a44604f0d8a7627a2785c01d03f53c262bd85a68d731ae42c74d9d9b3a325c6474f079b9614b26f7c4831bde11ba6facdf50b1514be26585470a5d3c1618289d0818b03140184f0386f607d427b4f018de2340277fc5730aee266a77ec18f01993bee35f8ef98dde340266fc05919bd3bde1d784488db70c1436d4ef5889a113c44b4ef3889a113c50d4ef18b023152711c4351c460ac26dcc5751b7137be6f78eef9b0a11126f7c3c5012637bc20a822d02e603326dcc5950a7636e2776c42f0ace0ab26dcc4c71b713bae2c985811b313416682858e9dd3113422789889357164c2ca89aa8fc3113c22887e0844f0fdc113417184de05c275dc0d31d750f0604283c09c930d747244d2781ae349a68ec26b1a393b2629d8ec89dcf03b47524b0f807a2c3a72ac53b1ca9392e2418e4a9dcb15fc2b84e0587f63812149c0db05250f0e1fb83c28dd3063437446e38ae61b8a6f9c53b1be53b8e07080a29acb06546b245f181a217c23b1c5450ec51b7602086dc8f1314543c4400589f60012770c0870112367276fc5930d553b760f582549db7040c1584ed9853e0b12295c5950a550c6e18d85b69daf079c2a18dd29dab190c3164ed3805600640fd4ed181b2001273bc0e1014d001673b80049d9f12942214ecd894a11ba765c04f02393b261b08df292070d841af8902980700cc6014d89838609e4101414f81ba362208bc04301ea053c08b4ec78336047a762c57119ca379626d8030989f16046274c8d83a23232601c0d11bca01ba5fccbf9042e300a1e5c4dd079614ca761cec31d8a20dc0f488449d8b07940f3885a9d87207441681eb103d3b0600e81149d7f08cc12f4ebd8a82139272cc583098a39642c646e7898a163437786430dce1664272461389f6184a627cc4f0b593aee01d8d5e9ccb070c7324eb9820638ba372c6e509753ace0be8eb29d6f07dc27b4eb598f20e52759c0db19853ac60be8eaf81d633b2756c3df1b8e0e02755c41d1c5e0e02754c3051d313a9e1f585a69807085460140978076034c04b4ea58076042a751c5f70c1d178e01d80d30bc53a8629f8d989d3f122421f4b0f849a0262583cb0709f62c3a622c1c304052d2e32c82b096932d245a583a718892d261d283a11691000606c821704da1af466185d5000201ba0ffc1c703fd3a762a181eb05623a6e71984ec8be709cc2f94e999bea3402732c2131cc91d9e3b38cfc9d2f122421c4e958ab60ab2749c68319e231dc679800919d93a46263853b09cd3a3e26284e49d1b09e46604e8b8ca20ac2744c03319ad3a1e2be85a6971304f45c44dbd891236f2742c5810b593a0e13c8cde8b7b16f41ca4ca3860a328a740c343077d39fe3778e7d8ca20aaa73dc1e9191d38e671c858e8bc7025c2f1810a9cf311dc25a4e778026000c6944e3f8a8638fa73ac5d50cfa0e32739c2171809305e083843497f32fe410c8c16968f084c10a8b469ce338cc155406180ca0184223412b82560822737c32d1cdb19bc38b4e6b85f60cda600c217042a3002734c01307290c2e0bf830a9ccf32fc0944e6584da07fa002c0050409398e121823d053e398617e82f48d230cfc1d0838c8c77070c309c27b0409179e2848e088a9f03b40b643c184e2035467942278782153c35a869082e30b64124822702e2000400785e6844f184c66a863b0bca089c00180949a3f063413e8d1e8bcf09ac2f34e5f80b2062c67f4d87869e15c2663c483078a361a079c18301e604dc66346dd81ba01f2315c62b0dba153a72ec6ab0da2149a6ebc2fb1bad396e42d87b3020e22aa72cc6ef0c86139272bc2fb0b4d1a96021807e870f0d7c1c384310ac6159c2758e3305590e1e35086a50d8e19641c34e5586be394e26384e49c4f15642ad8e269ca3))) (q (ReplayFast.packedGroup 6 0xa2c10f4d678176359a6c8c02b1b212f0e1a38030936326c44d98453138526c622789b09713006c0178f5696332c645c88b8916192c665928b1902862f0a592c13702722c9277fc25f066e300614082428ca7194c1554bf58af23bfa5e5c12f194e0b1c5a1c28304212cb6204807a94bf0c141974a53902a37646474a43985230ec5a88bf50dbe2f2a510c3cf1b6528664ed8570940f03ac0be8cc28dcb11e437249cd939a2cb46008bf68437079410d49b188b226c24f6c1e5191d279e05d80b9064d277615b8446927f2504227893e93b70a844ed4945928a256c2268956939b27345a149db854600c24c4c40308391fc63f887ef08ba281a3f8c457089e1fc2000c05b00010a9e4c482a71f72290a4e6c21904262ce24e4c2a30ae126de4e689c9089a26da4c2ca2114322612165c12f05951fde3fb89dd13ce11344f647f78fee114c22789da94432884529844d14bd2866229844f14313f4618282da968730546008b428237014408d4fcf81f215c27e6c193064d3f2e16982c49f93323c1828c969f8f38b46804e859e023a12189c311062538d60f58e348f933f1c22984570f913f1e49f845f0f993a6e74d82aa9f6307ac7d84fc5864216da24ec32109393f0e1b08fc29d4307ac75046458c8a095a7e1c35f14093eb67d684e69bcb15c426cc4d91bc93e761b5843e89d7150c2754df58b0237d2275c57503d6172c3628c9105620aac081856509d610fa78dc29f1f3a3b62304c451020e172c64a86091e3513ae1a984ea9f830b4c6344f6f8b2a3dba322c6450d951efe0f387be9f7f07ac715ce711c553ef664f8f399bb20ab2764c5751e7131be2ca857718de3b227ddc04902353ee622d8a0e9e83032420e4eeb8ae63baa774c5930b2a29aa2d9c6bf0e2216ca522c40707a128b622b8f40942f0b3c6da49d9889a0d6c21683d90d2e1a824a4c9490a8a14f44aa4949944e14fc4a4499b825e0b321c0c01b005e0e024acc57d1c35252e4ac853d0a7e252a4acca2d0a8a25624c4c989054d2656227845308ae1fc24c4c45108aa285a4c2ca4508b228423fbc7f713c92056145832c9017202c4c489a1089a266a405c80b1dd211644c1480b930a114c4ca47f788b22762153c8150fee113440542a5854a0a9c01841db89aa076a64ac57919293ede1a383d09f6b160471b49678afa0a9426a85708dcb116c372494d92ce14f429f894c92cf259c2a28a3a9e47159c7914e6f9cde16ba7d9c1e505553c8e791843e9ecb375c1878f649f6334047d7cc550dde159473e4fad8ab639c27d5c5930b0215046834fa99e2a163a7d3c1e910613b6e76d8dc69f4b23042a188489f47120421c4fa189b615c27cfc1eb03d223827cecc8d05e53e6e17b82f5050208f2682c5731a093e662bf84891cad341e2b98d069b3315cc6cc4f978ade0bca7cac29f1dc93e4e24084391b8e0d1c7c8c05107053e362c08f8c9f1f11e445b4f3f9e7e3e362c188ca947316042c18a389f1706a43dc40239f16008a796c53b0a7e2112778c53b1de1008e215848108de0ffc1e8802f004600747964e359c6a0ac27c5cf2908553e2614f831d05e53e1e452847911753e1645a8479113d3e0e0818dc69f0311e443d4f7f917a11e44534f7d90b211e442a4f7b8902014c027843e9ef30a2c62c4f7783d638922e7c5cf0b193dd66458daa9ee70a7c17c46c38a761b0c7294cb98a4e32e47b34f718a861afa71dce3b0d9123560f581e911a93dbe6378e52885f041c2174f4d8cb23d327b6c54106c2231a336c6c50cd93dae02983849ecf151c2c285ac9ebf0a542b84f5b86c237127a6c55b05553d060838e269e3b113c7a64ef18a7e24e2712c1e5122937be71284348cd311ec355442b8b6a10aa2c5c4c50b063152215cf411bde10ac334851b111a22cc42088af0a7e1464458858b082622a22c5c3bd0b0211642c586ef0da6149c28788ac8cd310ac6f783bd10ae3bc44598841115e22ac29f81eb098e144c273866911593bc621588af1bde10ac42b88410a7e22cc45588b103d63bc2750c1e911b5384e71982b088573d04209842b0a32384a372c1a90dc9384e7098def0856146c1de8ea11e3a167423b888f117622e422985810b161bbc36985270a1e22da78ecf5b1e3a114c227888e9eb7164c2bb83bd119a212c29f86ab0da2149c28788c89e3b160471381070b263cfc78e853f1b5e1eda78ece27020e36bc3d14ea1909a22f446888cf08ee165429f850f1ebd384e7a0842b1356218c2098def106e217c29f8577077a216423b8e130d561b44293851110b9384e6f7885910c215dc2278581106e3a8442f4df3853e0b22215cf41082610aa463c5771c2510ae2158def1be6230442f88b9119e212446684770b2607ac2a188c706be147444a4df3885637bc1de8f1d077a3d6c6f981eb1ece11dc45d88bd098e14ec28984e7116e19a636086690a4d3d9e0f585771e71397608387aa9be714ec2ca8577109a210c23b8e5d0d56151c3638e551be53d6e29d85950aee218442c84770d561b1c28e8e5510a53c762ca8577116a230c462884508ee14fc35586d11eb510ae7a08def0856104c46088b9119e212423b844f0b26150c7a64df3907a1454423442b9ece3d046f784131e3a10ac22b844f1b5e1ec2215c53b0b2a3d3423b88bd108616040f5858b0dde190c3288df30856) (q (ReplayFast.packedGroup 6 0x5c60c2817095ff2bfc594824d1681356e0f48f151a01345e436847710d533460168d8f156f40c42364aa9916211dc45d4aa78b3a417254fc47711552a262688d9e902302440498d5a900f0c148018a5e8fc715f42bf8acf1a822b422f8cd170be11f763218e7d0aca13a23e1c5411f590ee61dc880708430ebc22343b987721f8c2bf87dd11190ee6403839f08420ee42bd87e30afe202c40887c291b703ac0934811888a0b3c6b247c38206168c0b280e30dba1f6c03e8ab5008e2b6c21482670f85201e09784208fc70ee421081350952201c0aa815314fa00d43f18429074e118435385db00e203645664807877212f422247e587c636323f1cadb076a15f42bf841306fd1f5e2b282aa8773108408183b9025e05823e1c7d70afa15fc3e188da8faf15f42bf8f768f9b40d403843b988421f5c21487cd07660ee46688ada8f9b10a42be85a30dba1f6c62f87cd156d1f762bd8ef51176114c44747d787761f5c3ee47e18dba15f40ee87cc8fbb108409a87dd19d22ad40ab8a9f01d63ac42ff8cbd07761b747528a888fb715f402281fb039607e42d187da8fbb15f45548aa702ae07e402281fb0396111c2d183b30fb71b7413147d783ba15f42d186dd0f9b099c76147c383d2254a3e0c1e712551b9e0718d7288431084373845708be11743e084430afe0ebc44647c18afe125445446e7a0ca41a2210c4210af61ee2210c57b0afe10843ed87e10fba114c84087d6884341fc210857f0f8607a42d086e706a61f0440385150fde11641ae8dc508261fea3e0c56b0afe160c2c58cd90a76150c14b87c08dcf15fc3e181e90f9a201c2c186e70ace33623e6c57f0f8615ac28a87ef08b2200c657880d0b02418c7d886c30f831f943e68d9f10111086229842920fe15ac2bf842120f61f042c090631f621b0c3f187c91b3e1fd2210d07f2102108421486e70a2a2042840c49520f941fe2be857f1cb541f61d78442a0f715fc3f88caf0ff1416e2a1905aa0f308cc6eb46e7898a160c2c686e70dde0aa432184e8a0cb15ec22b9064a0ef09b410250758bc2025a839c3e91b19407e2628e1c9edf14ec7b74d319a62018480f80cc936f26c44db50718af615fc405857d128a07ac779ca4b1de6295a836c45320d941be5098ef3141141b622c8a3ea0d715f42bf8d209a63065469850698af615fc4584811889e115c4085067916241960838860a01f00fc807506383d23f1a830cd8f20bf3b1c236505b83d63eb26e2c45320b536a66e28da89a9f006c6a7504ba0960e7282ec1e91f59416e21c88029703066c5c05059890611b27d8c5810a863ec282bc12f088d41562bf84810b4d414e01d80d3012a151404b50518af22182827c5a504c51c161ce87050871413671784852097014421c5049825e0592823c4d70a69320612680d51901411607b846e800b0fec002504381ce1302820c91f11da07ac470503783ca079c4d24bc5806e40da589cb1302922f12589cb35027e2c4a81fc2171ff107560ea8210a07b00a41c1503b80660252382c0f500a21c1211dce0b047540e61a48382a06f086403750358bb61a9c2305033806601c27dbc3ff1f6d298600c8a60a063066c0bb4b778112021c5bb41fd89e607f2530c02d0705295645b87b50352220a523ca55148e113c530502f911222f40d487baa05b0ff4259502b879a363a814c47f093211ba813c4811d993ebe09781669f5b3ebc2ab8fac9f5f3ebc2c641fd80a607f22d6c5830a8e16b21a7c46f08e60d3c5225025894a16d23e7d0250f9e113c3e6495b92ae256c22887d4a04b117422b8950a0470ffc2995021879e11b2768c2ff066d29961368ed0947729942a08a3aa03f34ac200844299c3063c04780e719c117b602b85eca03b1424630501b806a03b406b816d1fca01c280cc18b1d5d405e1fc8690a02b024413f80cca0270fcc1a1838c9adb03b40bd816c847f0e9c1ea8d6c83b308fc11d81d90a65349e25781811a4d40460c88155037117d601a85f4a01f0cfc1d0842906c940362688534a007400c335500b890211ba5e2c13d1789402606c8072a00f135c6cf4fb5852e3ed2802c4790d7d12e637b86bb035612e2801c65d20030a5c16e46b38cce1aca7ffc56f05913c8e3288597052e15a435f84751e453ff6110825e9ff7367c1198f968c53070c3148d889d6304dc7584e538a76394a75fc2fd1d7d2c3e06a8b0e9a87034c6a14fdb88fe3f6a619c59318653cae2bc8f2a9a3704ec68d46fb84fa1bea373c5750dcd3a0e02d8e828ccb05fc3324e9380b23a4a37ec4fb0dfa184a7fcc6270bb601bc00182049ee315d47b8471589661c5464d449f893e16d279ccf3914bd3fde24a8f1f9e3e283422c8a409feb011c03f4ff3811a024c1f74ff1811e024c2394fef82623fb62238feb965a11127f4c13105913f9e14b83050ca5031606080c49fcb18342eb4b8989aa2e227f1cc9313613f8614f8ca69fbf05542244c99860a32646474fdd88ba288a7edc49508dd3f6614b8fd69867165c2ca89d492e7165c4b94c058a8a14fc4df4bff8ab6326a5e1c2211ab1294e047809105ed27661828a528e1711dc4ec83d90abe1c2a5c1c09317852e060d082f496fb2df46198b83049630125becb7d048e09345c04b7d96fa09245ff4fd7860a0b727eac47709753f4e162899b05a93d0605c8f409f73) (ReplayFast.packedGroup 6 0x13e41d9807a83ff057c5ae805b03a633fc32681ff16c60a041498b688bd3074c27d8e6519d22d7a07eca5d00b603ec5ad8087072a33cc6788cff197603f45b684fb1cd2184a07eca5d01f62d6c0438395003e032c07e802d150e02e41cf86f2817317a42f684f9007202e2358c6fd00b6074c52e801f01f62d6c043839519fe193465d86b116d2316c57d815f05262d7262dca5d00b603ec5ad8087072a33cc2208b6d211a4252358c28116c6071c30986b094bb007c07d8b5b072a02a40c3817b030a2dcc5ae8b6902be0a0c5ba8afb16ca2d8410b844116da42340024a51875e01ea50fc0e716b926561d786f2803f007c5b482bb16cd1ac62208b6c803f426c5b0801f004a00345ba86b1019e0334200840307fe2db45b98b6f1c0e287c37446b196ea03ec5ad818521362d8402d8087072a1bf46998cf30d6233c4096899516da1fc47028b6b073e3fd4847499588821ba45b946fd81fa03ec1fe83fb16e6321c5b6450b8a1615c21cac39514a22dd237dc2a11f411b9e10b9008871f0e3c5b08685a12e2d921c7c039067e0fec1d084f9071e1a1c2ef8b6501b201c4301c2bd1be10e4e06b814900e109e67078b6082af2dc45b28c5f01ca09e45b68b6b067e0e845b38d2f02be2d7406d815716b205f40948e93071909e64ca8b2d04f209ee2848b6084f311045ba812582be2d745ac817d214e09ea091c279001502e66308b6a801b049457d815f16ba00345b08b6504da036c0928afb077602e4091819b826a0202091c12316e61ad4342808700122d6c0cb819916b2180c1c941238246067c5ac412383362d6c0d08b69001a2d8409186038c062da40068b61024a2bec6748b5f214a3622342c12515f60eec0068b6100b605e46998c770dce1a145ac46e78172200a0abc15701011a160928afb02be2d740068b610726379c0cc8e8316d10e4e0bc8cec824b0e4c5b48193033a06645ae8b591bce1a1463b81248d0b0e4c5b481a116e606640c98b5d01ae1ad45ad8087001a2d8402d81790d0a34ca35ac3fd16e91a16006839596c209b45b2439396ca0e4c5ac819116ba035c0cb8b5b010e067c5b9800d16c2085c0068b6104f2016c0bc829316ea41ac32343938dfa00345b0908b001a2d840bc8e8d01b22d9216cce0b0485074e06d80d916ba057c57d412b81b22f12006d09b001a2d640af8b5d072a2dd45ac81d302562db20e9c0c70dce07462848210801b2d640068179018e2bec37e81d101ae2dc46ff8c770bb601d403783a5006e2db42f38b5e83a32d740c98b69032a2dcc0c78b5b018e074410884f916ea333c30286b50df507465ae819316d2063c5ad800d03a607445b182f905b22082006d09d07262bec37e800c87270e4c0af8b5d0a122dd45b6812b072b04fc5b8412b87f6057c5ae83bb02562da434280db16c90e4e05c80c70422006c635412987f62dd2006c0c715f60034704806b16bd003657d805702f213e42848b7516da0fec0068b59033a065c0cf819116d22d6c5b98b5d04fa16ac04380d70aa500365ba850916da0fec0068afa80d708645b2400d96da2dd427c81790252181c3438393072a01ac00680111986294613e909916d1287e35886828dfb2dc46f8814903222d72342c17904fa0fec104ce9319be02240068b63072a13e4707412b850603940af8b5d02fa317c03e8b6b00360cfc10884f91d6a04a2005c18900b2002c6798cdd0c4a003c104400b8012002c095463b96ea0fec1fe83f716da2dcc5b78b71208e0e5c79e8d55092a129428989850a923fdc313ca1f14ba113452842c396b20b0c5b4427b81ca1bf413d8b6d0c4e18ec27c899518b5189e3138c77025118ee31d8d3716bd09ee37e80e504f613ec1fd86851c0e1fc41ca8b6f16d60cf41ff83df008e3aaa342c6830d0a31dc65d8ced001e081237ec39f07620edc5b68b6b067e0fec3f886fd0d06003c69650a78776039469b8b5f214b084c5b250a3876614246ed807a84df05fc13786bca1432d6c16b8176a13f022413a8cf29bbf33946ef509d96ce0af45ac4d2f84e22dd2373cd2f017a0ecc017850900f5057e373815f16cd426e15e8b66a1330ae45b341ff811207fa84bc213042e2d7c6748afaa12b13ec1fd8cf10c4a0e3c00986129f6f0f7c7db509396b211045b9509196b237c4660508f95f642361d28b70a117085c5b24803900602024cac01d1aad200e0ab8b668fe313ec19f83fb07290a9e15387f1132a117c22c8802a1131ebc3d8844f0f71253e2a1894ea10f269c5268e2714d1253e2a0894ea10b115c22e8a3ea107246c18288f09e0b3c144f84b878282051c0a48b8692b71f3c4ad47a38f4621040838836a103036c6bd5003a0062b7a83fc01d00f52a4655c83b9152141ee1dc8adea0d70ff435e4e1781a2385a215c3d1148a0324215817708dd41a6028811ca0cb012408e423f807208fa81ac7a503d21e82818c57b05aa2a5a801c3b9152d3dde54183b914e13ce616a82c69e2b01348354ea599863a4c008838c9cfb12fc38747b58f6a22b4083885c9b8b3c5c4314d039a061e826b9c4771051340e41581a9104531fe07f817691f710a41d087ee91cf239c46a88fa9683151412a4b2b808e01f2594c37308712c0614b8f3894a70a7c5294aff8122023c14f8c7e95fb340c647424b95fe092c57e82471601092e124824b1655)))) (q (q (ReplayFast.packedGroup 6 0xe461e69061087d096e2be8f031431007e268801f04f6096c725400587ee00121c7c38f072224321f8c0511e4a0e121cac98106c2260a1c8c905071e0d6c483438f92062412056c67f0bae0e340568070867b0ebc6a8430b87ea12bc24742c581da17d2161c5cb0aba139215ac2ff20a909fe82f847284f3012477142478092028a115d02f03762fca094c1e902520ac2105c3cd0a6d0116022807e84131914273420784660bf4132420583d20a5c66c41d38af231620d8cf591bae0c3c07d8e0f0599066e1bc8e9e8313157462a415f873a415c21c811302220e644ed8ec482af088416d41299c6613a2093c04f008a0592092c02d1d8103f604984071bf1032e3fd87fd089e200205ccb5516ae16ac5a840b79b6640e429940b1893e365a03ac0db18ad01ce308816c80d708cc29c40378062137c11c801f879a14e2009c56f0589002e06d815e800b0d046f54003854e2ec2000c3950002002c5b0800316b200140928afb01ce2d7436f8b64801702c40018b59000a033c0928afb00162d7c0738b5d16ca04f47338bc48017001405d85e702522db2000c00116c2426400540018006049457d8df10d0a000c5ac8005002600040be8a1e80032d940018b59024a000457d401380062d6400280cf024a2bec0578cc08017002c5b4400d99da32fc5e2400b96ca002c0438b5b0012000c5ac8189000a049457d801f001a039c5ae813d19da181433381568017000c5ac8189000a033c0928afb00ae33cc300800316b20014067812515f6015c00f800d01ce2d745b2870321421992001cb7116ca426c5b0826d024a2bec10b8005019e000c073800b16ba17a430d814909f23fe2001c12515f62d9484d8b6100061864005c00b16da11045b98b7116ca049457d8005019e039c5ae8149030212bc0d88b6706560aec5b4400b96ca426c5b0826d024a2bec10b800b0baa19f46668037019608140098390806f0494847400b824a2bec5b2909b16c2085c00280cf016e02d400f8a8716e20e94035807316be00e40cd81cd1bbe2daa002c00516da1004032812515f62d9401b8b61042e003405c81271bd22d8c00587090d1d002e07e800516da100403a84f900f60cf40058b6f16ea003403280b9024e37a41e18b6280eb002c5b78b75000a2db4200800d00ca02e40938de916c6149401b8b6100ea2d94136812515f6085c31585f28173002c5b7808b040e2d9401b8b6104da074c0058b6f0116049457d8075000a2db42008217017213e42f48b70840f01d45b2803716c209b40928afb042e074c103412796d206240c6909281fb0014105400b800a2db407e800516da13e41cb812716d200145b6807516ca074c01b8b6104da002c5ac834b08022a1c379819b856e2d9a093c00516da1004032812515f62d9401b8b61042e00346f48b63075e373427c82090be62dac66680390baa1ac43734075800a2db403a8b7507ee2dbc07ec3af1b9901d6006800516da01941f88b65006e2d8413681d3024a2bec10b80750c76049c5b44075800a2db422086b516e500160928afb211a2d9401b8b6104da049457d821703a600145ba4037806e2dd45b2812515f603f403a8b67075e0ed45b68b7116d60e3c13c407584d22dd413f8b6305062da40cd839f03a6049457d82470456175403a860316cd08ae04481d3024a2bec02b86330ce21a2c35e8551031a06141848b7316b608ac235801307862dba123cb7507f6082e1d78b6c8337049457d81d3073e022402b85210a4a2dbc7db8b6b007201cc2ea8b67057a2d640c486bd07f62db42088f3c81fb2a1c07e8b6d0a1235d41a68571056a2d9a07ec12515f603f45ba8b6504f22d9a07ec03716ea0fec13f8b6503a6049457d84f90a0e082c0cd8b6f04122dac01c833f074603f46944209a08e3eda0cdcb7516c6049457d83bd0a4a14e407e890907462dac6f18b5f04c2091c46f40fd824a2bec10c8b5f16ce378c5b5838f16e100de0318b6503a6049457d8057001a338c5b7808b01fa2db401b83f3068608645af8b6716ea382415c82bd04e213e45b48b59031216f207ec063001a100406680290a1203f201bc063001a0ef401b8b73080640540668b6316ea149429b8752806f049457d908d07e6022c5b281d3024a2bec5ba827105861a042f684f9006e38245af417780fa376c83f415f84e233ca0abc30b02ed04965b2815716ea1bf41dd80e5033601f400e90a30249055e69781d316ea0eec37e8b5902be2d74072819b02ae2dcc1fe817d16da355c0238e9316d61fc41048b608dfb0eec07288028587062c0c682c286170b5c18546b1874e2dc2035c037019e01ac039400384da176431280028c772d640c4909084f30fec5b8827103a60e9413c8b63011218ec5b09097000918ee5b883a505722da415e8b591be20624752427984e2074c13c8e0f212e2d82309c3af1b9a35d41a685328bd30e941d38b6d18c62daa092c12516c109ee26884f684f30e94002827883ff060470040cb89f62dd200fc01f0196111a093cde90c7503f62008a508197100400c83af01963c9c57d40cb96ca074c01683af00f613e400f83951be2032c63b903f04f5000e10b86e70006080a065c01f16b203a46f88126803f2dd45b2801f21362d8200fd09703a6297400f80cb01f62d6c0438395005a1ac45b983fd01fa2bec2f48b6d03fe) (q (ReplayFast.packedGroup 6 0x10e46e3827f1f260eb4259455d8e061642259cdc720ae111c07a8afa804316947f885a31f460df41b784b30856008426a8a188967169417e8fa306ee0dbc2d18dc715f609fc8228a45086b13444e4442b9fe20e741a7c0610225097652888b880cb09740328dc683af21e40d4888e80cb0bf42d2827f00ca09741e98ff10b4610e41be84ef06de26940308a451f9e15c401881d720190ade5948439073a16441be836f0e0e14447f6425d80ca1464032825d056e0bf44e8851b092a26da15bc25d00ca14f415b89d10a36125431385a505fa168c268850f092a0d3c4e48447156e0d2c596434f825e0a9a15bc2ff13a2122c24a84a50a361fdc754898484bb0adc12e80650a7a0f4c17e82ff0b4a168c215850f086a1574304834f03ba13c4259434f89ee09ec1a78d850b1e3944376848b094a31344428ca3119d157617e82ff0b46163c37786ed0dee1be4328865d189a1aec337855d138e134413d81dd0965157664790250ab910d6215853d119a019413d8259201910ae15b825d00ca0f4c17e82ff0b4a168c1a98c89156e0d1c215850f09a2409438688b110ea18cc44382fd10ea323c4688305086918ce032825d0b460bfc17e84d10e1a22c429e888711a223241828585086a33f408387b912de1c4438b865d0cde3f646898a5f02f618ca21ac8c90b0a16743278657189a1a8c4b78435020e1ee24b7cc9b0e2b122c6d7470d8a7a12cc386858f0dde1bb437b86f90ca2197462686bb0cde21ac2aeccfd0aba1a14459455d893e1f9c6d7848b092a15744f2470d8c121c344418889194a327437b81070d761ea46d7848b092a157443f470d8a7a1674713858f0dde1bb437b86f90cba313435d866f0d0a3c5c6d7848b092a157445e4685852e0c147eb8d131946061c31946098b3a389c2c781070dee1e9c35d8daf091612542ae886c8967163c377865107373d7c15542b78a36019212ec0650a7a167417e82ff10be09744be851b0b46169426882b7135a25c4182850f135216141cd848b092a1c544d0439b88de11b46c28e4e871f0c146fa42b7894a3b342dc8571033231fa12ec2fd05fe16942c786ed0dee313435d9025134a16742458495096605c64b789771946268a032c5410a7a23044e880650946125425285a505fe0bf42a0870d073611cc245817110de04bc72d825d071e29a212ece5b04ba33f43278c4d1102328c462425d934e18244cf417198d20f4c28e837f0a823f0415d82b71cb604643428531083a0384067800107ae2ecc5c58bad02e22e9a032c5410a7a230421089d1094616941cd847305fe0f3c223807b208e096412e80648be70eec0b0439b93a21294245854105fa0bfc0b5846b10de150429e839b10b623044408d8b060a3f6445f86610b0a17ca4e8c5a505fa2696777846e8e1b0bf43868819894a3bbc813470d8b4a0bf46e383d304fe3e4c21c881909161c3240cc5a505fa11bc6c283ad089118264bc86090fbd1c362a083d30b4a0bf417f8dc7020609fc7c9839b10de220442d830519fa1474327870d11850e6e2a088c4871f27444f88a5710323c144d282971f79081e2ce8df51eea0c144f4406587a6362c1038d63072e135c1cc80650736039c20d80e504ce168c2d2902513ce14242898f9307a60e3c2a0886f06fe15c414a859d143201546d7812f0206122c5218985210d290e62c8e991de6290a62ccf05060a16047088978871f0dfc16a838e8737411c11783d30736362c6b1839700ca03346a884a71fb611fc67084c085b315b416c4ab7956e11ca089c111022600c25aac17b16a91f5e2a087d68c1306a430441b1854606c22a8c17b0aa131561e48cd0978b06546b74b7787e63a025bac4891f3907f60e781fc96e703448194b7182764062031c06320292dbe0428b7696db0384839470b8aee1c2a5b5c0eb1a352da629d8e2a96cf15046374b658aee3d0a5b1c53f1f7d2d862a18edc964b04ec5924b5f85fe099a5aec4791c912d6e06f8d8c96b30eac6a8454f8a9e3a8c7734b57809e32825aac0d3035d2bee08a811900a23e8a0aec15d0d492a1e124903a8aa706342d5855294bb0d146694a518f6e06a44424a1f88f20d842278da88c13297c6878608921312942408ecf1e7a11b2483c3490b2124162f382669207383c17948079dae19b419848038352114473c48019cda326a3f8c643098613923ebc47b1eb51d4e2b98efa8e1315fc6e84323864616da381c705088d1bf67bd8d468dcf0bfc19a46b59cb20d4c7a286ef1e461bb2358c08500ae034474440ff853e03fc6be468f84263202345c53b0a8624ea342c57b0ae10e3e4e68439071e2fbc7d78d028c6b022431a46819f6e3602333cd911d950a0e16382c9050607521a4c39d087201441c18349068a111c15b8ee48ccb0c3c14f8db48c8b07a430841578606055a31dc4a51b5d18ce1548fd701da01ce6ac8fd700e63772308c5790d56167c36386590c2118ae2a181eb0c861944308c7d709cd18162618534895b0c147758dab1bea1be4256860489630a5c2c985a5073a040c58084b11929182622e8daa8c070c142c08603193637d438b84b10c0b19bc52f4603891612b4237816b100d17d67168daa8be71c5c64d45ed88ee15e430445e988b236aa2f3c1f91a3207ea2decd3f0a71157623c84b28aa3050c80d449f820e21f2247c2971d35) (ReplayFast.packedGroup 6 0x11cc03982fd0042168c43a830520a210e41a38397071e16c421585850df623221cbc5a508e605c42d182fd00e621d421c83471b8e040c1828f87195222ec43082971f7a18243dc438f8b2622ec7c58e3c82e31694237807305fe221c03988b105fe0bf40108073091605c445d887517ea164c55486bf0d6e200c18285b10b0a23243dc8ef505b704bc2f7417197ea164c55486ff0cb621d444385e5060a16cc2d885590ab60b6c13b88bb010e1afc35b8e3d205a069c0d58745116234cc6d68cd51ad905be17f802102de0e3c0328eeb00e60bfc0b7838f02e2117422787f70fce04bc210438f82de0bfc17e88651f0605c40b782ff071e11644288297072e3e046548878872f164c0108c94871f05bc17f8fb510a105c60b782ff10fd05be2d282b708de122c17f82fd0c6605bc1c78f0102e10e3e0b785930b4a0adc237848b05fa00844278ca3060a1c442e186851efa215c654885308b212b20b7c5a5056e11bc245847300e60bfc17e85a3072e0e3c23c84770c0621ac394872b10d231541e68ca910e6219c22c85e9189e37d425c827d0a920c1c699860919aa06ec3d3816f03520b545e8438f872e169415b846f091617b46518297071e1c4432882ad0206109c6e388a88bdb0bf4436439780421d4a15bc2fd004205ac15b848b1d8e0e5c2f6875305fe0bf42d286df10b221b443f8ca31a223f6236fc6df1b8e019236fc4770dbe371c42b46df8c06371c68b45ed85fa0adc76386330bda22f423b8dc7116517b617e863310ee0bf431988630b2e008417e8633072e15cc37f865b02d6400418182b7094e31fc7638d85088e371c45e88b3089e142c79f439785fa01cc31988d105fa0adc763848b02d601cc17f8021072d179618285930dfe16c432d855b1fad0e5e6e3859317ea2aa435f86ff0e22196c43a8887060a2ffc7eb42b785fa3bba039c2fd019618cc03940cb9fb61254777407385fa032c01082ff00e6213c17f82fd0042032c03985a5056e21dc436886b0b2617b47e087a680e716942cb82b700e6215c342866b1f821792039c073056f10e41ce8591056e157413f8349080a0e5c63040738a3a3f042bc859700e6226c43e88a9111a1b943d74073852e15e42cb8f5118da1bfc2cf8c950dbe313432d866f020a1ed40838f170b0a1ea418285b10b5e344c52f81810a8e01ca36fc2970aee31b42cf8c950cde041c78b85110f52396c52f81e91a0517963d2886310b2179442846858aee3da435f45e5860a327a251cc4d1bf5032e17f82fd0042144c065425b852e07a45b44207860a23d2065c5a50e0614746638c5500f61574221844709163614239902b077a081c12d888900ca15e461986ff189a032c3228883197214644f7425b92fe25ec65c885e840f0ef4103825b10be217465c886284b70ef412d84a3077a22bc65c88ac894730cc25185e508ee22e465c88b68bcb0c1414b85790dfe167c32d866f0cb231b467e8fd91dc2344c52f85b10b6604140bd8d6d01b60a242c2807319aa1cfc2a48d32894721cc65c887084b722cc61988bd08ee191428c88c4840f20d44178cb91061032e47e89011ece23fa032c87d08ee21fa010c2070a3a081c4e8849509160bf4319802100ca0bfc12d896f114a128c065812f0bde28e42f2868513be113c4f04685924616322f2c9bb089e26f2251c4571fb911365ec8bcf17aa2eec36f8b1a84b71044103c9d10946125424582fd0c6600842d28ff100c217947e0812f088e1bcc23983bd06961bac14a856f13b611341e8825b013e25c417e82ff040e1fdc4c28ea91361081e17e82ff0e0e1a1442f853b10de081c46247078b3a1c347ba87068d0b167417e82ff1cfe07743428261071e3dd4110886f138626cc78389ca889b179409784470b4a0bfc17e802113a21bcc2398dcd091612547e0863300ca40ac823822112de1fdc40589851fc628bc514844d14091bae2d186ea8de7129c25185a318fe35dc37945e593a2129c17e85a30bca361463f84470ae235dc2828b2c8bcb274424a848b05fa18cc010806505fe16942d184730fe617944bb8c690fea134428885711b9a27723fac5a3148a3cf44ee8d868bcb1fcc2d284730042274424a806505fe179428c82d48fe70bfc4e8849500421ff481587f30c4f06ec313897d0a761fd43d9497d8232217c5288d0b17211fd608c8e5b172206a444047f392fa1fcc2268455101e14ec40947f38fe61144509853b14291fce3f9853b0fe925f64be89a108b6282429d8a0c934328fc29d8a4092fb201429d88088ffb274424a802100ca25f43f68a2313fa116c3fd47ed8ffa27fc22887ec8ffb113422a87fc92fb0bfc17e8065004218cc4e8848b092a25dc63485a508e604642898dcd088e0aec434887b10aa226c45387ad060a041c5da4977854e25be43d88a712de22922f2c1bb023231a41538bf317c22ec46b68cd50bca0f8404b8b8492e3233429d88c292df0e3c43446858e1a231429d885f0d0a0a5c4ea49238dda313465188a68d0b217c2c786ef0dda1be4328865d189a19bc15682ab10e61a140f489228a17168c28582cc910b23cc29d88f48c671694319470d93e614ec4fd47079e1a27aa381c495134918ce2528eef1d9918261ce842b20ae09fc37d8dcc804300842d282fd1e521822313c8b50a7622e2304d0611aa9008601082fd0b4a))) (q (ReplayFast.packedGroup 6 0x293a45cc8af08ee22e2161c58d0dde1bc432182c29917158c2194c8780464162132c091011a0992498c53d126132062d2843e98ff1b741334c6f88262f3a636c5950ae63cea635c45708ba22a2633ca190d8531861988143043d1f9e2678ee4893f3c4c24f87e687330e6428f42d981760b6412f49258b2a341246ac8d511ce079c49245598a8a11ec1ad855898b739744294c558a7a20fa499cc05126508fe068823e9653133c59448f5889e23d2543c0d1150d06262aa818880d70bf40354bc5890631523f9c0e717891a3e04387f284db09b434745298b2a14a262cc57f02bd0b0e2ba82c2989f015c66b4b678ae64142314c05b0c5108262a182088e170d6c3854a7985fe3bfa0c4c59903110c2e0c0830a858b051c162439189060e42137c0db04dd29960738d3092a3085c53249458b2e31b2319c6331289132623d8b6686ab0d5426484e4927f063c4d4480d91021ecc0d488b48c6724fc319845912a10f461ae8a26823f09fc1e880c9023e29e23fdc35f06ba1fea22fc45308be20325ffc35f06ba26ea45bc8ad08ee22da407c80f11592f8642b847b10a92f66457847b1145267e4cf844f132d05ce0b98472949f293c2278a5a900b42144024bd5916611ec4534bd190fa11ec43d470d8e1a209a5e7c8ab08f6227a2a9c3fd0aa52efe3458ef113dd2ef67968fa4974f2e9c4144913977a35cc489412d825a2ca2501c27f1b8d24f6501893d0a7a250a501c53f0a8a280a2afc57f13c115662ac855f08592ef623b882a917b11dc45e4b6596ca097a5ddce0f04bd2ed67b48856976727542b84b8b86de2e2a5d6cd811e7a28ba5d3c47b104d2e2e2678b56970b3fbc08a4b838836103c6b844358afa10d25bcce0f0a69252e4a5844f12912da641e854511152d96776826296af0df452e4b2989a63fb22dcc41508160332250c0bd019206f2192c325094216e2407c47b11412016407844f10092c7e2a09004963705ac7014903853e240a587c47f0b4d240e481899a9607383c704825e94f3402c203827e94d3010c793427f890209fa52ec57f1385295e20684190199290e024826694830c7418f80cc8e53097c3948262946741341c18dce945f12542214a25991e376468946fd8afe1bf250fc5930b2a299a18cc3190199286e17e8ffa934f269c4464a1986a6373a50ac3fd18ad284e812889894130f3c299476788ae1d9a502c2210c092806029843c93f715d470e46b5898a160c35a49f386a627c6081843c8d6b15cc35a49eb86021a1224cc4851b8e40a424c8d7e911f223c23c888a93d302ec6334987817a03240db48e9962623a45f38141177d23a65898b1e91af23a40f588d68b17162c4c348039c661b7a030c0611005044e03081128a17018428549e580c22d5a2dec0610b79057e030815e81fb018407e49e180c23792058c0610161277e0308ce293b701846ef49d580c236924e8c06119c1272e0308b829387018450c431380c20c4a4dec06113b50a9603082a4936f018472649b380c237a24d4c0611b2526860308d2a819b0184066403180c200c20ecc3cd041626840ec49a788ee223a2acc8c70ab2366247ac47b06c223d42ab85591c763af23ebc4570fad268e12189a1850216da3ebc7d71e3125fe81583cd05de14da035c2331f2e01aa4bed0250b2622624bdca0f1f86286a4bbc061204200c201bc061070640ac0ba803692e315c44b7c0611a7d25061b58e96801b03640064767820e1d9a491c21314f124060458087177923f62628128815302a403848f58a82287a441c541098a3d7243fc219167d21de5b282ad0ac2159c6e448718b3a388a432c04300f920be54f88b49007023c77e47fd8b460cea3fac02104cd1fce042808b16f11eee17e82f28e8b121421f4113822610f21a4c5130691055623f8c69092a0554222473f9d9641a427b4729809607ea386c47910551c1e2c9859713ad1c160e3827304511c0e6b68fe500dd1bfe26f8231846214d2379c14117d90ece17e823304c505de1d990a30a1200bc0bb80bb04211bae5008a2506be28ca36fc4c503d213a2342c57f1a91196e17d82f28c67114c22789408c1322c423d88a480df00d406b814300dd180e5bb8d25202517b62a1828b03ce08222f4cec708ce0e722c8c3cd1b150d2628e85190691157628c885a869310e42ae85910e0a0d241b58fea8bcb15d47b745498872415c2a48dae8b87145444745b3961e339c2e645b18ae63a522a4c3451659142e4ed803109be3b9226cc0172079109e18284268973322c2c741578b6e055c82344b38a1e2972258c3d71c2d10ae09f8b02884f0cbc6878d0088433714459416f8232413408a4155898205540c8816e872f083c16542b7856e18621c7c05309ea350215bc601199d0a0e644906882e3034470f416fa08606dc26040cba0ce1ee2010c2fd01960082039c4950889008603982fd0c6600840b7817111a218cc45e88771166165c23b8f1c82e305bc03982ff05fa05c414186331b8e040c57d80f501f2111c44488bd10c621dc3dd829708ba3ef471b83030b06142c465428385fa169415b847308de018414141718c6623420b7c2b700e60bfc17e802102de05c4443838f117621d42588860850712cc2208dc70b4a10e402883471fe2276c2d18a19022210ac30484d909be32a43fa8282871f05c42d2846f0916) (q (ReplayFast.packedGroup 6 0x1cfa3fcd05b10c51f9e5d388dc8f1b0d84276473f979e1e343a946e5954e2f8236bc70d11b919963a9905d1ef9192e01e88c48c93417441b461f944628aa2acc08f012611c2252c753118910d62a0854510890e067148b8b1f4500f6287803c85073f1440c422b902209ec21a80b6823f146c12f8091023d00f601e851b1c52047c7d141f1890a15240f8403d84561624325803d0c76156201ec64b07021294115803d0b1232842c686f90cde0a0c2acc51b054d0a0e09786e50606146c01087f716520cbc27b81a3050631fc0b044a5870200f42c484d10a3628d43f390570c9108ae30f8381004215f439f822b094a3c844d1825e845700f430f864b03762e241c080210e7e2eec2c482d50232156476c830304562ec45f986d70f6a151c12e464b8fce0e022acc02104ce192c27b85590cc9192e0108bbb0c96004a3f3c57d00422c3a39fc03d0afa162458786488dcb00845dd899b120615bc16c82671b1a13da332c57d0ae1192e600825e8ab30b646c643818cca187c1c0803d0b12296c28d8f550ab21d4c32581bb14521b92332c3810afa00f458784951b02008c180464b9a0a165c2ca84a51e4221ca2acc94b129224f42c786ef0b6e1a7429f85591145187e28d803d025e2d5c27b828318be318c0b08d651b750e0601e85890702187c324c1bb04f6146c7fa82d5054e1fe230fc4d10a3628d482b4381807a0e0430f831d063e1344408902316890e0601e85890702134416a8b791db2187a1c0c03d0702187e1808c388703134414f8b7913350ce65fc8b3d166500f628d803c823f0dbc7f780b786fa0dbc4ea409b9406371c7d18347023d00f601e80b70672143c04d4339807a02dc19c8eb714050ce614f8f650fce192a01ec339007a16241c082a70afa0bfc587438185fe099c0a7893310fe0e0219cc589016e00f430f857311f23d5478f82a7101618cc4d882cf025e0a5c5948e0d06060ce40d984f718ba21fa30fc29f061e2eb450b82a68b4b0b3c332438196ae13da19dc381197d00f6287803c8137026c19d85a505fe097c3738b5b197e30022d2c2cf05fe099c3248a7916da32fa19dc2ff126607c204dc57d188e0bfc04d403d807a187c39f89670c92169419d4967807a07c439fc03d09021522325c2cf090206c230fc2cf007a187c2d2c5a503630e7482581b08c9331ec387461fa0aa00f2148c18f18c907c6717904d036304945c240d5861e300201ec8f9016e06c401e82ff04be0a440f880d485230b3c06acb8914f2031c121403d816e23e40d880d5007a07c65c48bcb0ade0a8c27b873f025e317c0b240d5859e00f605b8b8904820ca473b811909c62df43d1800117362eac5d7803d038a09ac06a82910c96192430f862103e238e468a41b185f6259c04dc26703620bec529830f053e15f45dd8ed9059a2ecc04d90111da1259e6eb82fb061e3c6c167896713ee08f25abc12f165124ce1678dd491f32eb405bc81104f6134405b836f16ad21fe1538283059e412205bc0b718aa1624268827b0a36408c1538283059e04bc3878162816f146c499850f04f63224268857d16f20c6c43f8e57016d21fe18d84d104f62de447c8c891a760c3c05bc0b7008e21fa47cc9330a1e09ec1678ff509a22de418d8ce310ff21fc47c4ce389a215f4670c29f0ae13156268850f0a3628d45174b5b85fe099c5ad833a9267134413d857d16be2d6c0268e151da23d5c1598ce491f32e9c49988f8987315f45874c098a8a1d4a602c54510a916de62a8848885b114c2164315862a16da5a6c75310c523e63a98d050b2e23e22f8c98f08b226020b8c5f102e12cae2d282669267209c2a2881c8ff32fcc4998d0281c72cac0718162816f0e0405b445f88be284422b87f88dcb3dfc3724933969a302410c8c3891bb16042c98d011a0e1bbc46e8f710a822362498c933180a24c2486c47f08dd237646e854512192d1620d80cc8a0b141422347059ea6413a311ccb70c461c1259ecbf9167a084c5a24c6b839a35e251dcf4f1475268e70589a294b731ac84448f5905a20ac41488f5104d0fae05d828116ca0fac1314a3983ce331a441c361110527de063833692f70dec27b496386b625ea40dc4c31b4d1b962b98eeb1b32160c51c881b13ee28743728a5a929f253c4b14b4780523fcc208838494132d1c048896f141200c266fc557198d337626284fe917b22f44594cd786a60e4203ac3fd00e928de44381a91175258e51b854512c5334e2ba901e955f122c6d84a4b88f63db251acdcd0a6528a68178aae8f1b151444f4763a0de41b4779438d87f60e321adca2906b6292a3adc78d0ec61d6a1adc35b06be28d2514c35d06be28a2668c4770f5d331e2ba8f36816f272c05b43cf805a12041e78ab6978b2f142418ff1006128fe6bb8446945728fc1ad8a2a94470d741af8a229467373c6728a3292af3cf48238dcc8fab135c77247c98f92255c22a87d4998700b41c24cc1965213da65fc4d509ed311e2428c7c8283308c0a08bc696932d246234b478a6a14dc049896e90ff21fc5a38e73166921fe60c887f17f532e6028838498cb319467740c78176031c0dc4c3d874e0e9461e821918193126072808086a315bc1a84c47988e2d341d18c48994b2d0c1644a5d8c5a087a039c12f00e527564ea8a5c86471a046e740b1864602c2650c5830b02) (ReplayFast.packedGroup 6 0x2bc21e7c02f1e150e460fc8278864b150c51c432388a61164454426b804209aa14ec4e31d850a0e82d896880d70f344bf806a84d71a7c2b58dbe844b36fc7cc881b0721055e6e984a30d8101d601e8075113e02c603a803d02ae02c411283231f0a1d4c48488c4844b09ac058c15700ea00f41128f8501621d4c14188c4844b055c01e82790afe1c240108301053e105c5194157853a055c03a803d179e0c941e785b1044a396a1e7c85f133e2492192c075007a125a14ec157175909ae03a803d0a7a23020abc1570162089603a803d179e1d4c31d88c4816300f40588435004200f403a885b1d7e21bc1129025118908967fe8c9282af01d401e8bcf10b61ecc51688aa816309e401e80751101026e010830080eb02c404d8075053a089203ac0750a76228c0ab80750649055e03a809b0162055c135829da0ba1c34479426b92d63df44c785971a0e34142c1845d132217c43ec415782ae01d481288a6844b01d442a41578a8614ec0ab409b813601d465788a6813702c403a809b0b02319c451409b80ea148413c88550586416c75f809a816301d40588f55044a215445185950a761794682905d0b6210a44854225844a02c403a8f55113a229c44d844f0b1e16d437b848b18a1089629080b11eaa0892058c26b079e09ac03a80b1093a229a058c0750162228c29d829d0bc909ae058807504d616744698be084d71d4c29d88a2816301d413c80b117c22f4482d873f1d7e09ac1e7ccaf17a909ae68086ed0b02166c2b9886911360a5c64e846f084a15a2058c07504d602c4192cebf058721fc42a40b181620b0c14ec86910aa226c2cb85b108523412058c64b064a3864058426b8a42089603a87530a86089475f883e844b1d4c2a1815780ea09e404dcd010df219bc377865110f621a442a8d1314be324c8318c8f01b633aa03ac0751f8a01d414f85410136055c135905b053a39641e78225119e340437787f11dc90f3e14f8ebf0faa211a14ed05b08f20d4c14e857f08ea368a14ecdcf108509ae2a088631efa34043778643143213942618ee482af1b945d3409b813609ac2a08b4c813720442a0875320ba0b0c1b0891a80eb055c04d807484d71504479407580ea09ac6578f5484d709ac2a0905d05860d84414407584d6055c13c809b00e90896361858106463dfa03ac541079e417414e905b08f62f645ea886b0e6e1ce42c08c93060a109c1128e990dc6173c0c08074879f15045e88753111109ae0ab9025013620420abc54102ae417413583cf195e1c321e7c54102ae4174161836111e620a2135c1570a8223747d681e320ba1b5c1228521053a11ec13588210d6a0f3c7bf8f8f1926088482343cf8a82417441086b50afe11d471483cf1c5e412c0818c9d1196126626b89c288df2814649426b97aa21ac39b87390b02324c18284270b9e09ac1148e990dc6036c31083fd030217aa14ec54120ba0b0c2d88353020610f42a082c306c21d4c48d41578dae091446e8521103e0a740ab84990dc9055e29088dd0dae091440f829d0a8215cc42785971a0e167c2ad866102ae23ba14ec541109e2d3423a87270e4a218c6808305084e1bbc37c8e990dc61974337848b07fa0604689846f051a0a240b585eb1fae370c310829d0451126624c8f7c91df160c42e46d78a8209e418088ef20ba41542a086e50dae0b0c0f38361125523be477905b103923ce16189f30b6123be13c830120aa15045f082c306c223aa408c54117c21d4c40882c291bb09e446e854120ba2142471c2211fa1237613c882291b33e8c42b42c38ae60b0c2ab85551c3917c616d85f085030a0429a487fa0b620fa40cc35d14151f9e6c08dcd145d1cfe420847b107d16c62d885550ac23842332c02d1fdd189e20f86268aa709f42a9412d899e04b22acc55912ed19261d18aea84f30c6c13c86490cca229c41a854120b9192e2a088a68c93192c13cc2790cca192401e8d3d16be1cfc3f38819056a236446e4819856a20623f3c22d061e3d647688c7b127d1cfe324866510fe1cfc15a88d28e7f21fc3f3864916be053c332853b0a82209c83189bf0c920b3c39f48dd91ea418c434487f8fce09e468086ef0cba00f47c28753092e00f4332864916be053c1678d3d04421b9c39f83031ab223ca3f3c6490ecf0b3c18786e6892f3d2c46042798cca192469e8b5f04f2125c43f88dd0fce16043d688e308ae041c3b38f3303d223ba471c9bb20c6242a46ec87f0c92199417f870911b31504469d05d174e1d4a43fc6490cca34f45af8279092e00f43f388199cb632744374497845a0c3c7ac8ed1031e26a423f83ff092e11b213ccb5f029e38c469e81b51da20a0413c8b8302c120461b0899c8ccb199443147e785fe1c22332c6490cca20447be87e690230bfc3848be10fcf3eac42a473f96be34f43738e15139a037c4db8e0f0a0e408a332c03d10b5192601e873f0c9219944a7905b20ba238a36bc18919be341a332c8630c931cfc01e87e7102219247d886d7107e15043324649890a3ec42bf864911b2418c64285a68c933ec440e85411f621922408c73f0fce204468086ef0c86207c71f83531f45204649485410c92234a3f3c73f007a1f9c4088fb10c92150441f48118dca340437785931ee220da39fc03d118a00f4422873f1a021bbc328882d10b6079476d473f807a))))) (q (q (q (ReplayFast.packedGroup 6 0xe34613412d84d2033204acc2100fa0e7c03c8033075e0eec60f8b39012a2dfc12383d30c0502f61e983d5029e2dfa03ec07d184631a40a28c1d026e2ce41d380bd0f061e1c2278784817b01f46348c23047e1fdc09b812d204a2614153810300662b0c5628549089604bc7f082cb0346064c7ff880b064e2c0405e816f139a0a04442423f984601f463482a70066152409782cb062e2684222412d80fa31a4611880b020601f46348c23158a05bc09686330066199c66d8bf7049e2dfa096c145183a308c09b8b39074e01f463482a700f2091411f84f7025a41942588b7e847f01f42258eca82df0a9c0328c95052a329a0a4c86516710516225807d20d105065b9906516fd04de019886480fb3e8c1da813700662d6460f8c2300a201e47a08d6713be30847718b7f019e01f459c413780662b0c1e98e9707d20dc4028837716fe1a140108d4700fa03ee5fb8079167230544e680f3849a05c2072cccf17ad033e1d2809586860fcc73a8b7280f300cc09a807917d6025459c8141032206e404a8b390282308c0a38ba1026a03d40b740958776025205ecda108dd025609a80bc80f304d40198095167201e45e3813718e62e8203cc095167200cc611814500f22e8205ec033010102662208bc6812b05246114033984e308c0798c1d182a09c40728b3900ae03845bf8033010a039c5f580cf074e0e4c2ea8095184a0ff40c086bc812b033c07280e116fe039c5f580f3183a2ce401983a707260b042ed861b0bae17842ec814900ae305405e80bb158602645eb817b047e2a1c04a81ad07823084609824506560fec6fb8c1b183e0bb41a589948133175c2f085d501e6307460a827101ca2ce402b80e116fe00cc04280e717d6033c23b826f0d7a306c0be8bc701f602641ea83aa813302641248dfd182511de1fb83ab88d63082160c4770bad03ce60a827101ca2ce402b80e116fe00cc04280e717d6033c56180f3183e0fec61183a5072617542eb826f0d7a178460d817b02fa2f5c5e383ab01f602d416081cd13b511de2f08c15075734245fb40f387560d146318c1504e2039459c80e116fe00cc04280e717d62b0c611814908ee11045e3856907ee30841ef846b17ae03cc2878f91174115a60be8345019e02d46278eb3139a03a40e6872488ef039459c80e717d6308c0a48c1504e2015c0708b7f010a033c61284af07fa060466242578cda3b5a10fc1e513b108267218ed680cb087c417847500ca3c2455482091769087e23a80651d0d0826553891280cb2ed431680650b8622dc7aa83d312260a2c0f28257105e131476b82090d9619647d982b10536087a12bc5c3116e095c377847684af170c45b891300ca3d540f2828b07a6167431f865104ae3ecc158829b043e1be423bcf450f61087e145866f0c622054198821f028605fc2f184771d7501962e1806505fe0bec5da8d1712260a5c2b488b71f66195432c86c70df23b5c7a2882f0f63146455445c38b86019417f82fb176a1ec418d88bc8f63345c2b487b1105e14445548fc703ca244a3d8cd17052e15a47aa859d03d6323c32a86c709ce2d8c2618dbf1171170e2e1862d804215a22e1c913048a0ca4180888d105e21dc23b8bb50b3a417455481e5051618ac316866b043e086c196820106063b6416987b100da170a43bc245065221dc180488d848a0ca4180829f0b46386a43bcbb503ca0a7c12288a9176a0ca42d1859d0ae2133c41781f920ba22c47e08517037633444d3845b03522f9a438cc5b11191ba609c81708d6715dc43b450b8d46322a233c50b08890e1e06b8cc4846f041c438838680273d646eb8237061e0bec00982f393a20cda009c2fb1bae08e414f8d8b05e641e423481f91eb20c3c16882d70a6615ac00985a7059e415434f8467023209e446980cb172a2e7c5ce8d1f0d661ba2234c4d10a660bec74384691eb1234e82088d3206e3e7c49648d3923e40dc4b048cf834226ca465c59f1e9a341a217cc9719f9109e328869d055a159c2174205860a08142138c9320b61b8c74c85cf01b6060413b8a14913f14f429348899b9e117a441c98b191e26e243fc58d1a02160c50e483f96d21d4c44c481b83ea07cc018426d81be3bb20e1c1c304da084c83b455b8ab6239c4bc81e5127120664a98e25132d20460298803809a099a361c6c311ad1fc627d89508c0b159447186048cd315dc33447d9900639ea3eac1eb1ad11f1e2bc8b4a88572c645c3842b164a0514588442b970e10ac58247c18032330a3dfccfb04cd18d660f83f9184909ce02d81c7838e09cc31a47bd9352099a39fce0f042202ec5b242f39c1e2d0c17944d589aa07cc27b410185460402294c4cb0a511c9602980308dd715f43838ee9053e13442b842af855e13b2372c575163d1b5e2c98597126d1b0e0f481e7124d1b060f487c08ad315a442146b590be07a442f81eb11bd166e2cd87bd03d21f1a225c2a31fd104ce09981950895192e131826703960352324c35f131918ee2ba847b1105142e098850a870735541c1843c8c43150c0f58cc68be313747f645b589c61bac1b088188b63382c12f459b83d61efa2b4c4771081156e27188d48a9304bc7d7886502c5038e07181648a6b32a4244854889cb3b4c765449d802e00a41c28ff2892f3b2442f446f879e27921e5c3cb0a6a08e401844358c92) (q (ReplayFast.packedGroup 6 0x308c61280411842022c0238b3900ae0e946798c1f16d60262023c39f012a2dfc0338ba101a6001c60e8005183609f40bf8c2503460104610808b0066011c02f81630882307c02e85eb0bc233a40b38d42814f32cc1c94095800e2db460e4007800a306c13e817f18460104610808b00ce2e8403c842900722ce404a800701a22dfc05380b3008230841a08067174200fc03c83650cf217e408540d187aa178a04ac0411842022c6118005183605fc13e80391672019c5d08095014e2dfc06983d520ea17aa053c39f0db902560208c210116308c0028c1b02fe09f401c8b39014e034c04a40a780823084045817f04fa00e459c834100ce2e84214803f19e619dc05e83648073015c1d380d7196600e2002cc23184a010461080330342100c4d98c13014e30741a0800516720e9c01c85d50ce20f0c6134005984e029c61281a10066100c4d980411842304c2928c1d00ce2e8460a8ce917ee07146ee8d1d0c7a2dfc349800501670f4c0a740a7850230940d08033080626cc6098c23008230840458067174201e406b80a7074a307c613844104ee281c5e340a780ce2e8401a8c25034200cc20189b31826308c1c985d70bc22db411f8b7e80fb0a4c137864680e31b745bf404180fa2dfc038804100660f840514071814e30941de8070814f01f45bf83e100fa2dfc01980a700ce2e840688c1d007e02cc5eb80ed010e01f45bf8c2300660914072801d0082012c5228b3917ee148402b83a70aa22fac07e8269045e304c0e282290c6e170419f8159183d039603e8b7f0066028a068c07d02822dfa059c07d16fe0ef41f0846b184a053c038cb3900e2036460a407d81a22fac0728c2505da03445f58067174203b40bd807d0bee02cc30b860d02d90346611807901f22ce40688c1f074a2dcc08b80f9077a062c2358c2481a30ef407c818b184a2ce461182ed01a2019c5d082c5029204dc60e40f981f20ec40c140f980ce03e460f8c230776091c5e380671742068c03c8ac1158a0cfc1d08185030e1a441fd8c26848f308c0338ba100f200cc0a9805f008e307421e88fa830f10a401d867f0d0619d4353836508c211e41eb84b6830b2dc463c901681cb0ef40c58067174200ec611807900662b0c0698181095e357c0d783d301ca186460e8cf1202e307c1d881848307019c5d08c23158600cc0c283df183a10a46e68183030d062e59c80d100e1061e0338c231aaa104c2898daf054d060e0338ba100f211042358bc717ae060c2a74185880a373479e841d09ae255c7ed849508fe15c417889a482b300cc56183af07c2101420e8b0f004239da04acd4d16fd01c66108c2300ce2e8459c803500f200cc1ff8159012a10741cf80710baa19f41da80331846307480b833d183d02560338ba1006a01e41e983e107be2dfc60e83a70129056659c80a50952308c0338ba1006a01e460e83a708521f32095c067174200d403c83ff0802308461f8c1e814b2ce40ac8bf700f200cc2098c15139a309c06c82710256177432685cd051e2dfc12280a482b30ed4033803309ea103c2098159073a0dfa0b3cbf7049a30520acc3e7083a12141bf414980f22dcc2358117822e2f5a0a0c0330fc904de1cf84051b9a019c01983df083a143c717837e822f019c5d080ed0baa175c30585e102da00cc0c38185184a306c20389b7049d02ce0338ba101da01e461180b31a962ce407cc0e5183901f60338ba101da05ec03e40e5868e011c1db8eac8167019c5d080b31a4e30942208c1f074a1542059c17b00ce2e840768bc716d601f6307816c80cf039403e80b31b9e019c5e380f501ca3074611811716720e9c0a040b380ce2f1c0728c1d184601f425480790bb61a9c6e7811716720e9c23280e500ce2f1c03e8dcf01ea3b2c209807480cf04dc60f8ac300ce00b407c84011329019e0728c1d184600cc033839f074e0522033c12101ca01f40598bd702b2019c59c80431b9e0472033cbeb01ca3074611807d095201e4033803902ce176c30d8b550c722dfa0acc0b317ae308c03e84a900f200cc667860718ee1aa42ed8461083e050463a8b38828301e40a040b380b2091c612818b056e03947d1811902b22ce409b8c1f00661004030811d04d201f4254804916fe021406880b307fa309a15bcc23024204dc60f80e5183a01f4254807900662fac15b8b3902ce00e42ed86a708c2107c08c4247824204dc60f80e500fa00cc6e78119048e059c15bc0430dc1091e25e807c807300e41c9413780fa04dc0728dce826f04dc209807c826f04dc6108033048e2dfc0728c1d07aa308c1d08602826f00cc1238b7f071201f42548079026e2f1c1608635097a2fac15b82ed88d62f5a15bc2b716a904de61180e5183a0e8403c811716722dcc2ea867d202e309423581368583308c0728c1d074201f425480791ac21a0c63b86a7199e11945eb807501ee3b2a072c2c1183e308c62f8b39074a317c59c8b6d16fe014403c8b730baa176c2fe86a705da107c08e80f501ee03945e342ed984601f4254807908c10b0603e841318c60144259428198be2ce2127cc13047f2a1c60a416f984e09c460a41379fb601f204acb7301a235aa03ec095006601f41f0824680fb01f409b83bb167104de09b8b7e828b305461382710b9904de0a28c1d00fa0ebc60f833f073e01e45b985d50cfa) (ReplayFast.packedGroup 6 0x111c1d682a30f822564332417b82f621620eac59f192a196414b82b111ee079449a41c7806a396c3d181e70291071654b85a6835b38cc74741ab9f9e04520d0c8030709065e3d2842f0f4d062e050802104bd061e0328cc6830b3e8c032404180822f020c1c35f046d05fe08386b282f7323c43641759d22217a005c18107fa002a0b9c4c50c4105be23d86be82db0a2c0f3820882cf095c40a41658f56059423f84e30a261e840fc859b19ee059c20987cb120e0dfc1ae8b31187a303a0b3cdcd1b0105960b28485069105963d087ab03d2138c0b2837f0ff604642898167172e01141e78bb916120e946ba8bb682cf144c3d581650ff615ec3da87d91e921e9a0b2c7a10af6121c6d187a70f5e07a464786570d461954363835f091e1b7c274859d0ac610cc28987b482c707a415881290a16195a0acc579128a167c0ee86611786097a0a9cf310079053e22d8455115105264148107103d051670985430fa9050626b85f0826f000c0ec403981ce00e2096ce2900c904ae1cf87c8822f15cc465410d8122224207dc547193103e668380031ef903ae2a086b281cb07a4145862b14b9035e16a8ca481a3127c42840cf9b6e00f205ec489069102ce2438da2816330045b240ad89ea0d4440d40ab8a8e2332054c85f0a8e26b2053cd7518c60d3427b409d8a8a172a048c51b0a1e1f9a031c1dd00e9000e001809903f2008e2be84f119c1000e0318dc100060a7c24180630afa395c205841500463fcc52085191fa5008e14f848300c63a1c7db836d06f63fc46c782eb02ea076c0184003853e120c031850f0132008c23685190a1e120c743851b0afa104c2b884d309de2cb41f787010b92320422382bd025e2d2443880028047383c2be802308d63dcc18e81d480c7018c105809d004611ac0538f7301220c742dc40a780c6082c04e84a700450276048848302e60272048c4830121027603184830b720274053847305ca083c14240a780c63e22052c8d3156902762418473013a15b417485a6813b120c03184110b7211cc20a840b013a147c78482e5050a104c24184731e120b9404c8063041610540de8175014a0b1c1698cf715f610ac6e38065006a029c12e8ec9101900d62cd8034814f2f945c68be317d2149468640a5857a31a204ec3130cb5024600b8e29168d018e03183cd0046129c04e82fb05c60b9c2d18063079a026464683c9012208d42b884e10a263f4a048c0910b7102762418063079a026404e85a7004615b47cd823501222e042dc409d88d6008a031c48300c6169c175847280c7363c177848308da05cc208840b082a018c2b5856d0af6147c691850c8133026424182fd0b4e3a1c0138173013a08b42dc409d8ada0bf401382630f7602742058a408133026417e848308d60f142d382fd0ada2e0473082f7082a26ca04cc06b190d02560d58fd4811f15fc6e7904d19520dac24c81f080f3121c7844071808a1efa033cc99052e3f2436d8a25060a151c2a5865302f60a340e34059860a1b8a023c4c5064901063798b20807f374c36586590556158430840358fa21f7c0f287c48067121c03a40078c22125a002c005075e001a002c03f167200cc60e8005074e308a002c033183a00145f580411842019c5d08c23087a10a401a83d516fe0f4c6348a0f04da02c201ac06700662e8460e8c23085200fc0208c21008e30941fa8341167200d41b286730ce20efa023c033183a00fc59c800700ce2e8403c844102ca308c21e8429074e1fba019c03f000e00cc02380a51aa1011e019800720e62dfc200800517d6019c1e98047071e03ec01fcc5f007d011e6aa8e2f0e1d00fe611800517d6019c5d08079183a10a401f8bc702a61ab43a287ae807f308c60e8007076200cc69b8bf700e2019c5d080eb00b210a40208c21068200fc045807907aa011c1b3808f0b8e171432685f9021a07a40a2408f808230841a083d500ce2e84214803f008e0d9c075807903c6078408685fb0c9a0512023c067174203ac02c8429008230841a0803f011601e433d86730cf219342dd85f9021a077c0a24007800a2fac00384bd0885001e0028beb000e01046108c1f0686019c5d0807900661ab459c80351846033c1d28b7f202602b45b686830cea3074353900f08520f4c2318eed0161001e00380411842307c02385ff0d1a2dda02fc2ef1801011e5e38067174201e446d400780ce2e845e380411842307c1f9807907a6001c60e83d516fe053c59c8e45007e3584341868718ee177c0548eae800f0f4c60f800517d600cc5b68b7f000e2ce41db8449007312f44c440078082308403c80cf184500166118041184200140038c1d01160fd40c0816f00722ce41a0830b0d5e1a3405e83be800f00140c08067174201e40238bc71d62180463b86190bb6017c05581ad18be2ce4003806e80bf00140238bc700ce2e84075804118420fd404580791d663052023cc5f1672011c5eb808f032e308c06b80570082308400283f50302022c03c8033095e04ac0968386808f2ce406b80671742015c0208c21000a0fd40c0808b00f21c0c6b68cd50c1634cc30a81ad000f0a2460a40058082308400283f7184d00166138005183605fc61180411842022c0338ba104fa001c60e809516fe00ec06980470502015c053404780ce2e8404a8b7f01a6001460d827d02fe))) (q (ReplayFast.packedGroup 6 0xf8c21f4235811602245fe82a9175108b6042808916f60aa4000402b80c6020c01584df0795066e0358651055a040c6aa416f852a0ab40818b7503360a9209bc04d00d705bc09b873500c601ac12b4137845a04dc39181dd0cba18fc0f0808501120944145874d0ea23b840018236845b08b431f81e1010a02243918b611c8e1d3209bc23501ba00f409b8062846b197412a87731dc208d212ac0870cba07840448dc3046b037401e8003046a1daa116c65d00c6078404380890f1604dc00187991b861de20b7c69501ba022c04283d302de08b423d825504ca00f43b0854507b5099631f81dd03be1c8a12ec07501b9095612a865d00c6021c044876f0afa1344544876b1ebe0b8212ac65d1dc21cf40318a890e5508b61e9865d0c7e018c06e8791007a07740ef875d0eda3b84544877683bf02140448b4082df1a5412e873880c71d0c116816f01ba018c0ef422d82de03741168d950daa1bc43628d010b1e394c1a98e9704aa32bc3ca845700e61c7212ac08b011201946dc422d81ba05bc13280f90eca1e5c12a858f045a1bba12ac0dd089e0952132c0dd045a1bbc6808caf0f3908b632e800304590956026879282df1d0c81280dd02de1b543788d010b1a1e642c1826c82df03740f0902504aa1d042ca8573010e022c04482650a1e1e643c58d010a7a1bbc296865d0986370c3bc829f1dca05bc3c8426581ba409412a87410a1e1e6477c81e1010e022432e8dc300061de212ac08b011214bc3a541e181ba078412a827701ba099413781e10e5a077c680831b0f390996137872d03c2037404380890026340418d826484ef09dc680879884ef0954137872d010e02243b78d9d062a1de2137c1e10e5a0374680827704de0c6c3b9427781ba078468082550e5a0c6c3cc426f83d203740f08d010e5a0c6c3aa425583c2095406e426d8a1e1d02132c7731b3a1dfa12ac50f1e8a1d020f0c72d0dde0784369873d1b2a095412b425d811602142a083dc84af08d4393425580261d0a127c76f1dc21de20f0c1e108d20374048823f048e000c01e4247861e375c17d8d9b066a0b3c0ed423f8afa3d6418782fb1da21d9c14841e183c21caa11bc7570c7e021404481dd04aa14fc2a2877b1b821dd20f0c6ef0cba078211ac65d1e6908c63ba8dbd0eed08b642f8ee10ef5077e7488dcb1b29037606e8747010a022439182310e721c9c0ef871f03ca09443208c910562041c11641df83be1cb406e872305161c7a118c48106921d1a116cfc10e310786770872681bb0374812874a81bb077c39681e101ba01ac39a8a890e7a08b43a3808b200e1d045ae851d0e610786116872b03c219743358305193e1c647e08746845b1d1c0ef81550e75037606e8747011602243a181e10cbe1b446ca852f0e7a14443a041e183be021c044872b1b861cb206ec0dd0e860bf40f087471e1211fc39d41e185fa078429e873483c31d1c045808903c2365429787410a2e4154288878b11221c2c3c841e183c2022c04286d90d320f6c39a40dd85fa1d1c2418f08819b020c066808701122dbc5ed89a901ba0aec15c844c844b1b4476f41e188f21cd20efc2d10e8d03e607c90250ff103e607c81df04f2091427181f883bf03e468086ef0c86077c2a182251a021bbc3218fb1048a138c0f040f981f216042c985431f62340468386ed189a214442c884f041712b42558ca281f316042c985431f6203e20f0cec302e9077e03290250a86416c5a641db8622031c73541318afe0a9c56f4101862e0c62061cb6d0fe9024e0278a42811b3464133405f83f6073c118404d809a3dec2bf811f1aa601360269057011a0eb402f408d809a04bc04680210afe10f4132825f147e382c1a7405f80be013482b811f0042353c53084d9068a077a02fc04d025e32a474b8d5506f208b2026c04d00be1204105405f823e023401380210afe078421e8ee506ea076c132855f01250136010825f0042099411a808d1dca141c2bf86fb0186009c02f855f0042030c026826680bf04c4080805f059908d608f81f10a3d030e11a808d1dca047c013857f046e030c63884e08187030c0468ee5046a136c7f642378186111a11ac08d018615fc51f422d804209940468447088a0d14596857f00322782114c0510411030e0108a43190502d605a80c3083907c60f8811f9f4602340108ee512b213cc08f41f19f8207c41ce820ba0963e8c104c019022907c67d1808d004e00842bf84371dca3394049851710220e0a049c4e118d616c2046cfa301260a8415181f1011a00c405b83cf06d60a7c013802105b2028a0f8c02101260a846f08266812700844084027804e0a8415181f10412082c04980310696415c08a420b804e15bc299420983e2013c02487f483e307c450081f10fea0136026843c83e3009c15082a3087a15bc4e5853283c30da421e41d98556216a013c1d91dca137426884df004210f401381311e2209940efc8030061009e0ec843d1dca1344010857f0282076c1ba802712e1076677284df09ba077c010857f0f1e0d3c0ec41df80323e8a0ecc78f024a279452181148363032c5c740d782620a8c01580d71e7100660ed8018835728dc3dc401983b200b400c8cb914c204c4151857f088e122463881b0803315f40ec801902622ca40d541db82620eb422341d980560094016834f0262) (q (ReplayFast.packedGroup 6 0x233444f80fb13c5028e4e989d7113e2702042c579191e274c4eb89c1113e14f4112402983ba15f407b86ef0ca20e6c2b98c331efa217c42781370d7d00960128029017e03040968085064e028c2b9815f052a3f4a051c8c90efa1e7c3cd877101f61e0202dc0230122020c28c81170216018c0ee850f048a01340328bf501620a5415180ad0712057c46888c917ea019461988610556195432c86cf0b3e028c055805a82bf30cc07b86ef0ca21afc155885f109e04de29e88a1132625d4033c54700b1016e2c284fd0a06132c02d885f13f2019c4e940b18a1e042c03181f300421cfc01181170a32020c7e989e70161045e03181f309e207d42be89c91411008e01180628217018c278857d19c2042a07dc58501f5042e03184f103e607d42be89c91789030e28d866480c30bf44f484a100c206f418f82f480c7018c2be80211d4e1fd2031c51b007a14640418091009a018c09780c31981028e488853d1241023600d80a30119020e28d857d05fe169c34f81170afa0bfc2d3813707d60ad434f8083047e042a041c57d026e38c42688a891442020c0fa89c2826f146c17f857d0d3e3b44373809100733d0407380391aa23f7c0dc408396be2db404141178e0a34f2085cc0119920cea082cafd043900ee0f5803a813b25ec01e401180060042039c5730b961d4c2ca89ab0506287a006c09d0b1a04147c6809d001a163c68085151ac6042c039845e821f0d2c82b410b8afe1214717904d0932057c0924109853e0c74107899a820b00342098bad001903de7c6858c813b32bc006c58f0b1a15546808573204a03dc02681051e62054c0ee810908b221644ae8a311efe003404e4109a04a04142c685831a02042481280f707020412084c51b1439041607b804d0b1e16342c18d01020a1164084851512ca03e45314109912203e44a3410594b203e44ae40f78b1e16342c18d010b12261428a8a4e81e33dec4ea400d99221bc400640ef822e15542b08cd880fb1a7c4454009801201f206ec0090409034e0048552819f002431440cd801216fa050c0091d65025e0048e5e802b002400a408f801234ca045c00919e5021e0048c568067214c01981e9104900ce043885320b6025c2bf808b006603346b1808f00e9025e04b89830fae104c4c04097826a025c68086ef10e23a2a04bc135204a284422f81071f51022e04581dd012e0284242857f019e0336812887f019a1bba067c04d124d03363288c8f10ce03166d1883c815f249c4418fc7125d028682d85430b15025e045813510e20774812887f0dde3a2c429408b83ba04d42718087208e362c0e581f903f60964117804f0e12106c4ef8b0f09362434438819905e640c2043c135204a021c3778d010b1e117c44480899c5e413410440878c8619440ba8e91191e18ac74589b51286041c17e87091419021606282108107135413d8c0080df0e54035c35d0c9100ee2a18610806f11540c1401183f201d2007c107084d002e0a1800900d6002c0c080d300de176c30d81af0bae178404b84791a4e414c30e8cbd0baa300c01d8cf50bb2020c084810f0022003c07880ef0aee19a44638a4b0d9e0f540f78085006e0924143852b189e0fe42468ccd0406021a042c181199a198c02b8d8304a6427c1fc848d010a088c65b8087810e140c2ab8500810f133468285870ba5021613a830c81070604069806f0bb6186c0d7806b0016175c2f0809708f2349c8298cbd0baa300c01d8cf500ae310c00485790d561a5c04e8c9101a600ec126828701060aac0ff810505320f641ab85ba8107042c08780ef0af2390404e406b801600ec0358d8315b101ae381800b00de176c30d8d2718060914035824d04922aec56581cb154a10ec572406b80de176c30d8d2715a9002e004818101a601bc2ed861b035e175c2f0809708f2414c65e85d5038200ec67a85d900ae0ff400586b104fa00dc2c98492806f0cb433781d3006e043a031c2d5023206ec0d581b0806f15dc6ae4031818e2682015c48d0a963a12004c0dd00121bbc2c685830e82143c01580dd00121bbc0f0858d0aae340404290250f3217b43aa402b81ba0024377858d0b061d042c78d0100561da4657875f08ba116438d82db0eb100ae81280dd00121bbc2c685830e82163c680804d0f2a114c3c4400d9ec60aaa004c727001a0024035865d00c600c40ee802b049e0ddc13d402b80d6002400680310cba3b84015403187a61974770841f0ca2190c03182b10556040c2b28231049e335c274400d80121974770806b00c61dd400680270ead00ae0f4874e801b197431f806301ba02140448b6103be093c0ee84d1019d0026035865100560034004825c8057002409b80dd00d601d40fe8f94801304dc035800900560ddc0fc402b80d61944004800d83ba27c4158400980d6018c09b800906f209ec31f808501121cf45b08722801301ac4a080830ca201ac244813700c6066c0048dbd087e0dc401b40098106018c0b7802b047200c400480af010e022c08180f701ea0ac40508cf90b9203345e98901163a2f7c09e800c819b15fc03185311f9d02860418063047200c407b868f0a623e52015c083045a03340508b6f01ee00ac01840cd80c6020c043808b01122f7429c80f712dd02860318083078e00ac01880f7014232c417c80bb019908b6244822d046a) (ReplayFast.packedGroup 6 0xc42bf857b0016003c01983a50142111c1dc857d0ec6202c1d3800106fe0cf454c80e11d3a18cc042808e800300c400780330afe002c1d280a1088e100c1dc83a701262a6454a83e91a8a0e3c80e84f900022a42049c031001e00cc00583a501420e9c2bf857b088e0ee42be87631016003c0a782a71d3a18cc04287e3015e2a845778adb04e2056c0478aab07c2024c57440a1877215fc2bd82a708822a6c0a88adc806700c40198a7301ea0ee4538815114f900ce005849500620ee45388a7b001e04840198a7f150a09c453e8a6d0afa15ec2bf8065054e053c40587630646056c1ad8a75007618cc042808f07c22a04049c11d07ee03a4050408f8afa168c48240858b46024a019c0310afa15fc1dc8447006629c2018ca83001615f42bf8085081200c45698aeb06fe3c541a28d4508820f4c5468cb91ed62a8c54e80ef022e2ae2018cad3010a002c2d0857d0b4615fc04783d3093a104c22080a51b9a0f8427c8509151a2b1c10b81c3157207e42f38245009e05c42158135006102960058085011e11045518af904e210541e980d90afa15ec57a83410a3e0fdc005840909f214241138ac70a4a048c56488cf15c5023e007800b091612542be857b0afe02941ad4085801e15f42bf808f0109029603284b90c3d02161bf8084811f003c042857d0afe1f042d083df00062ada005c00b0885021621a83a7074a2b9a005c0dd01e641f400780a5021615f42bf800b0952104c1bf8085074e11141dc80fb1531021606c805715f209c41fe844505762b8c0c685ab0922023a005c0dd021641f400580a501e61004042857d0af60e62042c00f0af615fc03d844509f202141d382a70772054454c408581b2015c57c80d305762b8a005c0dd01e641f408585a10afa168c2bf837f07d2318c1a283d3093a32e47b5808501de2a440628a8d153a16cc005826914ca2ab206ed07d001e042c2be85a30afe2b4c1d280dd15a20dfc1a2838f1566104c04280c481df142407740f395ee2b5c83e800f021615f42bf83a7074a2bb4579837f07d210041c7901d07a6104c5478abd01de03ca07dc57f02a20462052d07d001e029408585a10afa15ec2bf8adf09820e9c1d2813115b62b740198168814b042c22280fb159a15f42bf8adf021a003c1d383a515b62b741bf8401071e0f4c20980a5203a2ad44e680f3829e03ca086c19101ce105c0df814d200503ee08680fb082e1ff407385a3066a06740dc410d8afa15ec2bf800f01f604c4209837f021a2b7a07dc5a10b4603ec83d81c4822f0934374410d874e2b6a085c44502162a0c07aca7b0b4615ec2bf83b914e203d47dd8ded14de099c53b824d12b604ac20b800e821729f40a88f7681f705440a687fc81df03bc07d8a77042e2ac207dc219124503be53d8ab3042a2afa05ec57d0b46072405e40dd94f60e9c56740019526070c00040c5801e15fc1919070817b1ca40fc40af8afa15fc6a040a595b60fa4545407d8afa15ec0fc80a480a315f42bf880501f21f3a019c0511a41003e0198513001d01e62ba85431ef1003e449807d001e21e41688032801f00cc28c8891018a02bc4be8853104a003c32280210a8201e4445400f90a60ca40198519112207a400780bd1f821eac0dd811910e2075c5c6400f8066146444880af12fa19142a080c513fe07c47e089fd0f561fb40d4800f0d6e12ea03ec07d0042031203ec0330a32224426280af0066146444881dd12fa331c2a0857b00f9031641280c51122037449380af12fa011a06ec0330a3202bc4be889102e620f2062c519006502be0578852818316746fd81571cde1c4c10986cd19b902be0578867006614644488297104a16747a381e91ce102be0578475006615ec06240af90a600cc28c8891104a3b5c365865913da219c019851911223b5c36586591f660a540f382b108ea3d8443c816701ca201c0b68303028608047e587aa8067225c01980c1015e04342b9897d001a1bbc07d86be815f214c44b80ef015e2242060c10b00ca013406e88910216019444b800d0dde1944429888f107a36f408180c10561042e44b8033021615cc4be800d0dde1afc44a853f1079042e06e80251121037601988970ae625f400686f101ba172c07dc53b112903760858896806703bc44b857312fa003437880331426045c2e588910a82225c3978853111621e407d858101b9045e44b88910217214c057caa7104900ce44b80ef021622448128033015e04b408b8898825b11d4032857f18f9045e0778891112e15cc00686f112fa172c2a080af01de009c08b82cf0a3e1b9c70a8d8b208e06cc1ff89b6822f225c077889110e2209428f8d5b09ae36fc4c040af912e03bc81288910216004c00686ef0ca202ba019c013001a1bbc32880330f560b3c0da8e15015f1b0c057410b801a1bbc448862b10a503be44b80ef048a409404888530216223c41f410b912e00343778651104a27b407dc00310cd03be012883c8183079441240bf801a1bbc03285730d7e02c62cc859501de217a056c1dd02f502ae0a487a081471ae425a40859ed60682031c8730a7e20e202dc85f0a7e20da014c30500420562012d0250047008c04880830a32045c085806309e207cc0fa81dd0a1e009402d83bd005223244308f87186615e404286550cb21b442cf80a3015628f429e8a6a8157)))) (q (q (ReplayFast.packedGroup 6 0x1c8403584d104f602741b680f280d720c429f80231039018681288348067005422c851b001d005600a802b802220b200ac09110550046050803300560034377806b03ba194400a8061131a323c00889ba80c3062400686ef002a15cc2a087c300e500ce015800d0dde190c03581dd204a005403080330146264a019c00d0dde00cc03581dd0c863a440158061012a197400a80a310be00444b5860509d2105c037401181360042051c00d0dde190c0ee80610022194400a8c8f10d2026e17e810c812b005443d402b801a1bbc321806b03ba00cc00a80a300c221ec00a806b03ba003437786430146018481288a70b02005403581dd001a1bbc32180a300c23a4400886f90cde1bdc35d86510136215415587dd1d16228c399889d05360a641b183590852286c8038095060622842e786e3065e00ac13881a70199026e42a800d0dde194404d40a3801a1bbc03581dd0312005445486e5113501ae00a80748067005413c801105fe043400686ef0ca207743218e91006601ac0c486e5115101ae00a8a27131a004c64789ba806707740088015001a1bbc019800f00d60d843218e910ca2028c0ba8c8f1d16041c4df87670ffd028e00a800d0dde00cc007806b06c2004c42a800d0dde194400a809b991e21a2035c6430fba13a427684c50a8214544c8403380220bfc00686ef0d3a1944321801504f2077401980bd002611d403584e90136158c216406b80d6323c5ff409b8c861f742768541131900ce00686ef0c8600540ba87dd06be190c74883d10fb900560018011009a005404d800d0dde190c208800f1caa21aa00ac09b001a1bbc051859d002200cc7d686431ca60d4c208800f1caa078c0f683550cba19441e98cfd020610f48128065024621f439b801519fa03b47ec88b2802b0194254847d0029028e051809b813600cc00686ef0ca221cc7d38c8e8147003463686ee81430134008409f815e1e9a019c033013709ac0084033a04a00cc00686ef0c86217c29d8e5306a6000c0c2809e8067043401080118022138c01980f908260e42019c0331092138c76188370022004c00686ef0ca2323c41c4033801a1bbc321829d1d21004604d8033001a1bbc05085970dca0b0c00889ea8143004404d84a901f220e2019c09b095203e40088839013612a407c9025109a026c25480f9002200343778573204a1b5c03286bf0a7620dc00686ef0ca2026c25480f9052e323c83180331075027e2b986bf0ea625ca04dc13501360044180810a8137003437786510c8601d40ee81890586150427384ed0aca0d841558a1917c23dc4495401189c60042039cbe10d7d01862a0878c80a7139403a4001800212f46d74001800204bc02980731be60424106806080e7014c000812b025e068c03981b30136027c19980a105923ffc07f84450bde122c07e8d35001e363c4db8b65026d0286000812f057e1414059409f813604bc65580610595026e18b839680e7014c000812b00ca409400686ef0ca204bc0d184a113d23f3416382cb01360a842f7800f064607440998dbb1352122c09b80a3015a099a029c0010256409400686f1025e0b3c4f48053013e01cc07a904680e701945de8072813f12844f4809b00ca003437b86bb0dde19440d18445091606544d4813104ce12d4056406183a2111a029c011053e0b3c0738060800304bc0a2809f0942049c029829f0142037c1d9800109c202ca029c127013e27a41089025013e27a47e6812709420514010812b00ca003437b86bb0dde194409781a313360a54222848b032a26a413381dd03f6014c0bd82ab02862362093c2a1024e073c05941278542027c4f484a1028a00840938b031335049e0c987bc813f051416781b3013e006c1508ca71c1e34e40c587f4813f0b3c0a2812f0292049c0108075013e099a0a4c2cf02920a8c5e541498b4a07ec5e28074828b1c540959025001a1bdc35d81a3029203e40a2414980ca003437c866f0dee1aec3768c4d0dde19442c48845116a12d40a18a47149a265c48a85ad066227b4460887d002627120a2c0651082210c0a1c44f096904de0328323014622d409ac0f9108504ae0268e2902561bf429a807482630c8c2f7800e825b1b04455412b89023162091c48701b5048601080bc823b2c1c585411783d60512000c001147d04360008b0e8217000462940fb80021bea07ac001047503ce00089c281df00047e740e98002395a06ec0011b45036e0008c7c81b3000470540d3800235da062c001039902f600085a6816700042b840af90d6041c42740a59d422062050c02115fe29044814093800227742b8408f81b6021a042c36f06fa26f203ec45b001d01461af800e80671be433786ef0cba297c68990811fa100c632c86f90019002e00080b2800b079c7dc400180020eec005800102ba001454885a30fc20002005c00f001600040188add0742317c56d4031806200040bb856d194d00c600086a52005002e00083bb19d200042be85a30dba099c7618ab8800b1f6c000c00b0062111c15d8a7d159a00c40008447001600cc1cf805115c201f4002400b8002105c01880330ada15ec1668fd320ae168c19b800b033e000420c81b880fb0fec3f8405180620aec56e40338b46000428a8e0f017a097c20b8031088e415c15e8adf00a201f2018c3af0003000424a800a8003) (q (ReplayFast.packedGroup 6 0x7c00c801b002e00741be904d0226016c021804f01be02c40dd837d0a1e0b545f78b23014e02f45f8405b8032007c1be843c8033007c00c8dbd1c5e018c06580df009a0034058902500a6017c02d802f0a8a01f45b38f2e8033007c0268067003201bc2678d9109ed01be033806301ad019e08a806380c60444033406381be007c0978b29087a3b94031808480cf409406f801f025e2ca405982950146040c0068f31009a019c4ea80b700ee13dc29981dd00de0352033c75b192a019a06fc51b003f120400f40138b4a375c00981db0479007e1ce801f08723f0411440db8946193a02cca6712be273c4f7821f1239007e02c804d003e014a02cc02b009a0164261839d0206014c00085431c69007e006802b204a025400f40ad820e045a04ec47f01d101d620b8eb900ea0b440488023015a07e4209837f013a0b3c60340759d720b4403a40d58f8e00aa066c00103d200aa064c483079a11c2007c3a9001d02fe1c5800e817b0e8c00740a9874a003a034c069001d02861d3800e80db01b4007408d88aa003a03bc10f024901ae2bc80be803f13ac000400d80d6007c23a8e29209a373c24a8681001a119a035c0770826007e050806b00ca0ddc00f80111b7a040c046859d0006143c018827f015e0ef429386d5192233f401540a180d6000c000806b00ca16740188061005607a412d848f19ae0042046d025005d020e1ae800e8097323c01840398a86014a01bcbbf11fe24ec4fa89af1e8e38cc4f64007809a0bf4003825f0642000c003809b006e00940258001018e00e2025c593005d00e60009047015e13140ee8186806f07740018011004a000402f84c90029001e11980110b2a026c003800f0006009400080a1098e01ac02f835d13f5001e2088515015e08cc0128f2b0002088404d806b0642004429d859500c2001c29481e90151008e01180371da212fc06d4037804638c4207841b0201008e025803700463b4401c86e68047012c041851f004600dc17f808d16ca03ec06a408d80460bfc070864a804700dc02582ff010602f4011851f1b160ffc73e82cf1c2900de17f84830179008e026804b001e020c00082ff01960a9c03880bd00ea0464586806d004e008c01b835f03ba2ee45af83ed06fd012e0468011009608bc06680c91da206440ca8ef6819302340088419009608bc06680c91c620402066ce3114ad031e2a0805e80971064046801105fe02f4718808304c6097c5b2804b07ca3b4c2de408d8822105c20684190a420bfc71881011da21b9c1678b650372031c0c7808d1cc5000600088c2819700043dc40bf80020752058c001035502a600080a8815f000446440ad8002234a051c0010dd502860008a3a813b00044b1409580021c1a03bc0010c1101d600080ca80e70004774406f80022532035c0011f0d019e000877080c700043a44061800220ca02fc0011149016e00088ba80a70004425403d800224d2019c001110d00c60008874805f0004468402d80022382015c00110c1009e00088ec8047000448c4015800222c2008c00111990036017802d0ab1000601580150062008c008800d004e1bbc328805b006601d402981dd0562396c000807700bd00ce011826b002900c6008802b10b50006097800102c100ae01280158022005442d8015106e00f400a902501223df44318c050ea5005600a803300c2018c0f2802b0022396c01882b0805700cc01585890a3e005403181e5204a00cc015800101ee1bbc32882b1020604bc2f94063806600444224061806607e403a8ca900b71624015851e80b30a7c0594033806600f66e08022806701d40ee802b204a03dc377865105560a5401184d1016500ae0158591004500ae0158295001a1bbc328850f00ea00440ee81d88057008c26b80b28047008c015811f004600ac0a980231c5200ac6c88cad01e1008e011802b001a1bbc328805900ca409400a803300c227b40f280b1010600343778065007a000c02d40618056008c041800d0dda313437a86cf204a2124287884d108e16042658f670a8e13f424583890885016e2b980630d7d00f6041800d0dde19442b9803d03ba091c6478c3312621afa019c0230056020c00686ef00b2019481285731356016c35f4023a04a00ac01980610046016a030d025005600cc030801500460034377865100c627b4424850f10762134033884680c300cc0158025000616dc29f8545114500ce81280590056008c019803d03ba38846c880bf016e3e8a019d025001a1bbc2b980330d7e000c619403380b200cc0324059812200aa019cf31005700440159025118a00cc00886fd00ea000c437885b1d863f1a019d025002200cc2529025006601640088c6e80b3019400884a4806700ac00888450a7e2302015d02500560044462402b80560044460402b8042043400888b5002200ac7a58033000621ba019cf4b1a021bb462686ef0cba0044019888100b20c14651852305be122c58d40339a021bbc32e86510022216c7e38cfd03ba34f41108d5906061b9c167804d1cb500ae0088d010dda3134015886f0ea6004454f820b056a2202015c0110ea6000c7c24015a04a20d401580250066000c00a84a90e1a2074604882680670044416881f0066003437786511042323c0ee8152806700cc40f801509524094032882100c217d477581dd007a) (ReplayFast.packedGroup 6 0x30640438179061230a4023805f1792023c0248040803700342a6854b0a8e00040058007002609145a9805700d2008400d8c2e8043013c6258c410612021a00dc2d7048a16a43118c37045e310404381790612012c625400d8002004c011800d10de286c6cf80470281003600d801309f200042998dcd0019006e00080070026016c27c801b0a6e383c1198017004204840a0807108ea011c017802b11ca25b4036808d167e02e427d844116a500be028886a805700ac0468c170d421b1c36f882080571314478809f0251006e37f85310035001e009805b09f2001c3d38a1b1b3e011c2f8400780b61bfc003801b80460084394400784421e9416b87a10046001c1828fc9032e40d400b8e5a800f008c03580428003004c2a388310046001c2a3885f000200ac262801b00ce00cc71a8107010500ae0fc885f002e015200dc06d10be039442440078a8e016c3db40018a8e016c3db85471062001c00085470055001e00d8547000e01b4017803b01120e2422340078b2600e400382068037016c03f808119f6011400d80bb04c22cac06e8242805f00ec27d802f167d00ee000854700b613e401780b916a62cb400b8f251a1a2c32017c017011a151c457402b802e002c01588ae8017016c67b40018a8e0c0c027802f008e20c40008017001500de59384fb1665002e009802310be016c00581f90076015401b8033010a014a02ac06d1492257c046810703ca2e6c5348b34806f13140b3803712a900ee01d8055102d002e011885f00b6002c40b880900a2343447e400b8046217c00589cf138e131401bc051020e04a2005c06d00b60bf4038885f00b613e408c8d0b023a10ac069807300f500062d482d700be151c41880470606217c02d84f90046004c040800100b200dc005805582ce1f4a000c0130046151c418885f0a96000402a806b898a07a464786550d8e024c2744001848a016c011885f013a205c00081e9102601ac7f3409d848a008c0368f0f00df28947e48fe7020a0a340d282728017217c0fc86b516263f9a003c023123a217c02d87a101ba11d400b8007122e243c028808d02fe002c037402b80da00aa04ac59d084a108c0d682ac8127005c009805100a5024600b88aa811f05f4047400d81260032044c2bd0019016e02d800c809f0ae4006404785760032017c2b300190076023801d048a04640118013005e20a404681f91d862e6a017c245004607e4017801d02320a2c7618b92808f004c3d787a10f4a007401181e50562195436387b300a238fa017c03d00a60074018802900ca013c0f282b10cae1744009806d005e052c7118051004601d200ec01d003e1ed4011804701560a2c1228e5b038e3b5c365866f0c623182023c0ab204a008c2108e5b0b26059c4038047098a1ebc1838cd10bda18ec75d408580a202b2041c01700a501f600b837e8023005c1f884ef0021007600e80d080b3007402c4037803a00da03cc01d14a901de00e8cca800305940004075803a2032039c01d130d01be00e862680d700745284067803a1a2a031c01d0ab5018600e87f280bf00744f3405b85a6000202ac01d13dd014e00e887c809f0074411404d803a2202025c01d064d012600e81b6808700743f4403d803a1ea201dc01d0fd500e600e88fe8067007449d4031803a2142007c08d00a2003a017c08d00fa22a2016c01d037500ae0468b508053000400e8154804f0074181887d1436420a012c0170149008e28c8000803f144c000401d85a2000200ac55d0001004e28e8000802303bc08d400d98d20002003c541000d000600b8000800f020c66940018056018400380230002079402940018002001c011801300ca00444a280308003018404880cd002a00ac00880910002001c03a82b10caa1b1c7a380af0a2a003402882ae80330a6c06740078066001c0158053204a00bc0098018800f40940038095005600340088031005200ba008c01d0022151402940118022017a00ec011004a031c0004011a04a00bc00f80010a76004400e802d0b2202ba00ec027003a008c1828032805b1614015801d0046009c16b801f000214ec0088543005a00e464d87110e2e194432e866f00963564019832d14be078c0f48cb4807305ac24580c8805b1614013802b052e007c000853b00220b743308717155e326a013c01f0002150c01380130079009e81280070061007600e801f804a370400f40198062087c0304007804a001c039800d0002004429d802b0c8a0182003c0071435004e00c8dd7013a0364009401f802214fc029401d8072000200cc02b001a014c812802f0b26006401d800080330a7c015805300660184812802f00320c0c7e98201051615e4006801d002214fc76f862f04350076015829f00a600cc0309025005e00641818fd309a2143c5bc40198b2615e40068f7900f214fc2a280010022370402f4017803e14647d18019002e007c6d785a50bd20b3c0978f3106e60df41b780e3004e291421b84728033007c00c837306ee007405a801f010a13bc059401d81120066026801f0032007427b84cf087a006400f80c30229009e00f804d0456007606281f68033007c28d904d003e0df400d8017009a409405180131ef60064024843c803300341be801b019609ec008824118920154081801900da092c0294019805a14fc0358026802f))) (q (ReplayFast.packedGroup 5 0x26c437830501b633f2004c02300061eca003c0030046211400b805b0039000e00b8003000a00240f4800711361504014800a8013005c0018828800f005c0018829002e000c02980090002161400281e91932001c00b809910d5001e001805b000d002600180088017005c032803e801340940044003800a0034812805b1e2e005c00085850b26016c002800d020e002c0f4803d193218ec04f80030f590036002800b0026131402881288017001402d87a1020e003c006859d0026014474786c90d46002c2b38430801f004c046400d800a016c3d09025106a004c08380010b0a1314028808d182e1a8434d86c70d9e313427484fd09fe07b405f8def003216ba005c051086202546f74005903e0054002902510c5001600b8013003e00c402d87a500da002c006892b1332001476b400d8016004c02d87a500da00c402888371c7e001676a80048017007c42e8017002600c4005800d06060c1442b80510bca217c50d884e801b005c00980011bf61c4c344805b0f4a01b40078856801700042c2803100160c14060400b88ea03744274009802e22ca003c017003a2102000c4f900b6000400380090026008c00581f90c2600343d08035002200ac01b401183f202840548c0d0672383c29b83df00f9003627c8001000e004c0048613004607e402d808d001a00440a380a101522e64606801707e1004600380010012004c011808d001a13e430981f90016016c01b804f01122cbc47485ab00c22cda006c00d004a00ba006c0170259002600980070002016c27c8009004600d40fc800d0c263042006c4f909f600ac5fd400980020024005806d09f2184c01340098002002c27c8613004e01a4003802303f2016c2a3854b0a9a1614004800d009e011c00d84fb017a2f24616813900222e9200dc1f9182230bc5e68063188a04f465d832f012e2002004c0570002001c01181f90a96153427c85ab00123044031830701161894622802b185d002602b805b09f213ec0158c3100c230640048bec801b13e46258c0b09f630ec6148d7b1c1e30d2003c00109f2184c2a58547000200340058007002613e400d806d0042009e5a984fb00562cfa010c08d010601b401182450042005c42b402180de07a4048401b8a8e000400682d70016001c009824509f216a4015801b011a009c01084fb0c4600bc217814702762d3c0238b16805f005c475402180b600840a380a101522e8c0088c2a8043008459d40278b52005c013402180b6011c02f8b15027e01dc590401b89f20004009800d0a9a152c015801b09f60082015c08902822de2010c05d05ae002c0038013048a016c2d48b3f00d2) (q (ReplayFast.packedGroup 2 0x7c456880f0b6a22843da80ea800f000400340038002000c003c01f117d000e00f841300b6005c0328001115a014400287b5023200b403c8163172202343d040018002000c011804c8003016c00b80010012008c0018e5b023200b445a88ab00ea11445c84001802e008c8128005000e000c72d88c50002) (ReplayFast.packedGroup 0 0x4c011805b002e001c00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22555 : (runProg 6 (evenMask 217) (s22555,get4 s22555 0) p22555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5658,Z917,Z917⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z7512 u28 28) u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3425⟩,⟨⟨(R Z192 u84 84),(R (R Z4985 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1169 71),Z6006,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 (R u109 Z2380 109) 126),Z3645⟩,⟨⟨(R Z436 u105 105),(R Z5126 u84 84),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6720 u88 88),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R Z2636 u52 52),Z3874⟩,⟨⟨(R u7 Z714 7),(R Z5352 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,(R Z6978 u108 108),Z1760,Z1760⟩,(R u57 Z3019 57),Z4464⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5707,Z1023,Z1023⟩,⟨Z2140,(R Z7591 u28 28),Z2140,Z2140⟩,Z3498⟩,⟨⟨(R Z294 u78 78),(R (R Z5007 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6202,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2437,Z3712⟩,⟨⟨Z493,(R Z5188 u84 84),Z493,Z493⟩,⟨(R u91 Z1592 91),Z6780,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2719,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5401 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z7097 u28 28),Z1820,Z1820⟩,(R u126 Z3205 126),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4927 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,Z5770,Z1074,Z1074⟩,⟨(R u107 Z2233 107),(R (R Z7714 u88 88) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3530⟩,⟨⟨(R u71 Z325 71),(R (R Z5043 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1379 91),(R Z6409 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2503 u108 108) u128 128),Z3775⟩,⟨⟨Z555,Z5251,Z555,Z555⟩,⟨(R u1 Z1666 1),(R Z6818 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2789 62),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R Z810 u78 78),Z5540,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1894,Z7189,Z1894,Z1894⟩,Z3321,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5855,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R Z2264 u43 43),Z3596⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5071 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1472 u30 30),(R (R Z6566 u28 28) u119 119),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2556,Z3825⟩,⟨⟨(R Z594 u108 108),Z5301,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1729,Z6888,Z1729,Z1729⟩,(R u57 Z2944 57),Z4231⟩,⟨⟨Z868,Z5601,Z868,Z868⟩,⟨(R u104 Z1954 104),(R (R Z7358 u28 28) u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3373,(R Z4797 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),Z5666,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2021 71),(R (R Z7527 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3437⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4990 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,Z6046,Z1187,Z1187⟩,(R u126 Z2391 126),Z3654⟩,⟨⟨(R Z461 u14 14),(R Z5134 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1569,Z6740,Z1569,Z1569⟩,(R u116 Z2649 116),Z3878⟩,⟨⟨(R u7 Z722 7),(R Z5361 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z7049 u108 108),Z1765,Z1765⟩,Z3071,Z4511⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5715,Z1046,Z1046⟩,⟨Z2151,(R Z7601 u108 108),Z2151,Z2151⟩,Z3505⟩,⟨⟨(R u7 Z304 7),(R (R Z5014 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1296,(R Z6310 u28 28),Z1296,Z1296⟩,Z2454,Z3732⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5197 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1606,Z6794,Z1606,Z1606⟩,Z2741,(R (R Z4065 u14 14) u78 78)⟩,⟨⟨Z777,(R Z5410 u90 90),Z777,Z777⟩,⟨(R (R Z1844 u40 40) u52 52),Z7112,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3211,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4933 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5775,Z1079,Z1079⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z7750 u28 28) u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3546⟩,⟨⟨(R u71 Z331 71),(R (R Z5049 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6478 u108 108),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u57 Z2515 57),Z3782⟩,⟨⟨Z564,Z5258,Z564,Z564⟩,⟨(R u65 Z1695 65),(R Z6840 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2839,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z5549,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1902 109),(R Z7223 u108 108),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3326,Z4772⟩⟩,⟨⟨⟨Z159,(R (R Z4968 u14 14) u78 78),Z159,Z159⟩,⟨Z1129,Z5862,Z1129,Z1129⟩,(R u109 Z2330 109),Z3613⟩,⟨⟨Z387,(R (R Z5076 u84 84) u90 90),Z387,Z387⟩,⟨Z1479,Z6606,Z1479,Z1479⟩,(R Z2584 u52 52),Z3850⟩,⟨⟨(R Z598 u108 108),Z5309,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1740,Z6892,Z1740,Z1740⟩,(R u57 Z2948 57),Z4251⟩,⟨⟨Z879,Z5632,Z879,Z879⟩,⟨(R u104 Z1963 104),(R Z7410 u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3382,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),Z5671,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z7548 u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4996 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),Z6114,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2426 u43 43),Z3668⟩,⟨⟨Z470,(R Z5146 u84 84),Z470,Z470⟩,⟨Z1581,Z6749,Z1581,Z1581⟩,(R u116 Z2694 116),Z3882⟩,⟨⟨(R u71 Z736 71),(R Z5368 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1789 u43 43),(R Z7078 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4567⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z5737,Z1056,Z1056⟩,⟨Z2160,(R Z7627 u108 108),Z2160,Z2160⟩,Z3515⟩,⟨⟨(R u7 Z315 7),(R (R Z5019 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6350,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2467,Z3754⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5224,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6798,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2764,(R (R Z4075 u14 14) u78 78)⟩,⟨⟨Z783,Z5522,Z783,Z783⟩,⟨(R u104 Z1851 104),(R (R Z7133 u28 28) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z3234 u64 64),(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),Z5784,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2255,Z3564⟩,⟨⟨(R u7 Z335 7),(R (R Z5056 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1427 91),(R Z6506 u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2538 121),Z3801⟩,⟨⟨Z575,Z5270,Z575,Z575⟩,⟨(R Z1706 u105 105),(R Z6852 u108 108),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R Z2849 u56 56),(R Z4147 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5575,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1920,(R Z7297 u28 28),Z1920,Z1920⟩,Z3337,Z4778⟩⟩,⟨⟨⟨Z163,(R (R Z4974 u14 14) u78 78),Z163,Z163⟩,⟨(R u7 Z1139 7),Z5958,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R u109 Z2345 109) u125 125),Z3620⟩,⟨⟨(R u1 Z396 1),(R Z5105 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1490,(R Z6638 u108 108),Z1490,Z1490⟩,(R u116 Z2590 116),Z3860⟩,⟨⟨(R Z625 u45 45),(R Z5338 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1749,(R Z6897 u108 108),Z1749,Z1749⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R Z4308 u90 90)⟩,⟨⟨Z889,Z5641,Z889,Z889⟩,⟨Z1977,(R Z7446 u28 28),Z1977,Z1977⟩,Z3388,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5692,Z982,Z982⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z7584 u88 88) u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3471⟩,⟨⟨Z270,(R (R Z5001 u14 14) u78 78),Z270,Z270⟩,⟨(R u57 Z1244 57),Z6138,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u109 Z2430 109),Z3677⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5155 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u91 Z1585 91),(R Z6760 u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z5377 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),Z7088,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z3181 62),Z4691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4923 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1067,Z5746,Z1067,Z1067⟩,⟨(R (R Z2183 u105 105) u108 108),(R (R (R Z7693 u28 28) u88 88) u108 108),(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,Z3522⟩,⟨⟨(R u71 Z320 71),(R (R Z5038 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1372 91),(R Z6386 u108 108),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2479 u40 40) u64 64),Z3760⟩,⟨⟨Z548,Z5241,Z548,Z548⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6808 u28 28),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R (R Z2771 u119 119) u125 125),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z806 u78 78),Z5531,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 Z1860 116),(R Z7148 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,Z5842,Z1107,Z1107⟩,Z2259,Z3570⟩,⟨⟨(R u7 Z340 7),(R Z5062 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R Z6531 u88 88) u119 119),Z1461,Z1461⟩,(R u121 Z2547 121),Z3808⟩,⟨⟨Z583,Z5294,Z583,Z583⟩,⟨Z1720,Z6884,Z1720,Z1720⟩,(R u57 Z2940 57),Z4207⟩,⟨⟨(R u65 Z856 65),Z5588,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u40 40),(R Z7332 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3353,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4979 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),Z5978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2362 62),Z3637⟩,⟨⟨(R u65 Z421 65),(R Z5114 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),(R (R Z6698 u108 108) u119 119),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2613,Z3864⟩,⟨⟨Z705,(R Z5346 u90 90),Z705,Z705⟩,⟨Z1756,Z6926,Z1756,Z1756⟩,(R u62 (R u57 Z2972 57) 62),Z4399⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5648,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z7494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3417,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),Z5659,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7515 u88 88),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3427⟩,⟨⟨Z194,(R (R Z4986 u14 14) u78 78),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z6014 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 (R u109 Z2382 109) 126),Z3647⟩,⟨⟨Z440,(R Z5127 u84 84),Z440,Z440⟩,⟨Z1553,Z6731,Z1553,Z1553⟩,(R Z2638 u52 52),Z3875⟩,⟨⟨(R u7 Z716 7),(R Z5353 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,(R (R Z6988 u88 88) u108 108),Z1761,Z1761⟩,(R u57 Z3020 57),Z4476⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z5710,Z1032,Z1032⟩,⟨Z2141,(R (R Z7593 u28 28) u108 108),Z2141,Z2141⟩,Z3500⟩,⟨⟨(R Z295 u78 78),(R (R Z5008 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6218 u108 108),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u109 (R u107 Z2438 107) 109),Z3713⟩,⟨⟨(R Z514 u27 27),(R Z5189 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1597 91),(R Z6783 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2723,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z758,(R Z5402 u90 90),Z758,Z758⟩,⟨Z1822,Z7100,Z1822,Z1822⟩,(R u126 Z3206 126),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4930 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,Z5772,Z1075,Z1075⟩,⟨(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R (R Z7729 u88 88) u108 108) u119 119),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123)⟩,Z3531⟩,⟨⟨(R u71 Z326 71),(R (R Z5045 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1384 91),(R Z6410 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2507,Z3776⟩,⟨⟨Z557,Z5254,Z557,Z557⟩,⟨(R u1 Z1672 1),(R (R Z6829 u28 28) u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2790 62),(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),Z5544,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1897 u45 45),(R Z7198 u108 108),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3322,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5856,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R Z2266 u43 43),Z3606⟩,⟨⟨(R u71 Z365 71),(R Z5072 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1475,(R Z6586 u108 108),Z1475,Z1475⟩,Z2560,Z3830⟩,⟨⟨(R Z595 u108 108),Z5302,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1732,Z6889,Z1732,Z1732⟩,(R u57 Z2945 57),Z4232⟩,⟨⟨Z873,Z5606,Z873,Z873⟩,⟨Z1957,Z7399,Z1957,Z1957⟩,Z3375,Z4814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,Z5667,Z956,Z956⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7535 u108 108),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3441⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4991 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R Z6062 u28 28),Z1193,Z1193⟩,Z2401,Z3661⟩,⟨⟨(R Z462 u14 14),(R Z5138 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1574 u27 27),Z6741,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2655,Z3879⟩,⟨⟨(R u7 Z723 7),(R Z5362 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z7060,Z1768,Z1768⟩,(R (R Z3092 u52 52) u64 64),Z4531⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z5732,Z1049,Z1049⟩,⟨Z2154,Z7605,Z2154,Z2154⟩,Z3506⟩,⟨⟨(R u7 Z305 7),(R (R Z5015 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6318,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2455,Z3749⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5198 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1614,(R Z6795 u88 88),Z1614,Z1614⟩,Z2743,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨Z778,(R Z5414 u90 90),Z778,Z778⟩,⟨(R u104 Z1845 104),(R Z7114 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3231,(R (R Z4739 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4935 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5777,Z1082,Z1082⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),(R Z7778 u108 108),(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,Z3547⟩,⟨⟨(R u71 Z332 71),(R (R Z5050 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6479 u108 108),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨(R Z572 u28 28),Z5261,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1698 65),(R Z6841 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2842,(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z5568,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R Z7261 u108 108),Z1903,Z1903⟩,Z3327,Z4773⟩⟩,⟨⟨⟨Z160,(R (R Z4969 u14 14) u78 78),Z160,Z160⟩,⟨(R u7 Z1132 7),Z5871,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u109 Z2336 109),Z3615⟩,⟨⟨(R u1 Z389 1),(R (R Z5078 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,(R Z6614 u108 108),Z1481,Z1481⟩,Z2585,Z3854⟩,⟨⟨Z599,(R Z5329 u90 90),Z599,Z599⟩,⟨Z1743,Z6893,Z1743,Z1743⟩,(R u121 Z2951 121),(R Z4259 u90 90)⟩,⟨⟨Z882,Z5634,Z882,Z882⟩,⟨(R u104 Z1965 104),(R Z7413 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3384,Z4834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,Z5687,Z971,Z971⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z7568 u28 28),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4997 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),Z6118,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2427 u43 43) u45 45),Z3670⟩,⟨⟨Z481,(R Z5150 u84 84),Z481,Z481⟩,⟨Z1582,Z6750,Z1582,Z1582⟩,(R u120 (R u116 Z2697 116) 120),Z3883⟩,⟨⟨(R u71 Z739 71),(R Z5372 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u43 43),(R Z7084 u88 88),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 (R u57 Z3125 57) 62),Z4575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,Z5738,Z1058,Z1058⟩,⟨Z2161,(R (R Z7639 u88 88) u108 108),Z2161,Z2161⟩,Z3517⟩,⟨⟨(R u7 Z317 7),(R (R Z5020 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1368 91),(R Z6358 u88 88),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R Z2475 u40 40) u64 64),Z3755⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5231,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1635,Z6799,Z1635,Z1635⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R Z4077 u14 14) u78 78)⟩,⟨⟨Z801,Z5525,Z801,Z801⟩,⟨(R u116 Z1854 116),Z7137,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z3235 u64 64),(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),Z5788,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2256,Z3566⟩,⟨⟨(R u7 Z336 7),(R (R Z5057 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1430 91),(R (R Z6518 u88 88) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2541 121),Z3803⟩,⟨⟨Z577,Z5271,Z577,Z577⟩,⟨Z1712,(R Z6865 u108 108),Z1712,Z1712⟩,(R Z2850 u56 56),(R Z4176 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z7301,Z1924,Z1924⟩,Z3341,Z4780⟩⟩,⟨⟨⟨Z164,(R (R Z4975 u14 14) u78 78),Z164,Z164⟩,⟨(R u7 Z1141 7),Z5962,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3632⟩,⟨⟨(R u1 Z398 1),(R Z5109 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),Z6642,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2596,Z3861⟩,⟨⟨(R u109 Z641 109),(R Z5339 u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1752,Z6898,Z1752,Z1752⟩,(R u62 (R u57 Z2966 57) 62),(R Z4311 u90 90)⟩,⟨⟨Z897,Z5642,Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z7449 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5696,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z7588 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3472⟩,⟨⟨Z285,(R (R Z5002 u14 14) u78 78),Z285,Z285⟩,⟨(R u57 Z1245 57),Z6142,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u109 Z2431 109),Z3707⟩,⟨⟨(R Z490 u90 90),(R Z5156 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1586 91),Z6767,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 (R u116 Z2704 116) 120),Z3983⟩,⟨⟨(R u71 Z746 71),(R Z5380 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R Z7091 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 Z3182 62),Z4716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4924 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5748,Z1070,Z1070⟩,⟨(R (R Z2185 u105 105) u108 108),(R (R Z7701 u88 88) u108 108),(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,Z3524⟩,⟨⟨(R u71 Z321 71),(R (R Z5040 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1373 91),(R Z6387 u108 108),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2480 u40 40) u64 64),Z3762⟩,⟨⟨Z550,Z5243,Z550,Z550⟩,⟨(R (R Z1658 u88 88) u128 128),Z6809,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,(R u62 Z2777 62),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R Z807 u78 78),Z5532,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z7176,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z3317,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5846,Z1108,Z1108⟩,Z2260,Z3589⟩,⟨⟨(R u7 Z342 7),(R Z5063 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),(R Z6538 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2548 121),Z3818⟩,⟨⟨Z584,Z5296,Z584,Z584⟩,⟨Z1723,Z6885,Z1723,Z1723⟩,(R u57 Z2941 57),Z4212⟩,⟨⟨Z859,Z5591,Z859,Z859⟩,⟨(R Z1948 u40 40),(R Z7333 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3355,(R Z4789 u90 90)⟩⟩,⟨⟨⟨Z189,(R (R Z4980 u14 14) u78 78),Z189,Z189⟩,⟨(R u7 Z1148 7),(R Z5986 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2365 62),Z3639⟩,⟨⟨(R u65 Z424 65),(R Z5121 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),Z6713,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2632,Z3866⟩,⟨⟨(R u7 Z707 7),(R Z5347 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6947,Z1757,Z1757⟩,(R u126 (R u121 Z2992 121) 126),Z4407⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5649,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z7497 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3418,Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5661,Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z7518 u88 88) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4987 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z6026 u119 119),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,(R u126 Z2386 126),Z3649⟩,⟨⟨Z450,(R Z5128 u84 84),Z450,Z450⟩,⟨Z1557,Z6733,Z1557,Z1557⟩,(R u116 Z2642 116),Z3876⟩,⟨⟨(R u7 Z719 7),(R Z5356 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,(R (R Z6997 u28 28) u108 108),Z1762,Z1762⟩,(R u57 Z3029 57),Z4488⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z5712,Z1038,Z1038⟩,⟨Z2143,(R Z7594 u28 28),Z2143,Z2143⟩,Z3501⟩,⟨⟨Z296,(R (R Z5010 u14 14) u78 78),Z296,Z296⟩,⟨(R u121 Z1279 121),(R Z6291 u119 119),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 (R u107 Z2439 107) 109),Z3715⟩,⟨⟨(R Z515 u43 43),(R Z5195 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1598 91),(R Z6789 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2735,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨Z764,(R Z5406 u90 90),Z764,Z764⟩,⟨Z1827,(R Z7103 u108 108),Z1827,Z1827⟩,(R u126 Z3209 126),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4931 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5773,Z1076,Z1076⟩,⟨(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),(R Z7741 u28 28),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123)⟩,Z3534⟩,⟨⟨(R u71 Z328 71),(R (R Z5046 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6411 u28 28),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨Z559,Z5256,Z559,Z559⟩,⟨(R u65 Z1689 65),(R Z6832 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2792 62),(R (R Z4113 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),Z5545,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1899 109),(R Z7211 u108 108),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3323,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4966 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),Z5858,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z2267 u43 43),Z3610⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5074 u84 84) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1476,(R Z6599 u119 119),Z1476,Z1476⟩,(R Z2581 u52 52),Z3833⟩,⟨⟨(R Z596 u108 108),Z5306,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1734,(R Z6890 u88 88),Z1734,Z1734⟩,(R u57 Z2946 57),Z4239⟩,⟨⟨Z875,Z5610,Z875,Z875⟩,⟨Z1959,Z7405,Z1959,Z1959⟩,Z3376,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4867,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),Z5668,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z7539,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4992 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,(R Z6086 u108 108),Z1199,Z1199⟩,Z2409,Z3663⟩,⟨⟨Z464,(R Z5142 u84 84),Z464,Z464⟩,⟨(R Z1579 u27 27),(R Z6744 u108 108),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R (R Z2665 u119 119) u123 123),Z3880⟩,⟨⟨(R u7 Z725 7),(R Z5363 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),Z7068,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4532⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z5734,Z1051,Z1051⟩,⟨Z2157,(R Z7608 u108 108),Z2157,Z2157⟩,Z3509⟩,⟨⟨(R u7 Z306 7),(R (R Z5016 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6334 u108 108),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2458,Z3750⟩,⟨⟨(R u107 Z523 107),(R Z5206 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6796 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2744,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R Z779 u14 14),(R Z5417 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1847 116),(R Z7120 u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z3232 u64 64),(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4936 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5778,Z1088,Z1088⟩,Z2253,Z3550⟩,⟨⟨(R u71 Z333 71),(R (R Z5052 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z6494 u28 28) u88 88),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2530,Z3787⟩,⟨⟨Z573,Z5266,Z573,Z573⟩,⟨(R u65 Z1701 65),(R (R Z6844 u28 28) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2843,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5570,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u109 Z1905 109),(R Z7274 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3328,Z4774⟩⟩,⟨⟨⟨Z161,(R (R Z4972 u14 14) u78 78),Z161,Z161⟩,⟨(R u7 Z1135 7),Z5875,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3616⟩,⟨⟨(R u1 Z392 1),(R (R Z5086 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z6618,Z1484,Z1484⟩,(R Z2586 u52 52),Z3858⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5330 u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1744,Z6894,Z1744,Z1744⟩,(R u121 Z2953 121),(R Z4275 u90 90)⟩,⟨⟨Z884,Z5636,Z884,Z884⟩,⟨Z1968,(R Z7419 u108 108),Z1968,Z1968⟩,Z3385,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4887,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5689,Z973,Z973⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z7578 u28 28) u88 88),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3469⟩,⟨⟨(R Z268 u14 14),(R (R Z4998 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1235,(R Z6126 u88 88),Z1235,Z1235⟩,(R u109 (R u107 Z2428 107) 109),Z3672⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5151 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1583,Z6751,Z1583,Z1583⟩,(R u120 (R u116 Z2698 116) 120),Z3885⟩,⟨⟨(R u71 Z740 71),(R Z5375 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),Z7086,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 (R u57 Z3129 57) 62),Z4587⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,Z5741,Z1060,Z1060⟩,⟨Z2162,(R Z7656 u108 108),Z2162,Z2162⟩,Z3519⟩,⟨⟨(R u71 Z318 71),(R (R Z5036 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1369 91),(R Z6362 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2477 u64 64),Z3756⟩,⟨⟨Z546,Z5233,Z546,Z546⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6802 u108 108),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z803,Z5528,Z803,Z803⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z7141 u108 108),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4941 u14 14) u78 78) u90 90),Z87,Z87⟩,⟨(R Z1101 u30 30),Z5838,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2257,Z3568⟩,⟨⟨(R u7 Z337 7),(R Z5060 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z6519 u88 88) u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u121 Z2542 121),Z3805⟩,⟨⟨Z578,Z5273,Z578,Z578⟩,⟨Z1715,(R Z6878 u108 108),Z1715,Z1715⟩,(R u57 Z2938 57),(R Z4187 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5583,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z7320,Z1931,Z1931⟩,Z3351,Z4782⟩⟩,⟨⟨⟨Z166,(R (R Z4977 u14 14) u78 78),Z166,Z166⟩,⟨(R u7 Z1143 7),Z5970,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2348,Z3633⟩,⟨⟨(R u65 Z415 65),(R Z5111 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R Z6658 u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 Z2602 116),Z3862⟩,⟨⟨(R u109 Z644 109),(R Z5341 u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1753,(R Z6900 u119 119),Z1753,Z1753⟩,(R u62 (R u57 Z2970 57) 62),Z4379⟩,⟨⟨Z909,Z5643,Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z7457 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3413,Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5701,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z2078 104),(R Z7589 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3489⟩,⟨⟨Z289,(R (R Z5005 u14 14) u78 78),Z289,Z289⟩,⟨(R u57 Z1253 57),(R Z6154 u108 108),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u107 Z2433 107),Z3708⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5179 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1590 91),Z6773,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 (R u116 Z2709 116) 120),Z4047⟩,⟨⟨(R u71 Z748 71),(R Z5381 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z7092,Z1814,Z1814⟩,(R u62 Z3191 62),Z4719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4925 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z5752,Z1072,Z1072⟩,⟨(R (R Z2186 u105 105) u108 108),(R Z7705 u88 88),(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,Z3525⟩,⟨⟨(R u71 Z322 71),(R (R Z5041 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1375 91),Z6390,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u104 Z2489 104),Z3763⟩,⟨⟨Z551,Z5247,Z551,Z551⟩,⟨Z1659,Z6811,Z1659,Z1659⟩,(R u62 Z2780 62),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R Z808 u78 78),Z5535,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1871,Z7182,Z1871,Z1871⟩,Z3318,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,Z5848,Z1110,Z1110⟩,Z2261,Z3591⟩,⟨⟨(R u71 Z361 71),(R Z5067 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1470 u30 30),(R Z6542 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2550 121),Z3823⟩,⟨⟨Z586,Z5297,Z586,Z586⟩,⟨Z1724,Z6886,Z1724,Z1724⟩,(R u57 Z2942 57),Z4215⟩,⟨⟨Z864,Z5596,Z864,Z864⟩,⟨Z1949,Z7337,Z1949,Z1949⟩,Z3357,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4981 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5990 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2370 u14 14) u45 45),Z3642⟩,⟨⟨(R u65 Z427 65),(R Z5122 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),Z6717,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2634 u52 52),Z3868⟩,⟨⟨(R u7 Z710 7),(R Z5350 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z6955 u108 108),Z1758,Z1758⟩,(R u126 (R u121 Z2996 121) 126),Z4416⟩,⟨⟨(R Z915 u90 90),Z5653,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),Z7506,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422,Z4852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z942 u27 27),Z5665,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2018 71),(R Z7523 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4989 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,Z6030,Z1184,Z1184⟩,(R u126 Z2388 126),Z3651⟩,⟨⟨Z456,(R Z5132 u84 84),Z456,Z456⟩,⟨Z1563,Z6735,Z1563,Z1563⟩,(R u116 Z2643 116),Z3877⟩,⟨⟨(R u7 Z720 7),(R Z5358 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z7038,Z1764,Z1764⟩,(R (R Z3043 u27 27) u43 43),Z4508⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z5713,Z1044,Z1044⟩,⟨Z2149,(R (R Z7596 u28 28) u119 119),Z2149,Z2149⟩,Z3503⟩,⟨⟨(R Z297 u78 78),(R (R Z5011 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1280 121),Z6294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 (R u107 Z2440 107) 109),Z3729⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5196 u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1603,Z6793,Z1603,Z1603⟩,Z2740,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z768,(R Z5407 u90 90),Z768,Z768⟩,⟨Z1833,Z7110,Z1833,Z1833⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4932 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5774,Z1077,Z1077⟩,⟨(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R (R Z7744 u28 28) u108 108),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123)⟩,Z3545⟩,⟨⟨(R u71 Z330 71),(R (R Z5047 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6434 u108 108),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z561,Z5257,Z561,Z561⟩,⟨(R u65 Z1692 65),(R (R Z6835 u88 88) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2836,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),Z5547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,(R Z7217 u28 28),Z1900,Z1900⟩,Z3325,(R Z4768 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4967 u14 14) u78 78),Z141,Z141⟩,⟨(R (R Z1128 u88 88) u118 118),Z5859,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u109 Z2325 109),Z3611⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5075 u84 84) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1478,Z6602,Z1478,Z1478⟩,(R Z2582 u52 52),Z3835⟩,⟨⟨(R Z597 u108 108),Z5308,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1737,(R Z6891 u28 28),Z1737,Z1737⟩,(R u57 Z2947 57),Z4240⟩,⟨⟨Z877,Z5615,Z877,Z877⟩,⟨(R u104 Z1961 104),(R Z7407 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3378,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),Z5670,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7542 u108 108),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4995 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),Z6090,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2423 u43 43) u45 45),Z3665⟩,⟨⟨(R Z466 u14 14),(R Z5144 u84 84),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1580 91),(R Z6747 u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u120 (R u116 Z2693 116) 120),Z3881⟩,⟨⟨(R u71 Z733 71),(R Z5366 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z7072 u28 28),Z1788,Z1788⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4540⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z5736,Z1053,Z1053⟩,⟨Z2159,(R Z7614 u108 108),Z2159,Z2159⟩,Z3512⟩,⟨⟨(R u7 Z308 7),(R (R Z5017 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1312 u28 28),(R Z6335 u108 108),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2461,Z3752⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5223,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6797,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2745,(R (R Z4073 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),Z5517,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z7124 u88 88) u108 108),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R Z3233 u64 64),(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5782,Z1095,Z1095⟩,Z2254,Z3563⟩,⟨⟨Z334,(R (R Z5053 u14 14) u78 78),Z334,Z334⟩,⟨(R u91 Z1426 91),(R Z6502 u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2535 121),Z3789⟩,⟨⟨Z574,Z5267,Z574,Z574⟩,⟨(R u65 Z1704 65),Z6849,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2848 u56 56),(R Z4135 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5573,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1914 109),Z7295,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z3333,Z4777⟩⟩,⟨⟨⟨Z162,(R (R Z4973 u14 14) u78 78),Z162,Z162⟩,⟨(R u7 Z1137 7),Z5954,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3619⟩,⟨⟨(R u1 Z395 1),(R Z5104 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1487,(R Z6626 u119 119),Z1487,Z1487⟩,(R u116 Z2589 116),Z3859⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z5333 u90 90),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1746,Z6895,Z1746,Z1746⟩,(R u121 Z2962 121),(R Z4291 u90 90)⟩,⟨⟨Z888,Z5639,Z888,Z888⟩,⟨(R Z1975 u118 118),(R Z7445 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3386,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4890,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5691,Z976,Z976⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z7581 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3470⟩,⟨⟨(R Z269 u14 14),(R (R Z5000 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1242 57),(R Z6130 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u109 Z2429 109),Z3675⟩,⟨⟨(R Z488 u78 78),(R Z5153 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u91 Z1584 91),Z6757,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2700 116),Z3886⟩,⟨⟨(R u71 Z742 71),(R Z5376 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1799 107),Z7087,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 (R u57 Z3131 57) 62),Z4659⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,Z5742,Z1064,Z1064⟩,⟨Z2180,(R Z7669 u108 108),Z2180,Z2180⟩,Z3521⟩,⟨⟨(R u71 Z319 71),(R (R Z5037 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1370 91),Z6370,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R (R Z2478 u40 40) u64 64),Z3759⟩,⟨⟨Z547,Z5234,Z547,Z547⟩,⟨(R (R Z1656 u88 88) u128 128),Z6803,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z4081 u14 14) u78 78)⟩,⟨⟨(R Z805 u78 78),Z5530,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u104 Z1857 104),Z7145,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z5841,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2258,Z3569⟩,⟨⟨(R u7 Z339 7),(R Z5061 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R Z6522 u88 88),Z1447,Z1447⟩,(R u121 Z2544 121),Z3806⟩,⟨⟨Z580,Z5275,Z580,Z580⟩,⟨Z1717,(R (R Z6880 u108 108) u119 119),Z1717,Z1717⟩,(R u57 Z2939 57),Z4199⟩,⟨⟨(R u65 Z854 65),Z5586,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1943,(R Z7322 u28 28),Z1943,Z1943⟩,Z3352,(R Z4787 u90 90)⟩⟩,⟨⟨⟨Z182,(R (R Z4978 u14 14) u78 78),Z182,Z182⟩,⟨(R u7 Z1145 7),Z5974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2360 62),Z3635⟩,⟨⟨(R u65 Z418 65),(R Z5113 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),(R Z6690 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2611 u118 118),Z3863⟩,⟨⟨(R Z646 u78 78),(R Z5345 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1755,Z6920,Z1755,Z1755⟩,(R u62 (R u57 Z2971 57) 62),Z4383⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5646,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z7491 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3415,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5703,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2136,(R Z7590 u28 28),Z2136,Z2136⟩,Z3491⟩,⟨⟨Z292,(R (R Z5006 u14 14) u78 78),Z292,Z292⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6178,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2435,Z3710⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5181 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 Z1591 91),Z6779,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 (R Z2716 u84 84) 116),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5397 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z7094 u119 119),Z1818,Z1818⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4926 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,Z5768,Z1073,Z1073⟩,⟨(R Z2187 u105 105),(R (R Z7708 u88 88) u108 108),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3528⟩,⟨⟨(R u71 Z324 71),(R (R Z5042 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1378 91),(R Z6406 u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u104 Z2495 104),Z3765⟩,⟨⟨Z553,Z5248,Z553,Z553⟩,⟨(R u1 Z1663 1),(R Z6814 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2781 62),(R (R Z4101 u14 14) u78 78)⟩,⟨⟨Z809,Z5538,Z809,Z809⟩,⟨(R Z1893 u45 45),Z7188,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3319,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5852,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,Z2262,Z3594⟩,⟨⟨(R u71 Z362 71),(R Z5069 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1471 u30 30),(R (R Z6554 u28 28) u108 108),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2551 121),Z3824⟩,⟨⟨Z589,Z5299,Z589,Z589⟩,⟨Z1726,Z6887,Z1726,Z1726⟩,(R u57 Z2943 57),Z4227⟩,⟨⟨Z866,Z5598,Z866,Z866⟩,⟨(R u104 Z1951 104),(R Z7347 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3359,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4984 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1167 71),Z5998,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 (R u109 Z2377 109) 126),Z3644⟩,⟨⟨(R u65 Z430 65),(R Z5123 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),Z6719,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2635 u52 52),Z3873⟩,⟨⟨(R u7 Z713 7),(R Z5351 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,(R Z6961 u28 28),Z1759,Z1759⟩,(R u126 (R u121 Z2997 121) 126),Z4419⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5656,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7508 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3424,Z4855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22555 ok22555)
