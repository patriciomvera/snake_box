import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s43844 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2684551175) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 100061195714600) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1008916274136907848) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 828753600833699860) (lf 974965) (lf 974965))) (node (node (lf 1319053) (lf 1035913683047514136) (lf 1319053) (lf 1319053)) (node (lf 11946721428) (lf 8043600165833586163756) (lf 11946721428) (lf 11946721428)) (node (lf 999920078253867162) (lf 8855464099248444571744) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 6494001599448057430048) (lf 3211529) (lf 3211529))) (node (node (lf 102265051635858) (lf 1080973869248479256) (lf 102265051635858) (lf 102265051635858)) (node (lf 11732417495893667069982) (lf 8043618185729653817398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13134604257418382426180) (lf 7674476113383164837896) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522861) (lf 1044949473899970598) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 837755298235498524) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 8855337977568157040698) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307900137643) (lf 7231790286609372577804) (lf 130307900137643) (lf 130307900137643)) (lf 3162463))) (node (node (node (lf 1597603) (lf 94563637493767) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 1080966172666970152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586627) (lf 9150593976835685220424) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 136347495235608) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9150422824656682041388) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 9150666050922397696102) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 127555698163744) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 1080987063388209176) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 8043681236124437119030) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062975421309026468) (lf 6493974564656153624584) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 936849889374634032) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 900805693018800156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 8855446063959214129210) (lf 128106595147973) (lf 128106595147973)) (node (lf 925805) (lf 6125012663782550487052) (lf 925805) (lf 925805)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 1026930672914726919) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 1053952271081603112) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827015) (lf 1117012562409111636) (lf 1827015) (lf 1827015)) (node (lf 1007723) (lf 7674728322658879438870) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 981884780365135896) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399003) (lf 8855337969871575646252) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555735073) (lf 936836691678330912) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244315) (lf 7305703376888051138596) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 85767544438812) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8855419040162426601526) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 828759097586614280) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 1071964475802632260) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663461) (lf 8412697168098940895260) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107521091) (lf 8486403099391829803072) (lf 6107521091) (lf 6107521091)) (node (lf 62129856897103) (lf 1044926382410612748) (lf 62129856897103) (lf 62129856897103)) (lf 3309935))) (node (node (node (lf 106507) (lf 1080989262411497483) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 1053965465221333032) (lf 1499315) (lf 1499315)) (node (lf 52232909905995) (lf 8412724223781565628506) (lf 52232909905995) (lf 52232909905995)) (node (lf 15973728446) (lf 828753601236353050) (lf 15973728446) (lf 15973728446))) (node (node (lf 1261025489527685140) (lf 1116994970222805016) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466155454618) (lf 8486511174787770613804) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 127555160940592) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 12953329821) (lf 8486276978811053899804) (lf 12953329821) (lf 12953329821)) (node (lf 6778691653) (lf 9150666024534118629430) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803273) (lf 1044943974328483848) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260753) (lf 1044949475913236548) (lf 3260753) (lf 3260753))) (node (node (lf 129204227498147) (lf 9150666010240467468316) (lf 129204227498147) (lf 129204227498147)) (node (lf 7315529797) (lf 8412724209487914467392) (lf 7315529797) (lf 7315529797)) (node (lf 1657386792661942320) (lf 828744804740546580) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 126450682494987) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1035927976698888232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223433) (lf 1080973869248577608) (lf 6510223433) (lf 6510223433)) (node (lf 1007735) (lf 7453367392674450538516) (lf 1007735) (lf 1007735))) (node (node (lf 1450121) (lf 94560953106456) (lf 1450121) (lf 1450121)) (node (lf 34638307581975) (lf 8633895976193365557292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 9150621011627589025888) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 828755800662294560) (lf 3326217) (lf 3326217))) (node (node (lf 119859250946194) (lf 125351037141016) (lf 119859250946194) (lf 119859250946194)) (node (lf 12953575607) (lf 8633913996089433210934) (lf 12953575607) (lf 12953575607)) (node (lf 13134604257418382180388) (lf 6493920521460625080328) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260721) (lf 882806693443436586) (lf 3260721) (lf 3260721))) (node (node (lf 55528088969251) (lf 8486340029205837201436) (lf 55528088969251) (lf 55528088969251)) (node (lf 15503794375) (lf 1026922976333430842) (lf 15503794375) (lf 15503794375)) (node (lf 129207851638955) (lf 8191020978444014092300) (lf 129207851638955) (lf 129207851638955)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1053936877918584843) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 981890277923356712) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 9150611991234194735176) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 6494019608349008805910) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 900814488306286616) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 8265006130714777223212) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 666609718919331852) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 8191237162221244547104) (lf 3162391) (lf 3162391))) (node (node (lf 121506572181645) (lf 1080989262411497496) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624272032) (lf 8855337975369133785142) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 1044942877501194288) (lf 3244351) (lf 3244351))) (node (node (lf 56628540153895) (lf 8486403079600620503068) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512009) (lf 8855464078357723643962) (lf 13490512009) (lf 13490512009)) (node (lf 892973) (lf 7305604284502109274124) (lf 892973) (lf 892973)) (lf 3408231))) (node (node (node (lf 73735) (lf 123151745449995) (lf 73735) (lf 73735)) (node (lf 62126769446953) (lf 123151745450024) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967005335) (lf 1080987063388209236) (lf 14967005335) (lf 14967005335)) (node (lf 1007709) (lf 6051252716781923729434) (lf 1007709) (lf 1007709))) (node (node (lf 30238247673875) (lf 1053942375476805656) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576050203) (lf 1026915279752036396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401323032608) (lf 792724801734443046) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440925) (lf 936849888569327652) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 1035913683047612444) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8634085132875273601078) (lf 15235342531) (lf 15235342531)) (node (lf 1044962122311188646) (lf 1044931879700398088) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342663) (lf 127556906319946) (lf 3342663) (lf 3342663))) (node (node (lf 1333091880732508196) (lf 8486511165991677591580) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14631395522) (lf 981890277923520576) (lf 14631395522) (lf 14631395522)) (node (lf 13503516619794991923246) (lf 7674638245168773726220) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441009))) (node (node (node (lf 1155085) (lf 1080990361923141643) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 1053967664244621352) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 7453250302382673575962) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 1008911876090232856) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 8634103141776224976940) (lf 4094124077) (lf 4094124077)) (node (lf 7181459491) (lf 15570763893) (lf 7181459491) (lf 7181459491)) (node (lf 3408169) (lf 855785095410728998) (lf 3408169) (lf 3408169))) (node (node (lf 123158188531868) (lf 6863008536317934354460) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907571875973) (lf 8265006138411358617658) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129425608) (lf 8781587002582412951560) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375445) (lf 7674755370644922777670) (lf 3375445) (lf 3375445))) (node (node (lf 128654404575394) (lf 900814488306286632) (lf 128654404575394) (lf 128654404575394)) (node (lf 12249124504285399777292) (lf 9150593972437638709312) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 132507192107185) (lf 828747003763834900) (lf 132507192107185) (lf 132507192107185)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 109955994943499) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 864793387331960872) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771784) (lf 8486484168583169130568) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1007715) (lf 1044949472692011028) (lf 1007715) (lf 1007715))) (node (node (lf 1712305) (lf 109955994943512) (lf 1712305) (lf 1712305)) (node (lf 11437512784544503578662) (lf 7379535393577343860780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 8634112179761805312100) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 7305703374689027883040) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 1008926169741606936) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 8043645207327418089526) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 828744803935240200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 1044942877098541098) (lf 3424567) (lf 3424567))) (node (node (lf 10773096719422698307588) (lf 7379562406379015110684) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453701) (lf 8265123232001670463546) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 6272568601973985820684) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 1026922976333217803) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1053947873035026472) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 8855491107652069310536) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1044931880639922198) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1026915279751708696) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 8855301941074556616748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1576312652513787934) (lf 909811795379175450) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293463) (lf 828753601907441700) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 1080992560946429976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 1026920777310175286) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 6494001586253917896712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375425) (lf 8191264192615101841456) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 981870486714220572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 9150620990736868098106) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 828750301761896460) (lf 16175177957) (lf 16175177957)) (lf 3359083))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 136347495596072) (lf 12953460909) (lf 12953460909)) (node (lf 1843401) (lf 1080989262411497556) (lf 1843401) (lf 1843401)) (node (lf 761917) (lf 7231844337501482516506) (lf 761917) (lf 761917))) (node (node (lf 10256632915856673923078) (lf 900822184887795736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 94905178124558541550600218) (lf 1116987273641623596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321377) (lf 936839989810561062) (lf 15101321377) (lf 15101321377)) (node (lf 3178785) (lf 1044946175230820388) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732825) (lf 6715389547731715719196) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 8634103147273783115830) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 909828288926007304) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195211) (lf 1044943977952362558) (lf 3195211) (lf 3195211))) (node (node (lf 1400875) (lf 8486529180390187106332) (lf 1400875) (lf 1400875)) (node (lf 128657491845314) (lf 1053947873035190336) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040943847) (lf 936849886958714892) (lf 16040943847) (lf 16040943847)) (lf 3539313))) (node (node (node (lf 11611119757) (lf 774704900767711256) (lf 11611119757) (lf 11611119757)) (node (lf 12550824083) (lf 1117019159478976552) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 9150612001129799385178) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326211) (lf 1044942876024799258) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707987) (lf 1080969471201902616) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094009373) (lf 8855473077860397006892) (lf 4094009373) (lf 4094009373)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 8855301948771138011194) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930564976683) (lf 5682263784414951669772) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490133) (lf 1044957172628963398) (lf 3490133) (lf 3490133))) (node (node (lf 1417261) (lf 1026915279751708712) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 9150611986836148224064) (lf 6376005711) (lf 6376005711)) (node (lf 132507057856721) (lf 6051252713483388846100) (lf 132507057856721) (lf 132507057856721)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 136347495235595) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 1008908577555300392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429430984) (lf 8412724213885960978504) (lf 131956429430984) (lf 131956429430984)) (node (lf 811059) (lf 7231844335302459260950) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 125351036780568) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 8412553061706957799468) (lf 101717107957927) (lf 101717107957927)) (node (lf 761941) (lf 9150639028225121796196) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 882806692772347936) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 1117012562409111576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779502624) (lf 8633941017687197483062) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 130307497435301) (lf 7231817306008113594376) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 1044949474168406058) (lf 3391803) (lf 3391803))) (node (node (lf 11611185285) (lf 8486367050803601473564) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142154248) (lf 9150566947541339553850) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7315742821) (lf 7453160222693544607756) (lf 7315742821) (lf 7315742821)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 1026926274868150283) (lf 11074084997) (lf 11074084997)) (node (lf 26941189365801) (lf 981894675969933352) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509764628) (lf 1026940568519524436) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307161204) (lf 936849887629803542) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190542357) (lf 837769590141796376) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 8265042159511796252716) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 101165808132128) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 828755800930730020) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 819740897712603164) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 1116992771199762486) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 828755799051681800) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506497) (lf 891820490707484740) (lf 3506497) (lf 3506497))) (node (node (lf 15436406946) (lf 1053928081825890332) (lf 15436406946) (lf 15436406946)) (node (lf 15638012041) (lf 900825484228100160) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1044925282898968588) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 9740205143286557491204) (lf 1035953265466703883) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131954281685164) (lf 1080983764853276712) (lf 131954281685164) (lf 131954281685164)) (node (lf 16644833480) (lf 1117019159478976596) (lf 16644833480) (lf 16644833480)) (node (lf 16040845503) (lf 8781370839695903424538) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143619768341) (lf 1026922976333217816) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 8634058105779951190060) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714698912) (lf 101166881923120) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326241) (lf 7231889380094826070054) (lf 3326241) (lf 3326241))) (node (node (lf 10625612834976808796184) (lf 774704903452196892) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 55531042021443) (lf 8855473083357955145782) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835915977) (lf 1044939576281907208) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 1044943978355015748) (lf 3490125) (lf 3490125))) (node (node (lf 90067113590792198824411146) (lf 8855473069064303984668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5033730061) (lf 8412697187890150195264) (lf 5033730061) (lf 5033730061)) (node (lf 62129722499121) (lf 1044946173620207628) (lf 62129722499121) (lf 62129722499121)) (lf 3473779))) (node (node (node (lf 647199) (lf 900805692213133336) (lf 647199) (lf 647199)) (node (lf 12416491669) (lf 6863008545114027376684) (lf 12416491669) (lf 12416491669)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 6493992592248802672672) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 1008916274136809496) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 9150666019036560490540) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 6272523563778688778248) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 7453367402570055188518) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 8855256896282189807644) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 8265042167208377647162) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261412394) (lf 6272559594774731063308) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440987)) (node (node (lf 33538124898341) (lf 1116987273641295912) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 8855491103254022799424) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919587504) (lf 7231844334202947633172) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 2684551179) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 981884780365135912) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965263) (lf 1026930672914825288) (lf 7583965263) (lf 7583965263)) (node (lf 958563) (lf 1044926382947483668) (lf 958563) (lf 958563))) (node (node (lf 1450125) (lf 1053928081825431576) (lf 1450125) (lf 1450125)) (node (lf 12349374612) (lf 8264961094718503436332) (lf 12349374612) (lf 12349374612)) (node (lf 999920078253801626) (lf 9150612004428334268512) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 828753601639006240) (lf 3227913) (lf 3227913))) (node (node (lf 119857237680274) (lf 1117002666804314136) (lf 119857237680274) (lf 119857237680274)) (node (lf 11732412989545260630046) (lf 8264979114614571089974) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13134604257418382426148) (lf 1044912088490803208) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178801) (lf 1071984265803972646) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 8043618171436002656284) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 9150485882748046737466) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059)) (lf 3211615))) (node (node (node (lf 106663500726404) (lf 1035922479140667399) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 1116994970222805032) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 8486529204579442917448) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 828752501456273430) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 819749693805658136) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 7379562415175108132908) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101304989) (lf 9150666053121420951658) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 1071957877122252832) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 1117015860944044056) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691323553) (lf 8265042165009354391606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1062977070777794724) (lf 828750301493461000) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3178813) (lf 127555698294832) (lf 3178813) (lf 3178813))) (node (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9150593969139103825978) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 6272586616372495335436) (lf 7584194605) (lf 7584194605)) (lf 3506533))) (node (node (node (lf 11074183301) (lf 1026930672914726923) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 1080973869248479272) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826967) (lf 1026943867054456916) (lf 1826967) (lf 1826967)) (node (lf 1007707) (lf 1044942875756363798) (lf 1007707) (lf 1007707))) (node (node (lf 10537312389) (lf 1008906378532012056) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487963) (lf 9150485875051465343020) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401457348688) (lf 127554087198752) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277083) (lf 1044931881579446308) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 981870486713860124) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9150566945342316298294) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7231916385199915925512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 936857586492899398) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181393995) (lf 8633977051981774651456) (lf 7181393995) (lf 7181393995)) (node (lf 62129856897071) (lf 7453250294686092181516) (lf 62129856897071) (lf 62129856897071)) (lf 3342703))) (node (node (node (lf 221195) (lf 1117018059967332359) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 1080987063388209192) (lf 1532083) (lf 1532083)) (node (lf 52232909840411) (lf 8486511200076538052698) (lf 52232909840411) (lf 52232909840411)) (node (lf 15973728446) (lf 7231871359099246788634) (lf 15973728446) (lf 15973728446))) (node (node (lf 1261021641035644936) (lf 900825483422728216) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104466155389082) (lf 8634085127377715462188) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024067) (lf 127555160989744) (lf 6913024067) (lf 6913024067)) (node (lf 3309863) (lf 7231916401692590342182) (lf 3309863) (lf 3309863))) (node (node (lf 15100813469) (lf 8633850931400998748188) (lf 15100813469) (lf 15100813469)) (node (lf 5704818693) (lf 7379562422871689527354) (lf 5704818693) (lf 5704818693)) (node (lf 9150666052579048063176) (lf 7674755336560062316552) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342673) (lf 8781587035567761784900) (lf 3342673) (lf 3342673))) (node (node (lf 129205167038635) (lf 819749693805658152) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436383245) (lf 8486511185782886891584) (lf 5436383245) (lf 5436383245)) (node (lf 1657386792527724592) (lf 1044917586854330388) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 1026906483658555403) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 1053942375476805672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965257) (lf 1117002666804412488) (lf 7583965257) (lf 7583965257)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 1712265) (lf 100059182333976) (lf 1712265) (lf 1712265)) (node (lf 65425170161703) (lf 8855256905078282829868) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321755) (lf 8855491120846208843872) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 7231889376796291186720) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 128649974677528) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 8855274924974350483510) (lf 12819325111) (lf 12819325111)) (node (lf 128108474425509) (lf 828743704423596040) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309873) (lf 936849888971980842) (lf 3309873) (lf 3309873))) (node (node (lf 24741763391493) (lf 8633913981795782049820) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503777987) (lf 1053944574500307002) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690250) (lf 1044916486805815308) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 1116987273641295879) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1008911876090232872) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 8634112164368642523208) (lf 1728659) (lf 1728659)) (node (lf 958549) (lf 828755799991205910) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 94563637493784) (lf 12013723795) (lf 12013723795)) (node (lf 855785096552530086) (lf 8412580083304722071596) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332690034719) (lf 792710508083281932) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211543) (lf 1044942876427452448) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 1117018059967332376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624206496) (lf 9150485880549023481910) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400242012121219142) (lf 6493992579054663139336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277119) (lf 1044943977012838448) (lf 3277119) (lf 3277119))) (node (node (lf 56628540203047) (lf 8633977032190565351452) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 9150611983537613340730) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177963) (lf 7674539165976971395084) (lf 16175177963) (lf 16175177963)) (lf 3424615))) (node (node (node (lf 188423) (lf 126450682986507) (lf 188423) (lf 188423)) (node (lf 11215908654132681343016) (lf 125351037141032) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14161600663) (lf 1117015860944044116) (lf 14161600663) (lf 14161600663)) (node (lf 1007677) (lf 6125039693076896153626) (lf 1007677) (lf 1007677))) (node (node (lf 30238650343447) (lf 1080963973643681816) (lf 30238650343447) (lf 30238650343447)) (node (lf 32439015923739) (lf 1035922479140995116) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321437) (lf 101166210785318) (lf 15101321437) (lf 15101321437)) (node (lf 3473693) (lf 127555698196516) (lf 3473693) (lf 3473693))) (node (node (lf 35736342749209) (lf 1053928081825529884) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 8855446061760190873654) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166769830) (lf 855785093397463048) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3408201) (lf 127557308973136) (lf 3408201) (lf 3408201))) (node (node (lf 1333088032240467976) (lf 8634085118581622439964) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15705137346) (lf 1008911876090396736) (lf 15705137346) (lf 15705137346)) (node (lf 132507192090855) (lf 1044931879968833548) (lf 132507192090855) (lf 132507192090855)) (lf 3457393))) (node (node (node (lf 1946263557) (lf 1117024657037197319) (lf 1946263557) (lf 1946263557)) (node (lf 12282388643) (lf 1080989262411497512) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 8486529214475047567450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 1044931880908357658) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397651) (lf 1026926274868150296) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124061) (lf 8855464070661142249516) (lf 4094124061) (lf 4094124061)) (node (lf 15504023779) (lf 15570763899) (lf 15504023779) (lf 15504023779)) (node (lf 3424553) (lf 882806693175001126) (lf 3424553) (lf 3424553))) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 125357748953282) (lf 8412580091001303466042) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117024664621465800) (lf 1044957168468213768) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391829) (lf 8781560015069509140550) (lf 3391829) (lf 3391829))) (node (node (lf 128655344107691) (lf 94563637493800) (lf 128655344107691) (lf 128655344107691)) (node (lf 12249124504285802430476) (lf 8486529200181396406336) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 132507192074449) (lf 7231817312605183361044) (lf 132507192074449) (lf 132507192074449)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 125351036780555) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 900822184887795752) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353737) (lf 8634058121173113978952) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007699) (lf 6125039690877872898070) (lf 1007699) (lf 1007699))) (node (node (lf 936845490254872712) (lf 5637472280) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11437512784544503578646) (lf 837764094328520748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 8855473108646722584676) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 7453277327278972731424) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1026940568519524376) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221944865) (lf 8265006136212335362102) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307766132933) (lf 7305586267904576503816) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473719) (lf 8781541985277836836906) (lf 3473719) (lf 3473719))) (node (node (lf 11611185315) (lf 864776895999770652) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 8412697184591615311930) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 6493929530858903093260) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 1035930175722176523) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 1080969471201902632) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879364) (lf 9150639012831959007304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1053936877918584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 1576312102422429726) (lf 747685507328426016) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326231) (lf 7305658340891777351716) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489035404) (lf 1117021358502264856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5570601027) (lf 1035927976699134006) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643271) (lf 828753600028393480) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408193) (lf 1044946176036126768) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952352403462) (lf 1008892084881096732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 8855491099955487916090) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 7231844329804901122060) (lf 16175177901) (lf 16175177901)) (lf 3391851))) (node (node (node (lf 22541666164741) (lf 1035951066443415563) (lf 22541666164741) (lf 22541666164741)) (node (lf 132504104607917) (lf 1008926169741606952) (lf 132504104607917) (lf 132504104607917)) (node (lf 2040033) (lf 1117018059967332436) (lf 2040033) (lf 2040033)) (node (lf 14020074998952721350716) (lf 7305631313796454940698) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10256632915856606773254) (lf 102260219002904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178115550791936065562) (lf 8265123224305089069100) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305041) (lf 936839990213214246) (lf 15101305041) (lf 15101305041)) (node (lf 3211553) (lf 1044957170347261988) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777241) (lf 6862963500321660567580) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512387) (lf 8855464076158700388406) (lf 4899512387) (lf 4899512387)) (node (lf 128108608659657) (lf 936849886690279432) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391821) (lf 1044949475510583358) (lf 3391821) (lf 3391821))) (node (node (lf 58827831877675) (lf 8634103132980131954716) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436432453) (lf 1080969471202066496) (lf 5436432453) (lf 5436432453)) (node (lf 131957436268774) (lf 127555697999884) (lf 131957436268774) (lf 131957436268774)) (lf 3359091))) (node (node (node (lf 94568470126724) (lf 819740897712504856) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416606373) (lf 1080992560946429992) (lf 12416606373) (lf 12416606373)) (node (lf 122610379350171) (lf 8855473103149164445786) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7674755346455666966554) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1116998268757737496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658630518499585654812) (lf 9150620983040286703660) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 999900283486847014) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 8412535038512355262492) (lf 11208532131) (lf 11208532131)) (node (lf 125357547602052) (lf 9150449853951027707962) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 1044949476315889738) (lf 3539285) (lf 3539285))) (node (node (lf 26941055131685) (lf 1035922479140667432) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 8634112159970596012096) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 6125039689778361270292) (lf 132507057856689) (lf 132507057856689)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 1026922976333217832) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 8486511190180933402696) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 126450682626072) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 8486340038001930223660) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 9150666049822886068324) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 891813892027105312) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 1026943867054456856) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 8855301946572114755638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1062977070778040516) (lf 1044919785072312328) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440955) (lf 855785096081817648) (lf 3440955) (lf 3440955))) (node (node (lf 15369347237) (lf 8633941003393546321948) (lf 15369347237) (lf 15369347237)) (node (lf 1477224663142137864) (lf 8412724206189379584058) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 893035) (lf 7674521151578461880332) (lf 893035) (lf 893035)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 1035933474257109003) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 1008916274136809512) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 1035947767908483156) (lf 1827027) (lf 1827027)) (node (lf 25233924212) (lf 127555698081814) (lf 25233924212) (lf 25233924212))) (node (node (lf 46730922074117) (lf 864791188308672536) (lf 46730922074117) (lf 46730922074117)) (node (lf 136352328261814) (lf 8412616112101741101100) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827035) (lf 101165808181280) (lf 1827035) (lf 1827035)) (node (lf 3522841) (lf 1044928583044513828) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 837755296490520604) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 8265123229802647207990) (lf 6644359235) (lf 6644359235)) (node (lf 128108608413863) (lf 7674611221371986198536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 909834889216999492) (lf 3522881) (lf 3522881))) (node (node (lf 126456052375714) (lf 1080949679992766492) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560226109437932765320) (lf 8043681241621995257920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856929895) (lf 6494001588452941152268) (lf 62129856929895) (lf 62129856929895)) (lf 3539307))) (node (node (node (lf 9740205152082650513412) (lf 1053967664244621319) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1117012562409111592) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1080992560946430036) (lf 1794139) (lf 1794139)) (node (lf 1949918) (lf 7231862351899992031258) (lf 1949918) (lf 1949918))) (node (node (lf 13745439023113) (lf 1035930175722176536) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 8855419034664868462636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 855780694075883568) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7453250308979743342630) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884652056) (lf 8043555121041219354652) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5704851525) (lf 9150620988537844842550) (lf 5704851525) (lf 5704851525)) (node (lf 136905372803301) (lf 7453367386077380771848) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539277) (lf 7674755369545411149892) (lf 3539277) (lf 3539277))) (node (node (lf 90068884478223274941366282) (lf 9150620974244193681436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241738765) (lf 8634058116775067467840) (lf 6241738765) (lf 6241738765)) (node (lf 1657386792662171728) (lf 1044949472155140108) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3506547))) (node (node (node (lf 647215) (lf 85767544340504) (lf 647215) (lf 647215)) (node (lf 12349489316) (lf 7084369473998944649260) (lf 12349489316) (lf 12349489316)) (node (lf 122610245001371) (lf 9150666044325327929434) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 828752502127362080) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 1026930672914726936) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 7084387493895012302902) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 6493884492663606050824) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 1044942876830105638) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 8412616119798322495546) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288167125515646877738) (lf 6493920523659648335884) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473755)) (node (node (lf 24741897609229) (lf 837769590141796392) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150639008433912496192) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 7305631310497920057364) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 100059182202887) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 1008906378532012072) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 1035937872303784008) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 1044931880505704468) (lf 958547) (lf 958547))) (node (node (lf 1712269) (lf 1080949679992307736) (lf 1712269) (lf 1712269)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 8634112177562782056544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 7453232291282698944544) (lf 3260681) (lf 3260681))) (node (node (lf 119859250954395) (lf 119852807913496) (lf 119859250954395) (lf 119859250954395)) (node (lf 106115691405495) (lf 8412553067204515938358) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134604253569890156580) (lf 5682263782215928414216) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211569) (lf 828759099868315690) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 8264979100320919928860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 981886979388637242) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962027) (lf 7453151215494289850380) (lf 131407411962027) (lf 131407411962027)) (lf 3244383))) (node (node (node (lf 1089541) (lf 1035922479140667403) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 900825483422728232) (lf 3288719399) (lf 3288719399)) (node (lf 12470404363979179180050) (lf 8634103157169387765832) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 15168323762) (lf 828753600967917590) (lf 15168323762) (lf 15168323762))) (node (node (lf 12013707411) (lf 837764092583575576) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 864785692092792876) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160135155868) (lf 127552476635144) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227925) (lf 7453367399271520305184) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 1035953265466703896) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194036617376) (lf 8412616117599299239990) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455)) (node (lf 3195197) (lf 7305793455477668479024) (lf 3195197) (lf 3195197))) (node (node (lf 30239321546787) (lf 8265042150715703230492) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107132035271) (lf 8486529196882861523002) (lf 128107132035271) (lf 128107132035271)) (node (lf 893029) (lf 828747003226963980) (lf 893029) (lf 893029)) (lf 3539301))) (node (node (node (lf 13221666949) (lf 1035937872303685643) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 1117002666804314152) (lf 62125695672361) (lf 62125695672361)) (node (lf 1630359) (lf 1035951066443415636) (lf 1630359) (lf 1630359)) (node (lf 1007675) (lf 7674755344256643710998) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 1026920777309929496) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064422427) (lf 981879282807242796) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457348640) (lf 127554087247904) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326235) (lf 891813892295540772) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 1008892084880736284) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8412724203990356328502) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999238) (lf 7305703361494888349704) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260743) (lf 127556637884486) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 9150566931048665137180) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 8855337980866691924032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 1044928581433901068) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375473))) (node (node (node (lf 352267) (lf 1117018059967332363) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 50033349713947) (lf 8634085152666482901082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 1044926383350136858) (lf 3162371) (lf 3162371))) (node (node (lf 1261025489527668744) (lf 105558753935384) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816283967642) (lf 8855446056262632734764) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913024035) (lf 114361558278224) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 7305703377987562766374) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454621) (lf 8855211860285916020764) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778560517) (lf 864793388674187322) (lf 6778560517) (lf 6778560517)) (node (lf 1117024664621465828) (lf 1044946173351772168) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195219) (lf 1044957172494745668) (lf 3195219) (lf 3195219))) (node (node (lf 129205167022243) (lf 837764092583575592) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124504285802479684) (lf 8634085138372831739968) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 132507192107241) (lf 6051225691885624573972) (lf 132507192107241) (lf 132507192107241)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 1035913683047514123) (lf 548875) (lf 548875)) (node (lf 90673421238059478307602444) (lf 1080963973643681832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7584096337) (lf 8265123239698251857992) (lf 7584096337) (lf 7584096337)) (node (lf 974931) (lf 1044942875622146068) (lf 974931) (lf 974931))) (node (node (lf 1450145) (lf 102258474024984) (lf 1450145) (lf 1450145)) (node (lf 65424633159703) (lf 9150404810258172526636) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 9150639026026098540640) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 7305676353091263610912) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 131948912214040) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583414) (lf 9150422830154240180278) (lf 105565935583414) (lf 105565935583414)) (node (lf 130307497681093) (lf 1044916486537379848) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359031) (lf 127555698245674) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 8855274910680699322396) (lf 55528357437477) (lf 55528357437477)) (node (lf 126457260597442) (lf 1080966172667183162) (lf 126457260597442) (lf 126457260597442)) (node (lf 1071986469458690218) (lf 8781316788803793485836) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 1116987273641295883) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1026926274868150312) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 8855473093253559795784) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7453250300183650320406) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 981879282806915096) (lf 14161207443) (lf 14161207443)) (node (lf 855785096552530070) (lf 8486367059599694495788) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12913153249393756454942) (lf 127552745070604) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 1044943975939096608) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489084564) (lf 1053968763756265496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115221553312) (lf 981884780365381686) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400242012121219110) (lf 828752500516749320) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309887) (lf 8781541988576371720240) (lf 3309887) (lf 3309887))) (node (node (lf 88858040197222780681601030) (lf 8855337961075482624028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 8634112156672061128762) (lf 14027399365) (lf 14027399365)) (node (lf 15906726117) (lf 6051252709085342334988) (lf 15906726117) (lf 15906726117)) (lf 3457383))) (node (node (node (lf 319495) (lf 131948912214023) (lf 319495) (lf 319495)) (node (lf 11216124826914795126824) (lf 128649974677544) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14966907031) (lf 1035953265466703956) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 6493974574551758274586) (lf 893021) (lf 893021))) (node (node (lf 84022336846697872777953286) (lf 1116992771199516696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558541550665770) (lf 1053936877918912556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025212113) (lf 101166210834470) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490077) (lf 1071957877390688292) (lf 3490077) (lf 3490077))) (node (node (lf 53328528793625) (lf 1080949679992406044) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 9150593966940080570422) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 882806691161735176) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457353) (lf 1071971072872398928) (lf 3457353) (lf 3457353))) (node (node (lf 1333091880732508168) (lf 8855446047466539712540) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15705260235) (lf 1026926274868314176) (lf 15705260235) (lf 15705260235)) (node (lf 16175194347) (lf 882806691430170636) (lf 16175194347) (lf 16175194347)) (lf 3482023))) (node (node (node (lf 3020136461) (lf 1117024657037197323) (lf 3020136461) (lf 3020136461)) (node (lf 12282388627) (lf 1117018059967332392) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 8634103167064992415834) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 891813891624452122) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1035933474257109016) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575917) (lf 9150611975841031946284) (lf 4362575917) (lf 4362575917)) (node (lf 15772459235) (lf 936856482887630916) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 891813892429758502) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 819740899725983772) (lf 2617548835) (lf 2617548835)) (node (lf 109964384813188) (lf 8486367067296275890234) (lf 109964384813188) (lf 109964384813188)) (node (lf 1117024664621449416) (lf 1071984263790706696) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424597) (lf 1044949476047454278) (lf 3424597) (lf 3424597))) (node (node (lf 1053944578930204834) (lf 981879282806915112) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465227) (lf 8634103152771341254720) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 7305604288900155785236) (lf 132507192074417) (lf 132507192074417)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682626059) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 102260219002920) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948553) (lf 8855419050058031251528) (lf 16174948553) (lf 16174948553)) (node (lf 1007667) (lf 6493974572352735019030) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 119852807553048) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8043618180232095678508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794717) (lf 9150621013826612281444) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 1044931881311010848) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280084) (lf 1053962166686400536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702576) (lf 8412580088802280210486) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 130307766132901) (lf 1044917586049024008) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 7674755355251759988778) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 8265006121918684200988) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 8634058113476532584506) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 828744804203675660) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 900825483422728203) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 1116998268757737512) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509879316) (lf 9150666034429723279432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 882806692101259286) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 1080958476085461016) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 900814489111822380) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 792721503199559712) (lf 15101321435) (lf 15101321435)) (node (lf 3408153) (lf 7453232293481722200100) (lf 3408153) (lf 3408153))) (node (node (lf 2214846491) (lf 1117024657037197336) (lf 2214846491) (lf 2214846491)) (node (lf 6644342851) (lf 1053942375477051446) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643239) (lf 1044926382142177288) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440961) (lf 1044949474571059248) (lf 3440961) (lf 3440961))) (node (node (lf 127005875298467) (lf 1026906483659014172) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 9150639005135377612858) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 7305631306099873546252) (lf 15906676909) (lf 15906676909)) (lf 3441003))) (node (node (node (lf 40134926082057) (lf 1080987063388209159) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 1026940568519524392) (lf 16174686381) (lf 16174686381)) (node (lf 2040009) (lf 1053968763756265556) (lf 2040009) (lf 2040009)) (node (lf 1941725) (lf 7674566195271317061658) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 981886979388424216) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 8412697176895033917484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101304993) (lf 127554489901094) (lf 15101304993) (lf 15101304993)) (node (lf 3244321) (lf 1071984265669754916) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704818755) (lf 9150611981338590085174) (lf 5704818755) (lf 5704818755)) (node (lf 136905372803303) (lf 127555697967112) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440973) (lf 7453376426261984362564) (lf 3440973) (lf 3440973))) (node (node (lf 58827831894059) (lf 8855464061865049227292) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436432397) (lf 1116998268757901376) (lf 5436432397) (lf 5436432397)) (node (lf 1974385) (lf 1044942875085275148) (lf 1974385) (lf 1974385)) (lf 3391859))) (node (node (node (lf 253963) (lf 837755296490422296) (lf 253963) (lf 253963)) (node (lf 12416606357) (lf 1117021358502264872) (lf 12416606357) (lf 12416606357)) (node (lf 121510733373595) (lf 9150621008329054142554) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 1044949473094664218) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 109956800512024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8855491092258906521644) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 5903588682303826657288) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 127555698212902) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 8486322014807327686684) (lf 11476967587) (lf 11476967587)) (node (lf 125357748953220) (lf 900822185693216826) (lf 125357748953220) (lf 125357748953220)) (node (lf 109412288176133265261609034) (lf 6051198665889813790732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359067) (lf 1071984268622544976) (lf 3359067) (lf 3359067))) (node (node (lf 33538393350187) (lf 1053936877918584872) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 8855473088855513284672) (lf 5302214727) (lf 5302214727)) (node (lf 132506789224625) (lf 6493974571253223391252) (lf 132506789224625) (lf 132506789224625)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 864785690750451719) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 1035930175722176552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 8634085142770878251080) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 1044923084546768918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570224147) (lf 128649974317080) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 8633913990591875072044) (lf 105015777091751) (lf 105015777091751)) (node (lf 761885) (lf 8855491124144743727206) (lf 761885) (lf 761885)) (node (lf 3293455) (lf 909828290536620064) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 1035951066443415576) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187618913386528) (lf 9150449851752004452406) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1062977070778040484) (lf 6051252706886319079432) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473723) (lf 882806693846089776) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565637) (lf 8855301932278463594524) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 8486511182484352008250) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 1044917586317459468) (lf 7315742765) (lf 7315742765)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 109956800512007) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 1026930672914726952) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728711) (lf 1053962166686400596) (lf 1728711) (lf 1728711)) (node (lf 16712016057) (lf 1071957876451164182) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182728842672787832836) (lf 900819985864507416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 8486403088396713525292) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 882793496149786656) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 828759099465662500) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 864776894657396764) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8412697182392592056374) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 1044928581165465608) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567))) (node (node (lf 15436529831) (lf 1116978477548601372) (lf 15436529831) (lf 15436529831)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 828753600296828940) (lf 62129856929871) (lf 62129856929871)) (lf 3162479))) (node (node (node (lf 9740205152083657170950) (lf 1053967664244621323) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3959873587) (lf 1026943867054456872) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 1117021358502264916) (lf 51133398278171) (lf 51133398278171)) (node (lf 1949886) (lf 1044925283838492698) (lf 1949886) (lf 1949886))) (node (node (lf 18143619768329) (lf 1053944574500093976) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 9150566939844758159404) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 909823889604427824) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7674611237864660615206) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225564) (lf 8264916049926136627228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6778593349) (lf 8855491097756464660534) (lf 6778593349) (lf 6778593349)) (node (lf 132506789388489) (lf 7674728314962298044424) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178833) (lf 1044946177378304068) (lf 3178833) (lf 3178833))) (node (node (lf 90068884532267569981440010) (lf 8855491083462813499420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315480589) (lf 8855419045659984740416) (lf 7315480589) (lf 7315480589)) (node (lf 1657386792662171696) (lf 6124994653782087483412) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3252619))) (node (node (node (lf 9961593105864873558022) (lf 1008892084880637976) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12349489300) (lf 7379517379178834346028) (lf 12349489300) (lf 12349489300)) (node (lf 120410684874907) (lf 8486529217773582450784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7305649331493499338784) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 1035937872303685656) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 7379535399074901999670) (lf 34638576148527) (lf 34638576148527)) (node (lf 8634112179769926238370) (lf 7231754255613330292744) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391789) (lf 1044943976341749798) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 7084387479601361141788) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8486403096093294919738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245323) (lf 828743704692031500) (lf 131407546245323) (lf 131407546245323)) (lf 3490139)) (node (node (lf 33538124898317) (lf 864791188308672552) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 9150666030031676768320) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367650955440) (lf 7674566191972782178324) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 100059182202891) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 1026920777309929512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 1053952271081701448) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 936849887495585812) (lf 958515) (lf 958515))) (node (node (lf 1319049) (lf 1116978477548142616) (lf 1319049) (lf 1319049)) (node (lf 34638307680295) (lf 8486322023603420708908) (lf 34638307680295) (lf 34638307680295)) (node (lf 999919527894007962) (lf 8855473106447699329120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 1044926383752790048) (lf 3293449) (lf 3293449))) (node (node (lf 981886983818403986) (lf 123151745450008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575611) (lf 8486340043499488362550) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076771388835266596) (lf 5903624711100845686792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 1044931881982099498) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 8412553052910864777244) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1008908577555513402) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411765419) (lf 7674512144379207122956) (lf 131407411765419) (lf 131407411765419)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1053936877918584839) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 105558753935400) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 8855464086054305038408) (lf 1794259) (lf 1794259)) (node (lf 991349) (lf 1044926383081701398) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 864785690750451736) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 8043645201829859950636) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 666609718516678668) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7674728328156437577760) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682645) (lf 1053967664244621336) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624272048) (lf 8633977046484216512566) (lf 106115624272048) (lf 106115624272048)) (node (lf 65428391780423) (lf 1044923083607244808) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162431) (lf 7453367408067613327408) (lf 3162431) (lf 3162431))) (node (node (lf 30239724216359) (lf 8412616103305648078876) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 8634103149472806371386) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 7231817308207136849932) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 123151745449991) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 119852807913512) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967005383) (lf 1053965465221333076) (lf 14967005383) (lf 14967005383)) (node (lf 1007725) (lf 1044949472826228758) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 1035927976698888216) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 1008900880974118956) (lf 34638576115739) (lf 34638576115739)) (node (lf 12986944728738600452128) (lf 792723702222815268) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391773) (lf 909828290805055524) (lf 3391773) (lf 3391773))) (node (node (lf 6375858207) (lf 1026906483658653724) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 8486511180285328752694) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999206) (lf 7674638242969750470664) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293511) (lf 936859785516154954) (lf 3293511) (lf 3293511))) (node (node (lf 26940786647049) (lf 8412724189696705167388) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 9150485886046581620800) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143398363182) (lf 7305703363693911605260) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3408241))) (node (node (node (lf 614411) (lf 1053968763756265483) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 1035953265466703912) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961290) (lf 8855446081551400173658) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 6494019610548032061466) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 981890277923356696) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 9150593961442522431532) (lf 4362575931) (lf 4362575931)) (node (lf 7181459523) (lf 114361558327376) (lf 7181459523) (lf 7181459523)) (node (lf 3375401) (lf 1044931881713664038) (lf 3375401) (lf 3375401))) (node (node (lf 15101075617) (lf 9150359765465805717532) (lf 15101075617) (lf 15101075617)) (node (lf 125907571876035) (lf 8043645209526441345082) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080992019110461640) (lf 1044949471886704648) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342675) (lf 1071984267817238596) (lf 3342675) (lf 3342675))) (node (node (lf 102266125508770) (lf 864785690750451752) (lf 102266125508770) (lf 102266125508770)) (node (lf 12249124504285802479628) (lf 8855446067257749012544) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507192107217) (lf 6125012668180596998164) (lf 132507192107217) (lf 132507192107217)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 100059182333963) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1116992771199516712) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 8412697192288196706376) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 1712289) (lf 105557411561496) (lf 1712289) (lf 1712289)) (node (lf 11437260579116744491030) (lf 7084387488397454164012) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761947) (lf 9150666047623862812768) (lf 761947) (lf 761947)) (node (lf 3244301) (lf 828759099197227040) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 136347495596056) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 864791189650931766) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 6493929528659879837704) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408183) (lf 7453340383171314171946) (lf 3408183) (lf 3408183))) (node (node (lf 55528088969221) (lf 9150422815860589019164) (lf 55528088969221) (lf 55528088969221)) (node (lf 1646665) (lf 1116994970223018042) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 6051207673089068548108) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 1026922976333217799) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1035933474257109032) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 828759098526138390) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1008900880973791256) (lf 12013756563) (lf 12013756563)) (node (lf 828762948696850582) (lf 8633941012189639344172) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12913153249393756454942) (lf 909811794976522266) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 1044949473497317408) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084556) (lf 1117019159478976536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 1008906378532257846) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 1044925282630533128) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3350935) (lf 7674755358550294872112) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 9150485866255372320796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8855473085556978401338) (lf 15638012101) (lf 15638012101)) (node (lf 15906726061) (lf 6125039685380314759180) (lf 15906726061) (lf 15906726061)) (lf 3539303))) (node (node (node (lf 581639) (lf 131948912214027) (lf 581639) (lf 581639)) (node (lf 11216124835161333678120) (lf 131948912214056) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122059885166742) (lf 1053967664244621396) (lf 122059885166742) (lf 122059885166742)) (node (lf 892989) (lf 828750302701420570) (lf 892989) (lf 892989))) (node (node (lf 10256524826167014998022) (lf 864793387331960856) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124558541550665754) (lf 1080958476085788716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321425) (lf 882796794684669990) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 1044942876695887908) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293663) (lf 1116978477548240924) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 8486529194683838267446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 891813890416492552) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490121) (lf 1044942878440718398) (lf 3490121) (lf 3490121))) (node (node (lf 1333091880732491784) (lf 9150593952646429409308) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 128657491845314) (lf 1035933474257272896) (lf 128657491845314) (lf 128657491845314)) (node (lf 16175194343) (lf 909828289194442764) (lf 16175194343) (lf 16175194343)) (lf 3506545))) (node (node (node (lf 9887652997285959254020) (lf 85764591550488) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550824099) (lf 1080990361923141672) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350227) (lf 8855464095949909688410) (lf 122610379350227) (lf 122610379350227)) (node (lf 3318163) (lf 936849887898239002) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 1053947873035026456) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575901) (lf 8634112148975479734316) (lf 4362575901) (lf 4362575901)) (node (lf 15369789635) (lf 127556905771082) (lf 15369789635) (lf 15369789635)) (node (lf 3522857) (lf 909828290939273254) (lf 3522857) (lf 3522857))) (node (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 8633941019886220738618) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 5534689831825006821388) (lf 1925227) (lf 1925227)) (node (lf 3473749) (lf 8781587036667273412678) (lf 3473749) (lf 3473749))) (node (node (lf 128655344099490) (lf 1008900880973791272) (lf 128655344099490) (lf 128655344099490)) (node (lf 5436465223) (lf 8855464081656258527296) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 7674539170375017906196) (lf 132507191877809) (lf 132507191877809)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 136347495235591) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 981886979388424232) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079633) (lf 9150566955237920948296) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 123151745089560) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 8264979109117012951084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321693) (lf 8855491123045232099428) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 855785095008075808) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280076) (lf 1080983764853276696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047702560) (lf 8486367065097252634678) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 128108474179749) (lf 5903651732698609958920) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 1044946175633473578) (lf 3359035) (lf 3359035))) (node (node (lf 15369281699) (lf 8412580074508629049372) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 8855419042361449857082) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194667) (lf 7231799293808627335180) (lf 7584194667) (lf 7584194667)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1026926274868150279) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 109956800512040) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1008926169741606996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 891813891356016662) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46730922074131) (lf 1116987273641295896) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184567) (lf 8043681230626878980140) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321435) (lf 792721503602212896) (lf 15101321435) (lf 15101321435)) (node (lf 3424537) (lf 1044926384021225508) (lf 3424537) (lf 3424537))) (node (node (lf 2214846487) (lf 774704900767809564) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1080963973643927606) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 6494019600652427411464) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473729) (lf 936853188446388286) (lf 3473729) (lf 3473729))) (node (node (lf 12215181474) (lf 1035913683047972892) (lf 12215181474) (lf 12215181474)) (node (lf 14027399305) (lf 9150666026733141884986) (lf 14027399305) (lf 14027399305)) (node (lf 1080994218402152620) (lf 7674566187574735667212) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3457387))) (node (node (node (lf 9740061028098481635332) (lf 1080987063388209163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817457) (lf 1053962166686400552) (lf 16174817457) (lf 16174817457)) (node (lf 16711950537) (lf 1080990361923141716) (lf 16711950537) (lf 16711950537)) (node (lf 1933532) (lf 8191075029336124031002) (lf 1933532) (lf 1933532))) (node (node (lf 12215050386) (lf 1008908577555300376) (lf 12215050386) (lf 12215050386)) (node (lf 105015911276715) (lf 8486484153190006341676) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101206689) (lf 101166881873968) (lf 15101206689) (lf 15101206689)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293657) (lf 7379472334386467536924) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778560579) (lf 8634112154473037873206) (lf 6778560579) (lf 6778560579)) (node (lf 132506789404873) (lf 1071957875511640072) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 7674737355146901635140) (lf 3457357) (lf 3457357))) (node (node (lf 58827831861283) (lf 9150611967044938924060) (lf 58827831861283) (lf 58827831861283)) (node (lf 7315480645) (lf 8265123235300205346880) (lf 7315480645) (lf 7315480645)) (node (lf 62129856716849) (lf 7674737324360576057356) (lf 62129856716849) (lf 62129856716849)) (lf 3424627))) (node (node (node (lf 385055) (lf 864776894657298456) (lf 385055) (lf 385055)) (node (lf 12013838485) (lf 1117024657037197352) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066955) (lf 8855491117547673960538) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 6125057710773940551712) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 981894675969933336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 9150638997438796218412) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 6051162634893771505672) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 1071957877524906022) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 8633895967397272535068) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8043681238323460374586) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609002) (lf 6124985642184786214924) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391835)) (node (node (lf 26941055131661) (lf 1080958476085461032) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919587536) (lf 828750302298767380) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 1053944574500093992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 8855446071655795523656) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 131948911853592) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 8855274919476792344620) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 9150639029324633423974) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 936849888300892192) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682651) (lf 1053965465221333016) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 900819986669961270) (lf 106115691389105) (lf 106115691389105)) (node (lf 1044961022799544484) (lf 6125039683181291503624) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 891813893100847152) (lf 3506491) (lf 3506491))) (node (node (lf 15369281669) (lf 9150449837458353291292) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 8634085135074296856634) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 6051225687487578062860) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 109956800512011) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688745) (lf 1035937872303685672) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728663) (lf 1080983764853276756) (lf 1728663) (lf 1728663)) (node (lf 16712007864) (lf 7453367393773962166294) (lf 16712007864) (lf 16712007864))) (node (node (lf 10182981046451145187332) (lf 100061195714584) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638710399019) (lf 8633977040986658373676) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332689952801) (lf 936836691275677728) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 7010555471708161441828) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 900805692213231644) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8634058111277509328950) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 8781415865796572561416) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 127556503666756) (lf 3162439) (lf 3162439))) (node (node (lf 126456052375714) (lf 8265123215508996046876) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107553867) (lf 8412616123096857378880) (lf 6107553867) (lf 6107553867)) (node (lf 62129856929839) (lf 7453232280287582666764) (lf 62129856929839) (lf 62129856929839)) (lf 3285391))) (node (node (node (lf 13422895236) (lf 1080989262411497479) (lf 13422895236) (lf 13422895236)) (node (lf 3691405347) (lf 1035951066443415592) (lf 3691405347) (lf 3691405347)) (node (lf 51133398212635) (lf 1117024657037197396) (lf 51133398212635) (lf 51133398212635)) (node (lf 1818814) (lf 6272640667264605274138) (lf 1818814) (lf 1818814))) (node (node (lf 18143619751945) (lf 1080966172666970136) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 8412724198492798189612) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 936845487368699952) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 1044928583178731558) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225560) (lf 8412490002516081475612) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 55531042054213) (lf 9150639002936354357302) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 1044942874816839688) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244369) (lf 8191291225207982391364) (lf 3244369) (lf 3244369))) (node (node (lf 102815948431523) (lf 9150638988642703196188) (lf 102815948431523) (lf 102815948431523)) (node (lf 6241787973) (lf 9150566950839874437184) (lf 6241787973) (lf 6241787973)) (node (lf 13577312605488510795824) (lf 6493929535256949604372) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375481))) (node (node (node (lf 1155209) (lf 1026906483658555416) (lf 1155209) (lf 1155209)) (node (lf 101167016476820) (lf 819749695819005996) (lf 101167016476820) (lf 101167016476820)) (node (lf 999920078253867210) (lf 8634103170363527299168) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 1044925284241145888) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 1053952271081603096) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 837769591886659638) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1044946175365038118) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 7379535384781250838556) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 8633977048683239768122) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407546245291) (lf 7010429357724455305228) (lf 131407546245291) (lf 131407546245291)) (lf 3539291)) (node (node (lf 33538393350181) (lf 900819985864507432) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 981894675970031688) (lf 7449862223) (lf 7449862223)) (node (lf 1085497268139327664) (lf 1044923084412551188) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p43844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c3ac474f8f2e1d3a366c7970d991ec63e687b68f5b1f343d647578f9a1d5a3a6c7cd0e991e863e687a08e4b1ffc39247a78ffe1ec2397c7ff0f4d109639784248f7f1cbc3e1478b8e5e1e2a3b1c72f0ec51e263c487c08f0f1efc3c346d78f7e1b5a391c7ef0e4519c63f786708cd31fbc33446db8fde1b6a329c7fd0ca51fc63fd86528fb71fcc32947d98fe2194a3e9c7f90ca51d9e3fb86528c3b1f6c30e47658fb21872392c7d30c3910963b384248e471d9421242f38e460bca338c72505e5005633880148cd719ac00a46698cd20052332c665002941d60249074a14b173418381eea033013480c503b8136012c81d5075a0ea015a851c4f900451bfe3e686fea08f089c188824a8de7411c379506f827e0134144906ea14308040c8509f884e121a84ec5af0439426e2e686608e5b1e2439646bd8fda1af284cc061040200c40375097812e036406650958752151282dc17303411a6e82d81dc88bf119422f8fa680fb1a6c03e46a78f7e1a9a849c31102b1424639f867ea11f0124033866f210d42363e8873d0e760c7280cc22b20311d463a087ef0ea1422e14486b0a10f0fb40248337210d42260249087872a0df234cc07d0d321a0c02d469f8d3e01f2842c04901ba033a7dac4bf1f691a5634a807ca037406c0d747d58fea1f5430e5083867a0db2840c049038600ac02b507f8d061c1a825c0dd038a089435850278622093a371c4bf08211ac602486b10f121b8c0d6800f000a409a358c0490d0e1ac4825472b8f7e1caa816c07d205a057a83ec6ad0d8140ce00a807d206619a237cc7890df141ee050905ca0f30ebc1b647498e5e1d2234bc69700f940d6164807d206a03ca7dac07d08223ed434a46a38052012408680590d4602f283bd065063941d682c8158a07b05cc81e5073809201bc02c90718d061a3a837c09b0199076616481d8a0db0f0c635506b80ca0762834c1c90dda1f9a833c2ed04860c7238cc7f50e311a4e37c87890d2541963f18734a0c7061c14046378c6e418632987e10fea1fca376c7cd0dd918e6313841d091a18e233cc6790ee11dde3fa87768e63092418a47178e2e1ffc39847e38fca1f8a34ec69d00f91dae3fa876aa0bf0c5433ec67d0e2d1a8e35187ef0d01417614f80d6a0b701f481986f28de31fb43784fcb80723f2a36fc7dd0dbd416636a86838fba1a0a827c04d038a413a82bc0dd02b14116025807d208a034a82ac7ff0e2d413e01480568d1b1fbc3465015a02a09327d3c61d0ca63e9c3e9501f8c3a407c3cd50418fde1bca36ec165065919ce026904e8cdf1d2403e86730d3d199e36e86e30cce19bc33f87472081414e34c807ca083410402d505180fa0df434c87438fba1d0a827c171035d413619b8382a097015c00180cca09301bc125868d208f1fbc3825043a08601f2356c7dd0d59411635687dd0d31410e34d8fc301991c2e337870aa083001c1be46a98fda1aa2815c04b205540fe025802b01ba404e02b807d202619fa81ec29d036d1b0e3df86c2a047408c36e503b827a033281cc7ed0db91afe3f786bea06f05d40f7473f8fda1cfa81ac6bf20671fbc34b50318da2056a817c15900fa40b680986d0a057026c336c07d0d3219b435680cea053028406b46af8d5e1efc3705027819a015c812c6a920471fb433f502182b202f436987ef0d45407e3ff87d2a03b19bc37147b38fea1eca80dc6e300fa19bc34e501982e206b280bc0a90211405603e870320271fb434a501182e606da807c17303711f2e2ee86778cee1f2a806c3950a551c562e7865c8cf719ec38a500b82fa05fc312500983460a4231cc4350ee218e433cc6790fd1401e24b815309891cc63988316a00b18b431a500381da04527f2cfe50e2d19d63f186750e6a0c527f7c26104f9131e32984c71fde1fca800c7950cf21ce418b4fff9f72008a33ec67d0e613ff60d48e809ff709245754ff982ea00fc0d04ff7862e0a4c7fac7310e1b1ffc3864ff389863fc63b58fef8fea1e3a7f6c38b069d3fae0d482908faf1f5c30e46c98d921db63f2876c8d7319e435c4fe98efa1e5c38f4fe78ed21dd63ff87749fcb1ffc3ef4fe3894604ba171c2e105c609bc0f44fe18c4a3f7e00e801f09f93f760c181e89fb718d42618fd98fc61f943c84fd7802e007c1b64fd582ee05d41724fd385ca3f460ba81e89f9f0c1c1704fcd889a111c0594fcb8772017a7e4c34507913f1e1a283d08e4f1fb43934fc58e8a3f0e3df86ae9f830e3429986249f7f098c13d4fbd8c5214247ddc6530f3e1f943fb4fb982ee05e431247818fda1e027dbc0a101893ed63f6875c873b0e747d9c33d07193ec6214842b0c463eb413d4faf8ca60c543f987f50e653eb60cf819700453eae24786430786166c7d4c4670ca61dd47d3c7ff0fe13e962bf81ea9f4705ec0f34fa18c86166c1e185789f3f189c31b85031f3b1f843cec7f50f393e6e321848f0b523e661038f978ca61bfc3e687f89f2b190c24783c308d93e4e24584689f2302c40814f8f8c3e06dc2a4463b8c4e18ea7c6c6270c5e18e27c5cf8b05ce0bbc4c64f8b933a0bac5b84f8997a60bb45674f8785de0bc45584f85933a0bb44b24f838b3a29ca7c0c5a3048e178a7bfc64504ba0bdc17382cc9efb05ec0df4f7b8b4212541f24f79848e168c1034f778352072231ac6270c69) (q (ReplayFast.packedGroup 6 0x1ee43ac877d0c0e2116428877fa232212a303c06700c21284425880d05de0bc489283e707d220ec4128869080210241b08253108a17fa16accaf0c0e219c3ad806300ce01942bc857b226616e426d861910b2196c32e84a705ea32c4428846b0efe1c8416a8833060e20ec17682ef104a20340cd826322860a0428e852110d2030c2ae90e49963018c0338065094211bc2398471101a189473482eb05ae20ca657c60710ce1904031806700ca451489b91310ca61fc43ec86cf0efa1e9c2bc857b0b72185c32e846d195e214441d84a1196145163ad8656a283194c3048634a24713b428e4cb1a2462032303c75b0c0e195a657c06300ca0bd4168830710651b2e16888328c0f1d6c031806700c2181c40684a12286212c4288869223217343bd875707ce0fa4200840906c232ba303c6071076448c36587570eb6019c030884b224a0f9c1f48869080210241b085cd195f17dc422c8450aba2162303c06300ce181c41983070cbe197425385cd10d2450c406913f228221442398471196232bc7c29124a283018c033914108d5450e03180670942212c4289119228344943ab877aa27f0bc4412913d83c644ee13182de8c0f1d6c031806700c2181c17482eb104a2034250884b10a244643bd8757224a0f9c43484010b9a44e612985fa8c0f19140318065226e0b4416982f50c0e19743e985cd0eae449443451378e42194c898c62b10951d6e03380610b2a12543ad8869223a16c43dc88590eb20fa41b0884a8eb712542ca91310eb64496033806122491d6e2ca806700ca1d5c3ad88590b6a16b441288670c8215e42bd85b90c0619743e982e905da20cc183883a8eb71d6c380859500c2019489988670b5e209489591358b5e209417482ed106620ec13183070cba15fc16f513380ce019488d5131892a165403380610f721d64892512f860e44b62e9865ca257082c0c68814a25318d4893c7e30f69449620683e6a247018c03082ef02aa045a890c779223f1f8c31a511d80ce01942d885ab10b2219c88dc4df0af5446620e846ca22f01343a38743203a414c00581aea22b019c1fc86948ecb14b43d687648da70564369806ea2270b24181511186fa424402d4fc580961fbc7e280d28fcb00bc025910f0fca1aa4345510f822601ba17fc22706220bfa886c4f30b151cb611383110d3a1cb417f510b894604ca884d09100b1441e213847ea20b02a4080510388f23e42880c047034200841b950ff815e098c08050fd862204e483a50fb82860a2406650f98a2e0ebc1b750f7884e127c25a847ea1eb028c08d81008d2708ac0b88692a18716b486150f382020414058847ea1e3110c32f50ef876a1ff2851c4fb214543b629e8624a1d713f431250e986920d1c31250e78e920dea81ac065045a40d234dc065045a0b2434d50e586860db2871c7b70ef2119a870c16d2102408c0d650df84c209ea86ec3a10719436e1f88694a1b312e432f50d79fea0c5286ac4ed0a35434e18f829f061943462d585cd0b1d433e164813f01e5433606280a504f5432e198837a8da71a3436950c986860dc2863c027021e41d2862c2a50c49430e2768590a0b341640ad50c18762017a85fc6f50d5a033a85ec7750f1a130a85dc3b300bd42e60229082a16f145c84250b584e618922f8c5f10cad42ce01e8072a15f1a5434f867f0e9242ba858cfb9034142be02d90ad800e0dea818c695206142ae067907d01e942a613182e4a14f0b2c7d35097865a0c32839d07301ad406e14f901aa11f0cc41be50898e76194a842c33d07420dc2839c0ab04f941363ba8466a0970af4187830ca09301bc34786a501791a4e037869303b540fe329873b062d0d0e1a183410c4940ee0a08694a04b015c812903aa04f18f415d501ba0ba02ac172830c9f2712e432d4f878fe21e5426147fb844a070401882010ff53e163ac87f09ef70d6c2194f798dc23f0c06947ff81ba40ea3fec63d0ad51fee03090488ff3013480d47f787ea423a333c04f0ccd1fd609b903e83b301940ec46e387e21b8a3f9c227204d1fbe1fb904c8d47026435147ed80c241ca3f2c137212d1f7609b90848fb704dc82547d787de422202dc04900b5015e024805680b3012402c405d809201722bcc6410af115ee320857a8aef19042bb45758c8215d2235c64308d5119e32184668a0b18a428245078c52141a079c06301e506b602681ac83b701940ed40f580c603d207bc06301ed0dfe027837e86fb013c1be406f80c201ba1bdc04f06f50e0e02783828703013c1c041b1809a06c20d9c04d036506be02681ae81a7012c06940cf8096033a068c04b01a1033602580cc8f9b10347bd44398c5610e221bc62b086d10d6315843483bb01940ee43c580ce0f12166c645059911b6321846c88d3190c23447c38c863e4a16ac64505a90b4e32282d285a3191416842cf8c8a0b3a219c62b08651f067c38f848f7b0bb47bc45098c521422280c6290a01140e31485028f6f1f943eb47ab8fca1eaa388c7e50e211bae3f286ea8d6f1f9435b479f8fca1e7a3cbc7f50fb51d4e3fa87528dfb1fd437e46c78fea1b1a335c7dd0cd51a963ee86a48d2b1fb434a46658fda199239ec7ed0f791cee39e873a8e431cf439047018e7a1c02377c73d0ddd1b3e39e86ce8d771cf435d47958f2e1e523bec7970ef91dc63cb87708eb3) (ReplayFast.packedGroup 6 0x490e2a9851aa48318c42708fa6a47f1474310827aa47b063428451ff8b3647fa91dc4550acd390620585da9b3713743148fa69b2f39046cd83d31b2d39061ea83d91c81431e09a90c6a4730cdc8195237881a3e1a91ac35b239d48ce8c284c4a4330ba490c5231894e48be2dc8660a45b0d84280461d8c3a48ae3b88432a453126431b52278b62195a912c3610865488e3f08f8ca4431e5c90fc7e10c75487627985d10b25486e2dc82f50cb937a66fb8de9021e35f290cc6452419485e3e385dd242b16e432e51e98b6a47a2909c655043948466f8810f1ae90f061df83c120651b3e32986cf0231483e317920d8c4e18da905c4c52413129c32f52078c5e18e2902c3c30ae9480e30684349e1f0bd486c4e2d83a60f0c7168f0ea403107421a4e2d9c5a0a2476d51ff89be074c1e1857aa3fb19540974e5f83a6397a8fdc02700ad47e62538468a3ef14c431251f58fa619dc2ed51f38b5e195a8f8c7b10e391f2e3e587d2a3df1f4c8f6c7a10a0147ae3d88576a3d3066c10f44cd899a15da8dfc64505d246fa8f3c7d30cee177a8ecc62f04ba47628f2c6210501478e26f8502a3c319148df51df862a1cd48eec7e30c75476e38c870ea3b30a4c31a91d78cf61faa332c1710cc9475621a87710fd23e328e9c679086936ae089810d1b55474633b87d2907720ec3b351cfa29e10ca8e6c5cd0bf5472e31386350fc247263ce87970c22140a8e3c4270976121a8e2c66f06f5470e0bd81b8a383292c1ae8a36a37f16740e991bd8fb2415416651bb8302060c31251b98c4a060c172475180ca088c34e43c587ea0cdc1c1875107890d061a083730aa60db286ec33d21b946de2948380a36b019c1fb8694a36708c40a39052a363070c0b68190a35f0b6c08051ad841e46ae0ba81e6a353007c06251a78b3e45aa8d2c4df1f3d468e28491a19f3a18d28cfc2ed062d46762138858a337137c2835199808e43228cbc3d507a636028cac62720c33e341769060a3270bb41238faea32317748c7c6770fcd463626e84e116a14426884837aa3170f242c94297811e02046c3428f851e183c14b434988820d2432d853d07194626190828504c60c32079c09901b603ca8c3c543037d41c6838806ea30b1e543f85183815e0b6425d8108a30302bc084507d8e660c5a336c04b0cd903ce09e80f320fa033a8bfc047004545f627a86248de7088c12586f320d545ee111816f03e6076a8bcc5d7049d45de16d830ca2eb0b6c0f3517388a20db28b8c329024e195a8b7c98105de2d928b6c7a122d7137428151698e5e1e6a8b3c55b0c7d45962138480a2c7028c0805161856a0ab28afc2b90659457626d858aa2b716ac32b5159868a0e328abc79f0f690dd62d885fe86d70dac00d8374a2ab1f4c33b85e2a2a70cfc1b651238ab6448a8a8c6210a41453e3b887f0a267166489950a981fa42a28a6c76b0f3a140430b8432a297066c14051498aba146a8a3c263050145162ce91438fb21e9c2bc513f85de1e5a89bc7d30f6215ea89ac61f0a3a146c023834106d944c6130827ea257078c1724e698eda1c6a658c4ed0b1521a6250885890cf1e3c261485981fa1202429cfd90c6921463b887e90c69212e3bc883b8eda10d2419c7e10c6920963068634902b055c264480d881a16841f346cb89e213bc01144cd8f4e1f6216ac60b0c69045e40686cb022e1dec37f806100ca165416a88670b5a16bc42c912b10490b5608b877b0f62165416a8853099a214425b806700ca15e42dc865a8d970b5442984cd10a212dc08b877b0f62203465888690cb644d42dc86cb10cd203616a8853099a21443bfc49f0cad133626682d51f26214a266c4cd10d2190c08b877b0f621dd416a88530b721b2c43385a1091e1dfc251880d109618ac3ec82ef05d620ec4198307227d1dfe08b877b0f62133443485b90d96219c3bf91350cad1dfe26688690b42195c3bf85af10491dfe08b877b0dfe01840328209048a2052365c06700ca165c2bc44cd822e1dec3d8877f1cd21b2c16a8853022e1dec3d88cb10dfe018403284a3099a20342fd823704ae20ec1778255104a16a41044e69822e1dec3d8865b0eff01942dc85cd1f42219a365c1171cd21dea08bc2d510a6018c25c877f022e106c32d85cd10ce1b2c7ca88508d971dfc16a88530972045c32d85cd0d96019c0308065085a44c41e58482a26310bc32f847d0eb6040420b82db09b202046e141178efe0b5442984b90d96045c3ad880ca233123488c475b82c6105c26c411785aa214c36584b90efe1d6c08b82d510a61b2c32b5125a0ca0c5a3adc77f05aa214c25c86cb0ca2195c3ad85b310a2209424082e905e220cc07e880ca23b1f8c7c6411780c6019c030859519621eec3dc849d0d9e1d641f381170802052426c4e698f62195c658c59522391dfe3bf849910951dfe16a88530d961d6c42890f705aa214c25b88090efe196a422c5ad0cad20262e9865a8eff15f432b475b80c6019c3bf46cb80c6019c244849f10890b5616a864d228a1b2c38f877d0eb6203432780610d9a018c404475b80c6019c25088448d9732c442c82d50c9e1d6c03180650b42166c2d4886910ce209427685cd0cba163417a81e30d95202608b8153101132c62d282d4995f078c2c642d58eb60b54303c4890cad0b563ad8657195e1d6c031806705aa))) (q (ReplayFast.packedGroup 6 0x134c32b530185121f6a82cc0dd20b2015a97fc4a308b14bf6275851aa5f71f9c31d52f989a617c297bc1d31efd4bd633c863aa5e7188c22752f1838a0894977c6950cda19fc0018056a5db05c43fc4673845619ca870c1c321c11c1636d8704a5d71b7c0d752e987aa356a680cd011ac54a8e07e92a29a030f646805201891a48027afce9f072a3a6a754cf5f09ae3aa2973c5b30cad4b960e18ec8a5c718d4970c7250fbd4b7e3a287431f86414c00480cea5bb137c2cc8502a5b713ac28e52bda57a34d296cc56d0ad613ac29052d789ba1402845c231211540ae32c8f4e9ca738d406e8e989b530e4c79e4d179a2e394c0888db49a2f044c0868da89a0f18ec26f859924f1341635480cc99eb04f48154cf399e6341c678810f1a0933ce6798cf50222345a679c113021a33ca96ac5ab07954b4e79c8d4ea5a3124c26252cf9fe210e2888c013000a444291ec5a7247945b62d3818d22d94b36129832ca597032c06490329e730e541cb8f38a59319fc39f837aa58f0f8c6de52c5856e18fa961c2b90c7d4b062da86568357420433f81ab0d293ace75981c71dc94afe83f824c9c2f03646884de19c2e037406f8de09c2f37dc06d8e169ef33de40d952bd8382352295dc4a101fa04b26f1c0dd01be378a94cd2991a4d4ae6183832aa56f128432b4ebd838a070c75e52b580260e0a959c62b237d4ac62da819b255f454413d52ad8b6a148a955c4eb0a91219e9328866a5531a143a2839506f6001c02c42ff82720bfa953c2250ff1199e33381ae9fef04f409f8ff6a54b3fd418b52a384d20b82950c4a102654a7e0b6929d846606ba860c03b21814a6e29d900ea5333a540e28e86a52f0cfc1e452958452414a23cc47902114a4e80581b6a523118c07b528f827a026c069528d8096051434e528786420b7a941c429069a189293dc47b1f9148d60228372a157050c0694c73827a026c08680d921552d060ab89c3a24a18ea38ec62d0c5e189c86c8f9309721c744e18c7316822ebc5858b8d0ba22ecc2288b8124f6183430484990b3648d293dcb7105da3e2c54f816300e209847f18427251a43da5a0c6270c5e18b486c8f930e3a12e44e18c7306162d649498b1b166e11442e88b2924f60bb41778a8b12f201c48ce8163026604bc5a084d90cae45dc04885b5079a08641b5835b078609e479d527ba1b23e4c317830b0c5a189c38e84b9138631cc9418979233a4a1c93d52838c4e18bc31690d906162cdc24d927aa4fb10d43b68734a4f73e4c94985b90c12182c2cd92830fb21e9c93e4c738b721224251849f18e60c2c949897916362d04177928298e716e45d78b971f1617449418bb2938749ac1838b0a8e3b18bc86c871d05ce270c328864f0c5a1834305927b0f6a1db42288f7b16520c245e249c3966e0c245e9471d857a12e4316928f13861c7483e89d88e3b436431689c3251e31cc38e82f50c1e1834304862701da0b3c38d871f0e421db43be865308da4a5462b49c3a1b23e4c4e1928f0e3a0af417a860f0c1a182431385d118ee4a444ee80ed059e1c6c38f87210eda1df4329846d0c1a316c94ac3d708654a4625c907d8946058c94884d893874a3c38e8f930b72189c94a84a3138641f294ac4b91f264a3c313871d057a16e483e929509b2058c4e152959f26189c2dc907d13864a460b180851fc541f69418c3e9fc704bc88580a30211270e3138f930b724a4486c82f50c5a18bc307860d138602e483e84351cd23f8a948d283122d41f6313929102a241f24e1d28313854a46304859b0f2d4a3e38e82bd21b20bd425c860f0c12189c24f916501ce0b3c39086530b3612e47c9862d0c5e4a3c948926b25272d642e88b5ca5232fd42e88bf8a51f436424f830f251e0c3238ed0d905ea12e4316862f0c1e182c3268489250e116c8b280e7059e1c743d8927d251f109c25c8f9321ee1144947844f24d20d142e883caa51f3e4c86c82a5251b1894945c58325130d341e55287891e126461f4fe989e6183c306910d0b1a0ef40e884671fd20b32942c16324d94a0e304860b0786166c940c7d30f6215d293fc7b10ef53f8e86c84b905ea3f8c93f926b060e2d04585849f22ca039c167527fa1b20bd425c8bdd1636127c8b2830b01ce0b3c5b84fe3a1b23e4c17a8fe317ea2c6c2e8830b17f22dc416682cf03a6039c0768ab1133a01c42518163025d3f8e86c8f9305ea12e4935830716b22c2c2e882cd059e2d740e980e701da059c545897900e23f8a93dcf93097216e493d927f24d62d642e8920516b949fe93d8f930b722fd42e8920517f149ee7c985b921b249f41848bf517ba174487b927b17f149f67c985b916b22d042e890f716ba49ee1de8574a4f31f843ce8500a4ef173c32d52758b520f92933c5a524cd49ce01b805ea4e30d7c937c4df0a0149b625184d8a4d70c2432f5269884e11fc8ac844ea4cf0d7428052658b3e124c1af914c8863185c2188506a4c30bc4930524389d6490a931c7590f45454e28e851b008e454a930c5a900da497e3e9875707d53e1624a8f850f9949762dd84e10ae9496e1b38369004549660208072a4af159c31f52559a663bac1c98eeca4a71e9437781c8a47748ec31f52519dae3bbc2b98ef6a49f1e7c3e4524d83523bd2925c5590c7d49267178ee105123c6a923c627092e18da922c3d31dd5) (q (ReplayFast.packedGroup 6 0x125491b54938b36524aa57c40d08123052a56c409158152aea558c770b3a2b6aa55c5970b462b62a4bd4970b3a165c57c54a98b3616a457b54a78b3a165c54554a582c20caaa51c5970b3a2b92a50c48f1675527e134830b05c15276134830b05bd51263219448a9371e5ca4cc73306392d5e316862f16ad525e65185a315ed5256249848b1879524e2d085a915e95246a4885a30b3e2ba2a48cc970b4e2bd2a47c0d7089d52361218a60a917123c24a8c68a9131f8c802548782ae521602a80e4a90741c416f548185da50b2a3fc1e905c951f60e89136a8f716c4275854f0a3551e61218a5ca87f1664a1f5477893a12544e75471892a51c2a3ac495093a2652a39c49d128951c624e89c6a8df090c7d74c3b891e30eaa36cc43158e4d8452454158b6250529ccd39903d151ae562848b158d44e62d99138a8d351a42458491136551a661b8497136119d633a8634a8cf16e411b85faa34316648d0926ea8cb061c7cf54638b4e1e5aa2dc48d28b551861af945fa4de48ae91587a2a8bb128c08182e4937f126c4df545b86c24ea2a2cc7890e8d515e0db854ca73313c49cc5455891a124c63254538b4a0d848e7545186be10ca4dfc48d092626faa27c79f0e6951360238370a897039c0e882e4a89310748e7544786c24532a22c18d1f3d510e1768636a8830bb43f8543f8b3a2aaaa1ec7b50f3e45aaa1dc1d1223550e69fd87a2840b0d8424c87b50f721e7c3ac9349040a0fa2a1bc2b7055550d62498970a8671cbc3ef543189ba18b47cf542f8c621c92a16c157230950ae39d9066a39f18ac8e754298aaa18faa13c7730d760392a12c15120cd4a062dc9280a84718c4a10c6290c6d507e1f492630a0d507632d85b90ae9506e931926ea83300fc039541786c2166c31587f10ece4e143ac879f07d207ec9a4537789424ddaa0ac55b0bed504e31f85550ac2308aa08c06d0415503e3cf9348a81b08dc20085fea81716942d48ae8a8133e5c105540780da1fc43ac83e8a80b126424e84951365500e24e89bca80312744c953ff82aa40fa9fec23704354fee3b88438a7f30d3427e53f785ea19829fac2f506294fce275854f0a394fc61b09322a7df0d849f6c5a526454fae185865ea75f166c9d7514fa29e10e29f4c34507954f9e073846aa7cb10749e453e38c82137c2cc93e19f76140a9efc64109be166494053dd82aa054448d538da71a265a9edc15511054f663da879f24dd4f5e17b9124a7ab167c91053d3803a04229e8c429004541de83b8634a237166488d53cf8f4e1f129e6c2550bf54f2e20085daa7931904270862d25c54f1e275854ca78b10dc9bdc7710f4518169bd86030c0a15ec93f846ca6f71f6489b877526f54f0e1a6833f0a354f063ba80ed223144a6316912924b94efe15693bd8152040a9ddc30b036d4ee61a88436a76f13742cf91eea5fb154497e53b5881e46129d9c7b327631f1c2ed53af89c244da9d6c02304e24eae2158624a753107488c8fe79fce10ca9d3c42b01aa113a832d0650c694e962cc8be08f1b1dd43c653a3817218e29d0c25104414e7e8448318a73b13247eccfd90c754e6e3db87b50af54e660ba8520a24b44947c651378c8244da9cbc7191efd4e560aa9184a727455c28153918b2e326a8d1c35f23454e3e1af919aa71b054c475538b8c524e129c4c17b03dd4e1e0aa8bfca70b19042cc84df226d4e0e651859f1931450e32091429fc7128c7f15261893a498287cc04721f140d609f90348d3704fc34d538180c24a528d9c04d23653f160a28fc4a22708b488953498b324d22984c4012611400e1759002a65716bc995529182824a42938c59924e146c601591b0a36f0ff48db510f805e443a0ecc22d03b11fbe02787ee8d47037c35147ed804e1fb29bcc4a126f14d760be935ca673011c99c519b8b32466a92ec59724b94676250919ca6ff02a406b51238b62448a658c5ad19614ca629a93289fbb16147ee4859879a0f2c010834b10b207b29bec5290ccd4dee30b846ca6f303f4241537781fa120431182e4a6eb1034261537385b60caa9b8c23706554dbe0b2926ca6db15449b5c4410a894da613482aaa6cf182c2bd5365861219729b1c7c70bb94d860c685a722d54d7e3ce86e8a6bb0a640dd535b82e606ea9acc69526af00341bd53558b3e14029a9c4ed0b5a14729a8c5e3231e18ea9a7c26305c14d36198837ea08f07cc82351118b0e174a333d1110ccd4d2e25d9164a2df45bc17382eb13254d261b0919aa68f16842cd85a5192d4d1656685a318b54c261ca9308a6870b941078fd2a6830d8462c4ec1804e3b0299fd24f0bb911e605884788d5f1abc068533d82da08c40d6533b92be0d844ac5339841e145c99bc1750341400e248900289ef13dc01153358a6e0e32999c587079541c60bd81e89d8341c402b4eb39d660714760533181524172997c4a325cd4cb60148056a657078c10d53298c3e4c9e80581b8a64b169428053238c5a137493c8634a53b14a494e531182264c42990c35f1abd4c7e246841d086546168c284c8a63b11ec081531b826e19b23a8d06b0df21d4298cc28522ed31ce2318c72a62f0c7498ac4c90f2a1ce2989c145019d4c46100806ea61f0c848a3830ca61b0c8486c530b848e0bb418e53099eb20e5c7b65307a5fe195a760c1c31d814c163f38634a607) (ReplayFast.packedGroup 6 0x19740e885b90412479c1ea9142922f53aca4994e7191e2b9c6258be90c56091c17687970fb21ccc3ba94f301ce4fd49a74915a9d6098ca95949329ce0f3412c8915122e2b1c5e594db2a5a0f0c176862519ba3ebc20d82f524123eaa7c4c7d91f5e1dd417a934f0cbe039c8fc49178786524c48a8259122e2aa44f7824908aa106455c840b1e5d245e1e19493122a0964a868f89122e0e3c20584191e5d3e2620e862b05da1e5c7d58733094e547c18a491788aa2ef248ad54918912436a73890d122e31e456c8c771d26103448a8a5717b6351e0ab931520cd245e131952b122e0c1c749913b20e2536c22c865d0ba6154ca598625088e152248bc641121a524ca73891715ba310463d8bdf081a18aca9a4917a926539c12c89171a8e2b1452389052a8a2f226a3c62b29ce524c48b840d1a8e239ca9a88ac9a8f539ca498917081a351c553954313d9351ea73949304c6245c20682592a56552c90284551452106402f8d471775245e48b862b187d2436a4994e7121a3e241838e9314ea328c57b8245081a1974a5985b9094e177ca40d52509853e2632194931f12328c62e8af717f6103490289329f373ebcaa78f9aa40b18aca404f898c86098ca95949304b23e249028acd149a242c5e89545aa5a10340ab942b196a023c66f5205881a18ac3219493240a22cca9a88eea40b0964a499205155e27d4aa1c157049213243c987990cee1ceca99c5df24360c6a902c62b0c865204518824508aa28c420c805f1786351e02a8d469f13316c57a8bf9126229cc315942a921b524c48682e3060e039c89d81d11d263e2417180e707861034a7c94c49f130f0c7c48c5f24fe53c27c4d2150af13a4ea9992c2921b24349029543154a0f341e188ab04b227ac0ab82491d26023c7c45543a40a2434a7395430c86524c1e688e504b254b41e1840d05da33748f3921b1f5d550e902890d0c86539caa28bd5048e0f0c5ea949314a20964aa1942aaa8b0f3412c84552a5a10647c4552d848e09145135205a926539c902952d116e53f422a88a8aa5b481448694e72a5a5512aa7c2f503a244eaaa2c8f3081a18ac32194932a6b091ca9a552da9ce0f3422a825929261064a7e8f89048e238a902c90d240a1074131952b07861034a6d90bd094e18947d893eb05754816a4994e7079a4814a9694fd08aa27a2a96c45504b21064a7e8f89299f0924551520584b20f34a4994e708aa1064902862b0c8653f42069481144948161228f88a1131ccc8334f8987861034797490d8c86524ca739205159e2f4c7c483cd0786243412c8a4f02ae090c8338cdd211148163219493240a2be45fe94c114ed4816a49920529fa1154560520588aa4812a60c2432a89481690282632a561544a6780f92a594816131862b0c86524caa792050b72196c25394c129ea039ca678fd32a4718f47df54c18efa1ddc3f8878f05da548c261520589c2524ca6087b524095306131952b0eda480405a8281032e536ca9f94c0aa9f53f4616518fa31e178aaa6c625083610ac21484351f5a02d414051e7848e0bb48f3554b848e0914514491795b6296448b942b17b9551631582ed2a8955263158be714c62b94aa3c2ed048655163ec8faf0eea0bd4a9cd53929e142f624590bd08cd550e1e68cdca8570bb40ab942b0ca5550612285dcaa7f10a4312553d881a54ee1229350aa73039c9a755379fa609eaa96c4eb0c4a10a4a96553585da4552a99c263057209ec13e8fd30a2a048c32b5531848e1f2aa97c77508d154b61b68fad0a3d54ae061819f050154a677d90c11a6952b620694ac9fe70d6c2048ff3263d549e3bc876d263d54963ca87ceaa4710342048bc4aa4310342048c08aa3f0bd432f551d87863e5423586172a37129ca0e54d9a9b2304c399878f0812130c253865f05ea532c52b551986b6473aa67d4cf28fe3f4c00c802106da147aa8bc2470bb954561a891ceaa270da428f43e983f60fa23e2c72f0f89544624c8c46aa1b091ca86550f82e61522a86c24514554e669cc82e4aa1713aca8351498b6245229b3c3c31f2a1de43bd911f0f624d9aa84c4eb0a3d541e1c48544aa0b482423454dda9065374a4e53f38b624fcaa81c5b10a454f9e25393e6aa03055c18e54e78932539aa7fc4a708cd53f620e83c306b6102421983e50eae1dbaa7dc62f10a153e625394b290a3214498f54f78b52166c56654f5883a1f0aa79d4c918d23e5464654f1883a3e529ccd39903d253be00c802106d953b6a6e9482a9b31dac3cb86430c261904a6c8432a9d7190c3208c64a9bb0c2c13493eb0cba3f7422486248c0b539ca6a8c37188e53741e18604a9d30d6c5dd54e7892a123c61b54e58c1a473aa71d4cf1fa61472a70c4eb0c49537e24a8c00a9bb166c62354db89e213bca6054d986b6304aa6bc4bb23394d169a285970b3a2b3aa6ac6430c8230f2970d2e12009534e317862d166553461229154a99f1884278947ea99b124c2468c68a997090c18a54c998d2107462553a9891a4ea2a63c4e10b7615daa62c48b09861e3423554c384de0b82a60c26f004603e4a3f426f84de09c401154bf860e0ca2a5ec12d010204c2a5dc6430c8231e2a5cc6430c822cfa8a0c7eb22810b8e18382e2a90709a41859483056152de2dc87b31f4152d616f8fdd0c4952ce183865ea9631f643ba8f94a46f)))) (q (q (ReplayFast.packedGroup 6 0x5354317863705da18bca9b82ed031a289aa9bd58f2a6d565e5628bc905da3ebc1218a46ab2b1d3ca6b8c410916317456894d52b1e18a4ac98bd5121e50ac528559384c60b8c18394b301ce197489d84a70b7252d40e8841b2ada49fc23450fd838a43f242cc6290c822162ac8c4150bf9563e2d38599159956360e882069f3b3e748f15583991a31a4573958317d13e7e1768ae309be18e48318f9eab0b1e743b591e320c610d2ac1c2ed282d560615d827caa6f46945e8551185763efaa3cc7b50f761f8c39d8f8d15a2467c5ea541f84ae5292826c771263d3e6e3d286ef1eed3e269bd919a99df41343cd474f99de3e6c3a7877b18863e6c3a7877b15be2f8463f956b18c251e4176859d0c8218ac246841d1f113e6e3bd9537283e1d3c5f28ae305da169c314951114c20634121956b29d63e6c632544b8786512aabfc35d1801505e3209416a87701f43c384aca83f55ac3bd953704c61d3cabf958304c655fca73859908aa507ca1d82ed2b01507e2cc862917ae5614176956883fb07f4a0f558b8712152a99fc59904924cfc8f155898f4a1e7439d87c72b0f0c5490d85dcab0b0d746065583a7522b4aac0d3a917ad55fea738599186e55e4a1d556b884e03f4ab5557d8f3e469aabdc243149155e656382ed179555de3cf8790aa6f098c15c953704fa18fc08d8123065a195c2f985b6a79f4f3cab654178786505aabac2b52851418e05a9062aae7010c82d5571881a46129c9cff1263d07fe26f85dd03ea07fc9c9956caa03091c1769500a92352442cb859d0b322baaab7c49328d555b626f8576aad7098c8dcd1b928fd55a63208fbb24dd559e38087a4aacb124c2458c38a11b42342f1556385da558a9afd35f039d558e1238f8129c7538c18a5561a856290a90bc2f5242d557e321864118d9219e2078866a76349949d8555daab247ae3e984df23d5552e1248e94aa775254a6a953aaa4f092457a54d989c218c42dd94c1835214b2a43d28307a1512e88c940fa4fe15d23a7ccef0e9d351ea9394f499df0c1c13182b92276520c0ba827a90b3503c3b3474f88aa1dec1318cef0e9e21645e694d7181e12544898a5515aa10246a348598ef62164a16d4d718d92166249862b0ef65554320954501fa1284a3f82e5297a21648dd80b5094e106c21a87710ed61e3c26184c5285a51040ab88b0a85b10245df474f99de1d3ca1694d7187950b63a7862919de1dec22a9555285a535c2498ad905da5362a16c36109262f0c4778a31081201548a6874b07351d3e677877b2aaa19043a794d7092a2412456c0fd29791d3e67784550e9e124c32086290ef655541b0926f0f461e843b887950fa60bb4a1694610812106c26484c302ae129c43488aca85b124c55b80fd094252f405a84388e9f33bc3bd84552aaa0d84249926f0f461d3c3b88795285a5184204843908361324261839b094e037c43488e6a85b535c5dd4cef8ef61154677944b189e1dec22a8cef2896122c321955517a22b3431482ed0ece1e7ca43835d081248f4a16889ca90f23fca158a40a897122c32195550c56512c4938ae917da50ac534544b86c2512c24582632a9251248a6818705da1ad414089f511662afc05a9486a89728c4557818d2a9150ee31483c30c861f649c2944b2a9533be3bd84552aba530422d83cd091655541e18cef28762f34aacc48b0c862b24525942b121150ee1e1864306d650ec7ae955906ba2ad2a1dc36b17720d747ae53a987860d8498f93a90ede039c3d8943b05c95576131877b0c7a09ec13e8fd30186048c0d086571f7216dc2f2955b8876196aaacc62905da1d9c9f1879f031a470493754c18916190caaa955929fa2efc55d94c11479556620e848b2a85555e1b09448aaab166ca05555394d250ac4935545892618acaa255518bfe02241dd554d8c524f8aaa5c7750f4e5472aa4c361263e4dec28455459226295456a942b17b1550e1b0945eaa77313c5e88acd121654ec526490598722b145e48a47120a54ee314942aaa6f098c15c9536aa5b102c1f248598942216424154418c821674a20477ba9ae1deaa79c6272441538e33b8736a9b718ac2499220a773123420e82810a4202d49dc536785ea44ea3bdc77b04c64d9c9138123050203e4a9594db2a7e3eb2a41c30703d244ea9fac5a928554e6689a8624a6db090c7bb53678b624e642ae94e2a0e313ac9b649158b722436253865a8ef7524ca738263121a1dec48a82e3060e039c89d907103d2060c32e85d3296618942538447083615242a9936719ba11a29b3cad318ce294c6069315881654ea904d2071625479e2148fac8ef72434131949329ce2454171830701ce44ec0e881e9030605d4140811b065608dc32e85b929661894253841b23ce4c543e1877b241219dc2ee8c5aa62b30fc562953d148d48263bc877b0fc61ec431a860b0aed479e97a954ca3bb10749b3514388361892749c24926a133768ee8778922f447c3bc94f0922b243431982632a56536c48a94830c4a11249f5491584c60aec7d88624921b243448a82e3060e3a4c073913b191a31a4a7981d10ef61ec490a8fa0922b2434a7582632a56524ca738917122a29846238ae319162f9412294db0c560bb47d7862505ea10ec32f4915a9d6524ca73891514a62b4c61b8c6717ae091431582ed1f5e194c17a87012276) (q (ReplayFast.packedGroup 6 0x128c3ad41ff8b7607faa05d27f1f294f66227838908b14e16a5a8662a42b095c19652098aea49fc23552078c82123ca5851f98c4a13de27a84f6a3bb03f41704661894e19828d2c0210341450e26f85992889418e97d8502904b03f4412947e9f3f16648d24f9d97be0bb456e4c658aae562a5ebc3bd08cd209607e80210942109c3bdc3cb09091d3e37e87328c0b0d84a1c934885c710a48be425f8b4e166457b41f98ef607e412f860518861dec131874f05c60c1c07e913b18c2520c0ba8fbf05020acc05a920716891d3e3bd8a5d0ef62b7c63f86410b3a1d3c630848d17c2189caa3474f97c2189c07e949f168a1264830460584be07e43bd860505c603f4ab2874f060e098c89d948302ea060c14080b525ea1d468a184348e9f1dec0fc860505c603f461c956501ce0c1c12f82632276520c0ba81831f7e0acc5988f8d0fc21ddc31294b3083647e2302c25f03f21dec3a8874f0ef653741318ae909262a147c687e10ed61ddca6b860515a91d3e12f877b03f21d4424986270ef61d3c5f6940b29ae557caa9474f8926189c3bd86410b3a1d3c17688250616527ca4e80e701fa074431b95450c16183483148258c4e19042ce94410efa1dc4830826329ae2cf4302c41d086a02d414086051fa51d3e2ce874f0ef62094a4f949d01ce03f40e891dd17b12096a6b8bd904c62c543178493083a18d43f0876b086a02d4ac04751892a2f345648c4f0c8216743a88c390c4e55623a8c62701fa527c8308b3084bf07e43a7877b18a61dec3a78c8304c6097c171830701ce03f489d8c71290605d414080b524021da43ba94f929e9097e3bd874f15da32642ce86411906124c3158bf128821df4a6b8c7104be54e2302c0e729e1097e17682f51f5e090c53641f983f20b8c183877b04c620920fcc60504be07e4a6b8bd715c62b4c2cc848d083a3194541830b293e527407381d10ea1319612f81f917ae2aa4571859929ae2b4c131860529d618bc24686290c6a1f847cf879697af181412f94d703f253ac31485a724124d3c0738bd705da485463294551f394856a7384df05da44ec0e885a70c521f643d392150aed2f5e89d81d1269e039ca6b8be517ae123420e87518ea2487a904c30b05ea169ca6b94eb0c524824176938528aa52347d7538585da0bd42d3862929ce51bca0b8a52a413535c5f28bd71626137c317946504c60a0405a92088c0b535c0fc94eb188e2b1c30283070cba16e4a0f8c4929ce07fa302c1f92af2563c12f94d729d64e149a7913b01ce07443025385a9ae539c1858b2f0c5e508212fd4d703f253ac3a78c8d189631a4a6494cd0b32097cac9874f191a137c2cc8ae70c522fa49a7913b01ce0744831c2ed28821f643be87a708d248c42bb425f83f21d3c62594d70e9e0c1ca66958283f307e412f49058b9e11862fc80910bed07e613181f9060e52cc32e81fd887652d20fcd4d70e9e07e4831890508c207f456c446183f21d3c831913b03a2166423049058e9e07e4831913b03a2124ca6b9385120a07f4a769224920b0bb42d384930c521904482538583f21d3c831913b29ae4e14a7691e2a70b169c89d81d108c319742dc836108c107f689d841d1fa207f2831d4d70616418c9c28ad910a321445445385a9ae0c2c2cc9385083a07f40c38820a5f71e8497d5385950218bc8d281872a21418e185849329ae169c83191e305da555c912c5a70c522cfc7c690610fc2184c3b59224a3c72f6c58c88518c5e0d8442850638b4e19048f182ed29b521661b0885920c610e28f1c5a70616098c24994d727522c46588862f115718d4a2387e083fb098c2498281016a474c31d41f9a9ae1d3c0fe934f01ce07e457b8add0b32137c455865c83f307f489d81d1269e039c3a794d72976124c31485a703f22fec63c82ed1f3b10743f8865f0efa47e20fcc5a70926535c31481f905da24163ec87a7242a55b2455c5b9289507f613194d70e9e07f457b93a915b907f63a785a705ea535ca5d84930c5207f445582ed06c255a2455d4d7092607e20ffc5a70c5207fc3cb87d927c61f1c3d385dd03e655b2102c40d0bc507f65fd82ed1f5e090c53a41f989be169c5ef83c306c2505c102857b03f207f20ffc1ff0f8e1e743d991e303f255b212fc77b04c6097c1718307104b44eca418175283e0a0409187c38b6e195a230d3d92ad9097ea6b94e72b2a535ca6a958f0e9e1dec12f830b293e527407381d12a7624147ce87c31156055c230863a8f8718a417694410f2e55743be87e10b72198c25388250f853e765528a27031a20867ce863a84bf563ca6b825f269e44ec07381d110422b345628aa514fe22ac0ab8f8d08c31f843f487b30ea21e5488d84610989208689d81d129ae18a44108b0f166a2cb417683c327092086a6b94d50c5218bc410944317a1208631794d729aa18a4a21913b03a22f247c687e10f6656623a8c7770f6611a4918956c84bf535ca6a958f0c520af417a95972a6e2b344108aa514fe137c31788ab02ae3e34a3c87df0fd21fac38687950e76131418d84a904be186c1498291019611842bd81710ea1097e3178aa509be208431482bd02ae3e34a3c87e10fd21fac3ea87950e76097c262831b095612a43a895998786446a3a8c2230ea154de17a94d729aa563c3149537161e0bb47d78243140154de31494d72b1e) (ReplayFast.packedGroup 6 0x22b2b04c3bd0b154dd624a9374ac0f4b9c0fc409d813a025c21a560584ba0a42b01c3931ec1580621384bb089d57fe06d80d91a4d57f624d920cabf734cc2948d4ea3a7474c31a55f984ba0bdc14855f78b321e743d9916b2beb51a40c381d1043557ce2d982530bf157c62388656995f16bc65755eb8b3e18ec1249190a62300bc98852a987de4aa28bcc22922f1444e09f9112ab6f0364af5556d8b5656da596c59916593b1e2508ec6a8d31664ab649bf937e51a2937c59924dd378624f8de0a6f312849bc55bf8b6a56fa0d5c04d03554b2e02592caa483190492043c180ce0f0222fc64308bd410e02590429fef04d47fb472d82721cb296fc04b25bd57ae09b95a0abb70e5ca5cc02d00b1518e370868500ae00140d7510981ba4aa41ca8fc30fba00440019108a747018c67a51c98c52518a7bdc645092618ac173914e96af18a48e44b3fabb63decaea8b3f2bd6576c7bd8b5712ee49b625c926c96af2cfc177885916312cfeaf88b35091223242298b5f2bb63decaea8b3f083a128c4bb80b9086a1dc4a5c862727461fc45ab85a108262d72af8d5db1ef657be25c84d8abdb123c3b355d5893e5752af5cb0905d60ba44bb93a9151157a60228fd7018957660a886c89ef710042288b27082e2d74aec85a11f2616e42ed87c70f921dac3f186350c1a2cd424c8f7aabcf1efc2e4518fa31e18d2af2c2491f5d578e048832cabc3173c2a795df812217e2aeec04506d9576eaec816312ee134432f816705ea2c641778149138557662298b5ea00712743cb46c98922107405c84350d92400aaebc08d064d575625b84d8aba7055424b84c4aba3166c2d08ca2a74301c49d055cf8076017aae6c58d2b973e8c2a655c984d64eaaae3c2f70629571624784991791343e06f80d91a1d570e35f8680ab83059488554df8932537aadfc4f1032a1472a61c02301f2530aadec429069d56ee0f7821eab07067cac155b9aab204ca8bec26122f9385e0e982069bc312d48b24d0b9bc2348c70b8d0aab6f172c2c655b58932125462553d3a7a6079aad9c26b2b5d56c655284931551451632281d322894de607d9378ab5f109c312548d84ce5232ad6d181050156ae0ba81ecab53098c13e55a785d24832ad2c33f0045568e52481a91889568604b80ceab3f094c110559d86960f22acdc61f0a415666ac991e7a756479aacbc2ed2995291675e8a44ab2b2fec0e98b72ab270984312420b83a6082a7afcf5f1a451dee250842f01f61deaac1cfad04da560aac7c26b0c49562e1368624ab07030413e55818f4e15daabcc33d04d955ae0ab9066a9b716c4aaf81ec9d7b536c6968ebd1d614f9612e862727c9557e0f38590aabb147431084ef09e20a04aacc0c1004509b61328267004509ae135826caaaf10fc31253c98c4e4f22a9cc4272905536ea9c94da84db09b401152f1809a4bc2aa9c60d0865551e0ab9545892a1024264553b85060a0413082baa9fb166ca7e5539838e0704699553785ee0b9c892552f9aaa3c8ca7ac1c51de953b6215826d0c4953ae0cd8220a9bb188c15554db9dc23af46a054d5808a0db41308342a99b02940538624a96338bc1448ee0a91b04240955483894211faa24cb9d249a2862a10c65709420f22a0dc63d1e79505e0b8869aa4eb102c93a53e780e204ba9d4c16300e23f8a9bcc42f090149d62d09154a453168490652258c4e48a28f1c40d03523bc28dcc071043944de434937920c310b41e54fe786be55a27cec41d091a520a766c4df24cd3b1e07e84849d73123c48c4d5b9d723b342b98ec6965b137c2ba47c3860e0b7a1f4c3e90f8607e40b283071623095c19543e984c60fa2562c36110a31264a2443e98f8621441f44a4786161c52428d56b03f2128c6ad86570b2a2c445238ac5165a214424682ed2aad2cb656c849924492b169d484a30cae1654596849915892cb654083611fcd2b1631482ed28425102523c1f90946195c2ca8d5b2ad618a4a6a8a47159a3e748308b34948f128c32b8595148e2cb42478ac4965b137c53f8f8d0fc21e74933845115692b1631482ed20c251043b387d30efa1f8c3d883c3200a446c59981d124ee4f9c1724a47958a2cb43179143148d2c460fc8d5b2ad644dc8f181f91ab655ac9d484990946195c2ca8b10a26f2f44587862f1066137c3ce926708a22ee27f3c62f23411f0e0fc84a30f853e762478c3c9eab0aec13d4d5b83f2209618590d887d3098c1f44413897249da1f4c1f9094655547f3919d07d2104c57b8c79083a356c3e184171049356e8ce94bb2886505a209cfe703f246741f494430826216618390d8882707e48ce94bb2aaa4ea43148f9d0ece1db442c43e99fce07e48ce94432aaa128c5688c5d18820f0c1f484010826302c1ae941b24e9104e20987c287d331748ce8c410786510c1f4816526de11042288443079a243c1b58c0b06ba3d547528e3f1eb60e5406c8d5b24e638221f4d19d18820f0c26f86410c522f54176845118160d743e991370f421d5c1f4919aa33b12d48ce4fe788a607e2412c82518f2107424681f926de129c21d8451237230cc0738fe69f133e2498f5483aa5e1f62a3cd567041951960fc944b8946195aa22c2b906513f9e1af8fe708d1510e2478499188138d671a863d1c85505e62e941717f550863b88858a82f0d8417691ce8eb7))) (q (ReplayFast.packedGroup 6 0x44341de865b0cae129c238891124464dae244877708ce10744835305a7c60e6448d93051186437c0c39698a60b4dac45783991236137c2b78f5b2d1e4c143d08503030e09ec14182650cae56ec094803d21994c163179304a7c70e6448d84df2d1e487c3ce96a30a054dae2b781f126d60bc4174887d03f2235a9b5c399123618a4b5a936b27c55ad62448f5b0cad5a8e0c38fbe9c2f0ba470b53bba4360c527adc3991236241c1b08f5b1a0e10641b5892111f2102cb5384589eb73d6c1c493bb123e13cc2e896a30cb94eee7ad83991236241c1b0865524de1e6c3d396b50cb6197c22793bb003e13d4a9f82a5854a035ab5ac4a709765ace6778910ad470e24b1fc6250a9a507680596a2a77715bc1cc891b0b722cb41e583c3122212ec23f4f5b8732246c48383612d1e187c214842712223d6c22c93bb123e137c1e1926f19de1e6c25387a728394eee1c485d10b5e1974b1f854d0b2605ec9dd8fa29eb70e6448d8d071242109c4888429120e0d8422a88f908320dac2058f5b123e10ecb444f5b8ade0f0c1e78f5aad6316e48fa56af8c8a5ab6175920cad5717442a256a98b724d92b53d41b1ec15a962b68f60ad470a8c0db4d078732246c6838361120d341e68384f3123e0e6448d926f0f421f9cb51863b12455a8e683861f2d43173c38a92770aaa18fcb49969d8882152ab49c29d25254dae0c688969a0f49dc2e78d07124615549b54d078732246cb4985ab123e341c2e785572a0d5a4e1cc891b0b9e5a4c45788972d36247cb0792772d3a595cb4fc4410a995a7638a960f2d26173c93b830b2b9a5886b1081e6ad370634b4cd2fb25b95a4e2d989050aae23e41cc891b06ba15542e7968f04aa17ec04780852d26247cb40960f03c6078446b86452d3223a41738221030e181c7de56998b66173c93b9365259a567ca2b819904f249ec1a282731f9a008ab49c9231a0f23e41ae8d06ad1f0e642d2891a87335a4c49195e11242189cb4785a107324c54457969911d209641768ce3244212644835699ad320e6498a88af2d26248caf089212d1e168427582b311863e343f386770bba16e42a3865d2cae0c7c18396111e0e235c0e9891ead330e6498a969312465784490968f0b4213ac79182592d16230c7c687e70cee17742dc85472d2f06dc808969584ca09eab49c4552bc2248447c840b2d1e1684b49935112455a4eb4795e1124223e4205841907323cd431f82b92d234c5412c568fabc224841cc8897048a22bc98ac5b503364b6a838c5b50a3911be838865a8733578449085530aa223e444b8923262a18ec3f087e70eee19dc1cc841b0cae168420584890bb616e432d84a708de244423383bd0786443448f568d8b424f1e20585e28e9b0b9cae3439989d6189412d85511246225caf089210aa618ec3ef870d0fce19dc3a688f90b42102c9a88e930bb623a42dc93650cba230c17a862f25260a449e381c506ee0e6298ac8f90b2a16d498a88aeab93572401155e18b9e153c2d895e10bed5a2e1848329abae0ca2b44c5d10cb55a1e2e88546ac0b109cace52bd835258125f9caad17e6074c5b64eb79d6e4af46974eb79d6e07140e18ec29d6f3adc0e38ee69c3704f409a81411c35344e024804b009e344a382c1c11a690646111816f005607cc0e3824b0e0a0642b42c4bf02b95a0e31e83af08b159fe024822300f941feb3081c720fd59de089802f0b5201ba677c48d083a137c1b09325078633baab6c4f32ad93696b3f96771b495a062e5910cacff044c6d24da1822604346d0537d87fa4df2b3ec1390d3d59ee31881a92bf1417e7bf82f720bd59e6315849b0f2d369e6d38111021a36ca6d3cda7022639426f3cde71b0536c66d88d769bdb37ac0878df89bcf37ec0878dec9b63379c0878df29b4b36c40868da4acef04447275675838a3702b39c279065959860159660ace31b5c384566f838a518a1bcc04f06f21a52b36c02700dd59ae04d80ceacd3026c07a566788b612bab32c17b0a7206e2b31d1bb03cd41fe83f824aa05b089c8165661838e015ab2fc33707ea0df2b2ec02700b1377e2d1859f1575343e12e82ce9a13377c6878d089b4701940318da28de705bc0f986f2acb703646be4881939222040ab8998acb313ac2a8851cacaf05ec0db565584c20acc021827caca7003400987f88ffb0ebc3fe5651867e0f2ab27c3ff07e6130ab08c5ad2c215936025804d0529592e2d9821aac93127c25b8480a57f4afc02d5647817210e2b22c4f507161522b21c59f0c52472c305860927c1590621e83baa81b4dfc22752898c3e4a2424247738ee61dac39d878f063a50342645427a84e10e2b1fc65b09760f22b1ec5db249e4c92b1dc3d30bb558e62798546ac6f0bd40d182aaac6b0f1c23f563385663fbab18c2eb0f2d58be15990deabeb137c3d087b12bea140ab16c627093a0bbc91053b3a76615d2b15c0472b4958a625d9538aa3f1e5c9198733094e547c18b51eb8c5247aab13c64502a60bac8c25625947e29042dd8a42ac47169464c5621888e46ea34cc0490d31587e80581baac3b14ec86e561bab52079ab0cc3f5066e0deab0bc1eb03ce060c2c5561581524c72b09c14501a5377e06f80dd1bbd5846276858c8bf317342fc560f8b9a16329d8c40f0b3e4ec2b06c76b0e95582e2798cae9f0b16847c248ad8942) (q (ReplayFast.packedGroup 6 0x5ca60488d7aae4f0e946c557259afa0a846bb5723868645fab90cd7d054235bab8fc1372e055c762eb96eea32f43048cb571b844608941148d791aee59946c6571983e635e2b8bc087052e33c4b8a81c70056016ab8ac395010e33c2b89c1f303820932b88c2a11af95c3e1fe8380ae1b40446ba570b853a35f2976c06525d95c2614297079af25c168bb8d70ae07110c6b75701838207146ba8cf12df25bfe6c596fd1f9633c2b7ec233038a0e549be56fb87de5be60458d86adef089402687f90d3a40540b581710f1207c46bc85c522ea079c2b782d728fd5bd62e2856f07955bce0e38d74ade3110c6c456ef8cb23632b76c52906620ff41c156eb89a2113a96cc5530b6a4b621d0c3a126695ba60388132972b19045ca56e782e6437ab72c27b1fde478602180c49bd30ba412e91e09b4b36946f44e21887a18926c9c4472015363e6c781fb03e6364a6c7cd8f03ee38825cac6430c8a2e52b71ce531a99382e8cb8e0a9c1f5b8470783d91b0d5b861f183d31b095b7e06e80d0adbb15342b456dba68232529afd35f25b95b6600d838c86e7011c1b9531785de125c98b43c585de0f12b1cc5cb2c715b5e33692df002300441bd4ecb9d963bd40e18d54aceb06f4b2b956c9a07372cb3a8d02adab11cc08256d381163adab68d6d32da1212e20e884b08cd5b4eb69815702a624f2b69ca2b02a22512b68c897111e055443756cf9c0a34340e28e02ad9b02bc08056cb8b4e3ebab64c2ef05ce25fab63d361146d5b1617682ef12ad5b0e15c8bb8ab030e541c88d5ea40f166c903540f8c4e3eba9efc1d31e094e7e24a9570a72b1034264523985d2074c123905ea4231fc43668114a327107405c84349fcb3e347f28f7e9f8b0b9c9cf4e9785660c241564e498786166ca0784669c6718a49ef4df183a64eba6f3ce1703a6560437d4de58b46464a6d7d0551efd36b674b80dd1c6534de9088de49a5736b472481111be134a698185fe9a2f0fd491c4cfb892e0bac3228155293533e60888dae99ef345c6f347ef99f21fbc67b81f319f51fbe0fb81fb1a550f1624b939481eb0ad431f406b827a026c19b83f508c63f143f783c50e821d1435f8fc3252203d406781d503ae01ac9654cf999f234a41008d36ad5713ccb5550038c82166c80156c1ad8226142498980ad83125c24d8b86a6e74dcc10e56bf83c64cac041821ead7b19042cb920cad7712ec32d56b99f7e56a402194bead670bc424b8796ad3f167c2ee41b182da070c0d852638b4a0fac9318508ad1f19ec3d7563b84a25292afac399123910962128014a03f407c28055a182865682af5c4dd23dd575e0ba962aab9b1664ab455678e1a1f62a65c4150bfd48262cd83c3091e4822a60c5470a9a0e242b654bf83c607940d054158c6253029fec5ab0b9a11829fdc55b0b62577ca0a53c3a7860f2a9e0c2b522cd4dae15c9223860e488a916c2dd220652d2911d5d7297d450e2dd963b24b93d6e27985d10b19341e17382f71efe0c540e893fc90fb01c4110473d85ee4bea1ccc399123621f42e8891f09be16e439e89071a0e248444b92232d1e0ae447482490bba1f1c3ce922c90fb341c49083991236225c7ad968f0cba196c17a887d115e06341229143060e23a417694cb0e66195c2448b56a287225c457818d11ae450c48f8e172ace4b728a1c4f32b9a58842c6487d8cb6129c32e82f5120e341c49083991236225c7ad968f0c52450c47482490cae122497d88d72c16247c3208faf05de21f425096b2a5f719141738faea2874f0439ec90725f6230c68389210732246c44b92231eb65a3c314852512460aec3178f8d0e7a195c3f087e7115e12248a1865d0cb60c1c25388d70c8a1e5c175887d09422444677936b123e0ef488651438cee341c4908f5b2d1e0e6448d85b90ba2177448f82372be91cf6122818d1f1a450c3f0879d0e794f0615c9222a5f7225c683892124460e6448d82b311d20ad4491890725f616e4af552fba5f6488c1cc891b112e4fec15988e9056a061c0c688af2a763d6cb4786292782247ca30c36124dd4f0613084f30b1a078c88695af275654fc0f088d7077a2444011864505ce123406187d9278221f297dd223056a4bec49153fb8732246c44b92232d1e0ad4159892311d22084683892104920e6448d968f0a4a4bec39ec5090a06182c31a87e70dda19dc0e781c90bba178caed823307e619fc39e85c8a60b153421d929305461892911c39912365a3c91189230c7e156447c93fb0a62174448f8f5b0cae5a7c1318623091214dc982890728c2107448884bb0942121c882844ead3f1224312841b28c2241a9fdd3052446248c31f855911f23d6c1cc891b221a247cb4f86210cae122413d827d030e02d496e89070f460d7c9fd569f8cb65a7c32d969704c25a6621d8624a60b3d6c1de93052d32196c22096b909e61634b2b854cad730ef4b4c865b08824c1423b92930a9a13d41e556b7831a4b72b4cd223124618fc2ac88f90732246c2dc85d1123e137c59687b52be31e7c9335305a446248c31f8261260a174429895af290d4c167ad865b2d3211dc8be95f107a111de1a5847707a1488e7ad9305123e13cc2e8858d221a488c46182610c4a0d2c86f8fef008605d4b5ad4cd00455a6627982610c4a3d6c2e8910d0cb64f8e23b959ca4473d6c982891f0ba2) (ReplayFast.packedGroup 6 0x1ca4226d75b003e5dcc1c68525085602b46b786c5012a05141f8904500c63de46b88d77015e5e1219dd61d1b150ce60e2971f000a06b2145c01d2ea50a1e14281ba83b34ad494e413f871e5d12056d75f027e36140ec8d8d015a5d846bb804d015235c403186c5003e14a41fe82871ae604d434e8789079615bc2e4413f83b2363405697611aee01340548d7100c61b1404a801d07f204fc6c18529050e35cc09a807d0d3a110c97686c30f1236246bc92912e6a1722143c087052e5c549be8cf0827f07646c683f92ec235dc02680a91ae2018c05586c51f9a36240a084632f0201f2056c0ad0156007c6c5813f1b060e9c7e0413f827e35fcbb08d77009a02a46b880630d8a025400f81d91b1a14a4b8083fd1af60224046809119e235cc6c381351afa01f434e87f721a61b0c3c48d85057a03dc22d85c90ade0f420ecc01f015202ac05697611aee362c8fb833b027e35fc0268d7100c61b1431286591b12050403e878703b25df46c241dd853e35f20ecc14108c612ca09fc1dd015a02acb9583390d8607740548d71027e0bd4bb08d77015a02ac04a801f003a0cec0ec8d850ce65e1c1e88d7908b65d220ecc01f03ba02a46b880630d8a04fcbb08d77009a02ac056833b0d3a1be419c872b0d860bd404a801d194e1134bc38d7902e20b2481a911303b2189434d80f705e20a2c14384db0b3a117a226c04d0ade18942c2844c8ce701342b78587089b505c6bc433b889a0cec6c4444d889a360c33983f51b0919ce3fc85cd07950ce60ee80a91ae204fcbb08d77009a018c05680ab0d8a007c03e833b1b120ce41f7844d1b050ce600f80ab015a07740548d71027e018c36297611aee013403e87090dc20bd400e8d87052e02440458d731af633c418881c5049e175419c8d8307ea36143fc85250ce635e42c397868ff3174c37bc5830c490cee1f883fb1b060ce6876973b071907766c680a91ae204fcbb08d77009a018c3628ca71952077437b869d20a640743a184451b0614a4b7691b7070636041c7801306760ce43fc81b305160a1cae78d7d0e4a33c43ef80550c6a362c31e892e8def02ac05483ff07fa36247e68d8283bb36340548d71027e0bd4bb08d77009a02b405586c5003a189427997871af205c416486f703ba15cc6c28fc7803e0f2a37bc0630d8a025437b90410d861a5c07b83fd07f2116c6c18fc71b095e1e17081eeaec35c44bb057858a821892b9ac2bd2e695d9e29a8d8aaec300740db46c58d8a00740db86c52ec2363411a9766aec31b1400e9760ab8714fc31246c5812a007c00b801d1aee08cc1188225045636346bf8d7b1af202340448d7319e25e1415e826f05b635c436281e9268609546ba86590ba63624b9580ad085e35bc1e880dd1b0a4204ae19290ae5747dc6c546c59aee08c46bf82331b1a5cf46bb822b1af208cc6c685871b0a08c46bf978505b635c415e82251af602346b9972b1b0e01ec03b8095097e118c94886c50f1612b2bc2cd77044a35ec1188d7f045635e41198d8d003a07bc0f3858504a253b418657838b0a1892bbfc3f1094e4cc482e8d71015610ac2228d830c4a0e54bbf8d8508c658643a297818f0e12cabbfd05d003e196cbbec58307953ed609d8fb4aef715946c5575787e61ca60488d86860335cc09b82851af6014406e80931afa0a746bf972906220c046c587290a721a0c8079756ae7f050c341804b045a35e433f80090d2a08c46bb973f23855b7e0a180dd0fae5d3433f86a92dbd5d3602c83951b06362c9948e208faf050c0258001000e000c01580cd1aea1acc356900f0e9214943eb8d830a8636341f9823520a55c7e0e2805a88ef01340438d730a4a362c1dc863d218215ac6c085d508ee0e446c488111f6911de23b9015811235ea23bc52508ee3f2c6ba81c11aee5d3402f4477810e35ccb8f977b2e3608dc2ea8525232e36141f7804f030e40546bc84771b1a14a48e18d7688ef17942c38477237608840f4501580ca07cc80a52dfa5be0deabbdcfcb1ae95de6ba88d76aeef19646bf57758882360abb9c3a71b155dc625f84b0aedf0e44865576b87f65dac6c1576d9f861f72bb5c3ff07ee36346c283452669417e173905eaed346ec0f75767ae1635fabb2c3b91b155d8e1fe8d8caec35cfc0dc575f888a360abaec3fd07fe360cbadc4411b115d660068d79070614948e15757acc235d2baad65700ca35e2ba9c285036d5d4629d8d8a9b2708bc6c682231af65cfc6c95729844e5ca2ba7d6571af15d3600c81b8ae9743a41c65749859203daba3c14300960a247bc9053208a1b7c00781b29ef300240058f78ae8b3f046c5573d8cb23622845c0911b0e0fbc1f8973d1b05408e811805a9b270224678808d1ae602446c3908b1aee5d146c981b8ae8b022467880911b0e02346b9908b1aee5d1c6c1974503715d1e0468d73011233c404891091b0d5d160448cf10122361c0468d73211635dc0be817f1c41364e1f783f11b06364c6c4508b80ca037409b822b03861fd484583f107e635fcb778d88ae870374835c0d71add412e11181f320fe412c8355741ae163df4b9fc5391b155cf62268d889f6b0fc47da573bae4e361ab9ccd7d207a35d2b9bc3ab1b155cd62b781eeae67003c0d75731857a042c080572f8272089c34a572d9ae20af4080422d80ca08b4829572b844a))))) (q (q (q (ReplayFast.packedGroup 6 0x22c6c383ef010e35cc09b83b9001a4b7c29ec3912b9e360217fc0891af60bfc6c1808b1b0e16246bb97010a790bfe2dc84410cb50a6eb338fc882bb5be40438d73015a057409d8139026a36246bf8d71232e361423d83c902120b64941415da02a02b40ae8d831afa0eac06b805f08960a6c00d8fc082bb05746c0803b217505761f7971b010e35cc1c883310886362425f8d7d009e021c6b980ad01ae41741428d7f06f60c443a287430dae1cac829815d05fe018c085972c8b8b0fbc1c8908e8b130ee48cb8d8507de022402f837d1af6006400d87470452175c0dc87890a4a5bd229ecd830bae08a40438d7307de14f46bb96ff0a5235d494f86e50dbe1efc38385c5049a1fccb89856f03e235fc6bc81eb05ae0a0229ecd8b077214f4383874306fb0fbc860805f1b0200641c88331037214941be453d8bae021c6b991790fe60c3c6bf8d7d053a409a226c13b1ae50f4606e9720874b35f414282a1053a0a646b796df1afd0e86276852086030e9406b413f811633c40488d7b1b1617ac6be808f060235dc0e282251ae602b41d085250a6e14c46c183b50c7a15b409f86670726360428b8d7502da06bc81c867f2cc20374ba18d6f074b0a6caab413f827e362407b97028743362c2f590ef1af90c0629c81bd05420c046b7428ba35e35c2143c33d074107662d78220837f04ec8da413f87f6360c1d2976a81ef02446b98cf11af603dc6bb8659060235fc1888cf101ba01ec8088d8b1aea14e483f8f7d2e3103de9809776815b007c09f8d8301ee35c405780b1015a0ff41fd83f51b1a36246c2847b0dee0f42056c0ad1ade1b1404a844d1b1a07640df8d87052e022c6b98cf101ba4c6a0dfc1bf050e35ca0dfc13f1b065c542268d8d037e3624145808719e202b46b786c50096076429e90ae85170a2c6bb82871ae6021c0468cf1038a35ea143c13f1b0602b46b7801722120a1a226c13f1b0602b46b785891af602446c3869b1ae64424226469b8b1202346bd4589827e360c1458d770a5202b46b786c52e0205c409b8d73010e023c67896fd1b0d14f60a19776851703dc6b880b1003e005c00e81b703725d9cac741bf803a06fc6bb9753037e35dc14580ad1ade051407b8d71016202bc3628095208a01940338d791b0a0b6c9c485890c49117e29281b8851735fc09f8d83012a02b46b7828b2c261acc3a486ad037e35dc0a2804b0d8a41141169758851706fc1458d76837f24340df8d7b03b2117c0468d7283b303dc6b8801f003a076222fc1bf1af602b46b781450d8a025433680dd089b022467841bf802e06fc143ccf12eca017a0dfc0ad1ade051409f8d8301ee35c4362801f003a07140b885291b1a362c0df81d980ca019c6bc8d850b0e07bc07f83d0837f02b46b786c5028a35f404a866d208a037414282891ae635fc190902682e3445cb29838281ef03dc0568d6f00c604fc6c186c5011202340488cf11ae6361c06e83ef19e903de0568d6f027a1b14031804b03b21a7c3c581bf1aee05c41448d7f01ee363432c8d89015a35bc09e801f0966116c23183c91b0907660568d6f037e35dc0b882891afe03dc6c6813f1b060fecb9e41719af606fc6bb813f1b0602b46b7817107de5bec14b8cf10fb635ca07bc13f1b060ff40df8d770a5202b46b7813d00c6012c362869d0d3e40743a480f71af65c040ec40f7815a35bc0df8d77089a35f41448d7f027e360c1fe813d0d8a018c025869f0e921a743c486970d7e0a1c2948095003e0c7c18682bd0b9203dc2b7845b011233c40488d8707a2421c6c2444d827e11346c14287827e360c1fe80ad1ade04f403186c5012a0a1482241bf88be06fc00e828702e106fe09f8d83015a35bc00e83fd07de36346c3808f012206fc045830119e1117e6c58539051604fc6c18d8d089b0ff40b8c0ad1ade018c09e80950d8a411209fc6e119e2117c292844d050a02b46b786c5003e1ca46bb82891afe35f429e8137027a032c6b98d71064202bc0589177011a35e46bd8171038a06bc81c867f027e017229ec0ad1ade11343948d771afa0a246bf86e119e21a6c22f8525050a012c362801f002e14f46bd831f061a09bc38481c31b1635d429985370c4a36340588d7100c61a743c485c90ade4d0a384c01f002e02b46b7844d051235fc362845f0a4a1a6c1428d7d0a7a35ec18f830d04de4bb46bc9177085602ca29ec0ad1ade11346be82891afe1b84678845f0a4a1b1404a81c50a7a0c846b980dd28c63f0c067453d88be1fe429e80ad1ade11341448d7f050a007c00b801d0e111fe6362869b08be14943708cf1038a4bb46bc80ad1ade11341448d7f050a36346c58fcd2dee1fe4031830f2e093f366c685d50bae361c1d28f9308311fe6b7b824f00164bac3834729aea2117a370d737002e017a34dc0170d3633c41d4805e8d37117c2268285015a35bc00f8017003a1b8434d80dd2eba35f46b98d8d230e14f46bb82891afe0c84384d3ad06191b8622f8d8b0a7614dc6bb8d8d038a0fcc3948d7a8d3701e422f8525015a35bc3628095019e3f0ca3197788ce70f4c93d8d8488bf007cbb9838c889b11346c3845f011633c222fc45f1af6113400f977308560e340568d6f012a11046c4814501a63f0c33980dd052e35ca339c525015a35bc362966f1aee5e142a180af1b1a35c41ff93a288bf) (q (ReplayFast.packedGroup 6 0x1a6c19e90dd087a14947e092a723123de2002c009000e35bc0ae8cf1015a08b406e8d73052e093c33f86bf1b020014372901d0e920ce403280671af2575c6c2433982ba33c40038d6f01ba35cc14b928d1b1211046c18395215a0df2002c009000e35bc0ae8cf1045a03746b98297049e19fc35f8d81008e00140098d7d064206b414290271b1500160ae8cf10d7e3604056816b000a008c1be833d1b05093e009815d19e2001c6b7822d1afa03746b9832100120124056903900161a54333813d035a40646b8816b1af246bc8ba811f0426195a005c06500c6002c6bc8d71263206b2116c0090026001c6b7815d19e201246538ca902e235ec19c830f045a19fc342868706761b5c3858d730496093c09b905702be168c34a849705e2018c367422d80120574678805706020004116433b864235f219cc1711af6002400980071ade05746788075045a051409b8d891ae60a5c19c8d832dfa5bba19cc0071ade04dc6b98297028a362409e8d71015a111c19c86731b010ce6023833d1ffd0c060038d6f026e35cc14b81451b120574678805d2e2a5dd2116c1711af6001c6b7815d25e233c203ac0071ade0574678806500c601d46bc8d7126321ac20b8c0090026001c6b7815d19e202346b981370d6235f4142831f019a01940319706819b001c6b7808d1ae604dc0ae8cf100924bba004c013000e35bc0ae8cf1009207140e18d7b1b1635d46be8091011a0c7c6c38d7301ba04dc00486950cfe0334001866c8013001c6b7808d1ae604dc0ae8cf101ba01940319709001103360ae8cf12bb601646c083950a2e011c8428d828027001c6b7815d19e201246bf814302e235ec048808d1b0e35cc06e80131aee0a248708d8b019a35d2009c1711af6004c6bf81dd82ba33c48088d750056001c6b7808d1ae603740488d87028601240db965702fa35e411686832e9905c6009815d19e205c40e381c5060235d40b98d7682e305746788049000e35bc6bf814302e2414c36f86ad03ba35dc1448303001e42aa0eec01302ba33c40ee802b2e19077600980071ade35fc0a1815d19e201240b886950cfe0bfc6c080ad20265d0c6b9901103b90bfe0ae8cf1005a0bfa0b8c0131afe001c6b780ad00ca019c000800b1af236140b88d7502ea58ac6c0830105fe19fc81c8303202235da181c28903590c060ae8cf1038a06dc6bb42ff82ba33c405686bf00ae0a5c17f41718026001c6b78d7f02ba33c40e381711aee0a244074171aeaa004e6bf80131aee05c40318d7100ce36140328d791b16470c6be85350532189423e959c82e30a140038d6f0286057467880490d2a414c33f86d10e861ab41818171060235ec6c086bf038e362c6ba929b201e360c29285c48607001c6b7814302ba33c402480ad1b0e0a5c0488d731af61ffc188872d1ae25cc482b4301800e35bc0a1815d19e2012434a867f015a10040b88d7b012635f414c81b303bb35d4b8b833b1b0506ce0b9972282e30574678808d07550336004869520a6410c33f86df0006003caed8059036636041ca852521ba360a004c0911b0e001c6b7815d19e201940048d79019a4ce47e18d810d0a576a009c00703460984158400782ba33c402480ad000e02440468d871ae6004c39f81dd02e25d0c1e88d7d1aee0a7c2228d7f1b0604e4118839526b105c63708d77060207740098007011a35cc0ae8cf1009235f414f8d7f027208c434a806502e235e20eed08b000d05c63708d7702ba33c40ee8d7d038635d46c580070122361c99c8d812bb61a243b1817083bb1b846bb8301050a004c3938007011a35cc19c82bd03ba35fc09c823106050ce63708d77002640e41808285203235e43c08007011a35cc0488d8702ba33c48d68d7521c24cf48458077046635fc6c686592ee23622180c0ad01ad004e0098d77087e402c0db972500271d7433f815d19e2004c0e18d8b1aea35f40b8c007011a35cc0488d8702ba33c40568445087e110c31e83011b063ee46c4850b072a11dc3718d810baa5b84bbd834d09e60f2a009c007011a35cc0488d8702ba33c422284431b0636241f7813b02e208c46be977f1afd001ebaf8d7b0dc235dc112815d19e20714003867f0e7e40e419c844d0b1206bc009837e889b001c33f873f067235ec3708d77044a057467881c5207202b46c383ef06f6004c0d6828501ad0ce6003867f1af61b846bb822502ba33c41ca8d870b12110c2268d88800f02b406b8d7b0dc235dc14296f1044a057467881c507f605c409d8d73052e5c541be8339000e439c372417182ba33c402481710b12361c1ca86c48dc302b4b8880d68d8b42bc000837c889b0fec39f815d19e201241c08383072a003414b844d0d291afe016839700b51a7609b8d728d3711142208d6f028a3622333c285015a032c83545898a5204fe09f8d8c8a7b11cc081447784e65c8a126c22304990eae1d28d7286fb0e5402d42ffae8635ca0d8c1b10056408a0aec15d1b1509360f9824c82bb0bfc6c6815d1b060eac99a801b00bd057617f8d8d011235ecb8d808b1b0e021c6b9815d1ade04dc02583ef077214f4b2d95cf1f9636046ba83910b12414c3a1837d0b8a35dc0e084768b1301944088d79038259946bb453d810e35cc0ae8d6f0116361c0448d7b2e360ee41f781370b1214f4b6b4589811235ecb8d815d1ade) (ReplayFast.packedGroup 6 0xfbc8844d7b826e056a6bcc0dd026e41d26bbc5991fcd35d629c81bc9ae725f44aa82e712a525f617682e912f935c617882ef155135be17882eb154135b6315914e9abb4ba46ae4d1f9b2e38fa68ec0691b1e387c1008e289a33006400e80c49a2f04dc82c4d0587c60f647974ca9a38232a41ad8a3c99eb030c06084f699e301148644ca986c24702653c6452c61214eaa98634902317349b2480f8aba14723ffc30d0cbd1fe65bc815716c51fd61e983d71f0d1fce1be83ef25911f760338d168faf074c09f478d814e4f42396d2bd2d1e5052395c57723e20b32394c6cb03360342393c0a302051c268a882808e0f42d431f46f7885e10b47d6467d898a1e34233431985ee3dfc33e83188de3167c8d146e58aaa2412370cd411e420e5c78e46df8dbe1b8469081c31d011b860e381c11a3d1b7e73c8d1d038a39da367c01d002e0682362c03900bd1ac6a3c85028d3b1b2c28f469b8b5e078c10f4673881a176a336c34d079d199e2ad85ab2246011c86a45cb8b3247aa2c4cf031daa070c6b6424d8186093229dc0c3228d11f62e6865c88ef0bdc0a8912488eb18d4124906888bf172cb05444d8b66094c2ff43d1a3ca147a1d5c36126490e9627585532a250e76279801928ad0dfeb2a962e8677030c140433983a20b32180c151062e1cec24e865285ff05444e142a38c1a182424d883a852f0e24955428ba9c61772127c2b3065109360cc9146846b189c24c9220845b0c2486c41f38b4254620eec49b017220ea0d9c48b217a130c3068852835f2be42068ae6800b00146e58db903e637120d6ce391c0e036c6a941ab84a60c9a0bdd2c5286e0ab4994955682e3167c26e963c82df099c060914a82bb0bc42d49406828f0bc42d4806d093a502209fc597298d03de2dd85da81a316d429040cd8b725842056c0f905ca0844095407b893210ca03cc0c1297901d62d781e30b21004e3158f9c8017168c2dd84e11bcd002668c8e630386396a003c3f1028e1a52002c0051e0e07ec7614005840207dc75d4003800a0a140058d77000e35bc00190111aea364cba7400582ba001400180091af6024c114813e8013002c6bb8003000e35bc03a8d7f001235e46c99738801301d46bf800b1aee00240038d6f02ba33c40028d7301ba02b40bd80131ae240940158d75207a083cb0d40758122361c0058d770012001c6b7815d19e200146b980dd000601ec03b82350fae363402b867f2e7e3412009c2db235e45d408484a12dd1002e6be8013000e35bc0ae8cf1000a35cc06e800b1aea420434086db000608c46bf82251af60c7c12c81f12361004e00182331b1a08946bd85ed1b15002e00182311afe08946bd831f045635e41198d8d041e05d412c85cd03d10026001815d19e200246bb8225046608c411581c31af636346bf8d791b1635d46be831f0bda083c12c4009800a35cc001807b02ba33c40048d7f044e5ca46bd8d87074a0772004c00300f6002a002c003011a35ec1138d7f044635e41148d8d044a5d046bb4003800a03346c18009000603dc14b400981a235ec0ae8cf1038a00246bb4003800a05740688093002636146b980cd1b06001c6b78cf100ea35dc001867f0d5240e4b9391590a4a5ccc3ee4013800e35bc0ae83f907ee004a001cd7300ea35dc0038d6f02ba33c406e80d1012635ec03c8005019a360c02b82ff000636041ce85252eda59ba03ac0792e1a001c6b7815d19e203740688d7b00f2598433f86870de21c2c0b78d79208e01d46bf416f80f200140668d832ea23df2004c0d11af600140ae8cf100125bca068c005019a360c04897571b0e36341f68d85068a362c1d3933480f3001414280791aee05bc0038d6f02ba33c46c38297012235cc3ed8d7a80f30a1403c80071ade057467880091aea05bc6c38297012235cc6bd80dd2cc219fc35480d082df03346c180f787e25d6a066c0071ade05741f783fd07f6361c14b80139b1a03dc6c4400982e606e46c5929b0a725d8c6c14005802600146bb800900175c2c0038d6f02ba33c40de90111aea071c6bd8d8b0122023429d8d871ae644246c14009800a35dc00980071ade0574678800901ba35f46b9829d207a4c3a004c0071ade002c34e800b06021a1c385867f0e7e001c6b781451b1204f46b88013000a35dc00480cd1af60a5c0b782a30d36360c0b88d75035635e40bd82db22ea07649c441abae3a09320b8c297015a05cc0d98d8108be17120b7c00b060219fc37880071ade04f46b88013000a35dc00480cd1af6057467880ad02de35e403a973882df46bc0b0917680eb05bc825400b802600146bb8009000e35bc0ae8cf10092404c001802b208635d41429010801302b4032806700c635e46c28d7102f60b6c8ba9389021216bc23a8656800b004c0038d6f02ba33c40568009000a35d40b6822d0cfe1a1437890390dae06b41428d7d001605c46bd904b1af201d418783211ae604dc82b87f50216018c145407582ba33c40028d7502da004c004822d0cfe40e40d6828500161bc40b88d7b209635e40d780071ade01d48bb81ab027a35c2005c0071ade00146ba816d001208b433f9039035a35f4009815d19e2012406e86671ae61a54190800a845b00146ba816d02ba33c401580090026001c6b7805700b603741c78d7d1ae60a5c04686bf06fa35ec6c08d831b16))) (q (ReplayFast.packedGroup 6 0x3c2a996c3232659518e13e82671fde035aa2fc177008e068428b8f4aa5434a8480b545d812e00bc05e86a50d1e01bc0fb96631e154cb6790932d038a51468088ef0a88f01941119052a67316d42ae93392b7e496a358c2ed0b4e090c0c686b0a86f12641b09439075548461779210a84318842a3425f84be2bb42ce8c98a82f16843ec540b896e197aa04c4a71f55501e0f08184a7ff0bd481f53db877a42f26dccdb9062d366e2cf8d9aa7a7054c36453d18c52167c65350d785ee435cb3d52a5a54a59ea8edd2ef23b659ea9dfc38d089d4e9631495cc90771074322883a8e2f0bdc38b92eea747155c482539d894e574a9cac5d122194e1e2a992daa6fb02141105339a672146a9acc6210c3e0354059533d8b4a2ea299cc6cb033a148a994d3290da942de02390b687ef018c23183f728754cc6125967102bd4ca635690baa64f125c9ff5319816613da98bc497194d4c3e32294f2a6032e8c24b898ea5e3125424e89cca5df0bdc687525facf21e3c315835b081235b4264811324bd38766ff95ff1c394bb631085f2a5d75b347f08100a5d3246c2cc891ea5ab310c2cc8c46a5a74e945f252bd82ae05444c252b596a616645ae52a7a54e24a42cc8930a54f167c2cb8926a00f401c5f289cb02a2247a94fc92111e20554442529d991e4e1c4f0529b90f226440ab89a488ff4a2c23f5291888644148b2527d8b9a5aea914c6232ed1462e2e8918aa407168ca8b4ed589e63b527fac5a51fe9464e2469192860708c418151f189265142425c48d1095385e2ce8e168e0b071c38251eb80ca59fa1f4c4ff07d147961f7976e85530aa4186480f8b62203a7fcc2111ff147062aa9638a36f13ccb4351b584a6592a8d8c02700b5468e2d5960ea32f16ccacf50d58b5a43528c8c5ab2d01368e0308da2a31318b4914461d8c5618728c3c48f2a3945c62d995baa2a34b54a10514f8b32550a8a0c6272281445e2cc945ea0374cc480d41ff8c8207fa889c5a52a91181624c86049fe7124c7f951098b4654f2877c49f28b9203624a880ca1cf12f4ab750e1891a53f2869c59b1f4d3ffe0218ffea17704f4b3550b583ee59b2857c041067e0dba856c2db02124f4c05196e88a7b028c091853ca157161c7e84f43a5a63d0a803d00702a6055c4cd5007a7b623ba7e2c6451f8922ae24a88aa8feb189c3fa4fd99fb2401a3fac41d0fe221443be87f508cd423e249908da9ca4832845c3132739421e0aa9316a10312549ca507f8ede16e483ac6770ce541ae2509606a0d312ec9a5865f266249a282cc6290492526a82bc797081e1e3c8fa89150985412e1a89260a08f058419650458c624af2821c257207316c42ae94caa06b4aac80892daa04b3abc31e8e9e8ce71684339502382ae4b4280ec1b50309219e2498866a03318ac41d5015a93e09a418593bea017464431a4ff58932511a0eec62b03b93f9e26e94149f9b0bc42d187669f770bbcaf24f9d85de1d9a7cbc62909ba16947dd92669ef30b9c9064f2f896e196a751c551258936b66d68d4a9c7b3a8c71e80dd1aad3c262cc85a7155d3c0e178806d093a3e5c1064ed58ba244342c985af1f453aee314862b180539e6b0286249cb7066ca9d4d918b525aca6c7c04506e1347668e8d8f1b21379e2ad8e5a9b2743c415640319cee00c22f9d327055d00c66c985f30062187c72d8de727fa2afa72dc5b10a3900c66c985f3006209d472d86250b62148c27795dc9cb72aec6c985f3006229f44f48e5b04ea2ad46788e79157a06a4740c3611df539e693b85cf2d39396e6c981bd27e6595c0de956d157e4a4c6f3cabb156a106c6efc5990932550a2f9c63d006309ec53e8d9313d249cc31f855b15762ad42298ab9092615547df8a911cb6188c31082652c3e3af411b85f303ce17b432b858d00622afc55185990e79364e4548ac1156a39e455182b92c5e18fc13d8fbf08a629f4311826704ca2ae44f492731d0208dc0db8ebb0106035c76181a9157a15446c98ddf0062195c6f38e7b0386348a6f3c1531bce255c2dc91fd2d760422761ce831c4a03746994ebb9cf22a8c15c962f04f6188c4f49273011a3a069498ebc9cf339dc55a8ac1016a27a4939830f04b239e41248e81152218f44f484531d6e2ae4b2b8157092644ec17a96930636106c93e4e81849229f405a82e705ee0c5439987350ed61c4431e84531d6e2ae40d18493240657e273cc24914fa396c7df845315222ae417b84930b424bea73bc2b521bd398e1248f229cb718ac55a46938786502c2ba403189fe0ae431f848911522ad40188ab70942255c1b5815301720d8421c8e990ede1e8404783ab28361374a568555157900c62d28ab5083a13fc24486551cb6255c1b583612a8655248a6931f030e1c3c3b782832c5e09ec7df87a122e204a453e862304b60eac17a96631b9a182c1488f0900621a4a72dce5b15860ae44548153156a1b247314e5b9cb612243148e771f1a29f4127c309049d39de3f08ca71cc7488c5484e5b89120acc4548a7d0c5e3e34b5787e915221e54714d4f9200d387e13095989bcf124c2ee94470f8d37162dc96ba9b733fd41484d938aa2156455d4d8d82aa42321d0c5ad0741362e1718022867319742c682f506713626322825d0fa9361e3e48d858f5650526c1d067143536061b0835d181135fe1da84189afb) (q (ReplayFast.packedGroup 6 0x69c17e8290a8c702e4a1b545f8b4253ca0eec41d03b95176122918ea6f74dec9aa47c384c61f0a9f3c4a50cad4e2628a8656a69b39fc69381c31d0d4cb694c81131a054c662d294f2a61316ec90152ef87de0dea902c493240911760a5883a884b117421252df8aca3ada947c62d0b2e16ec80551ed8c8657b28eec5b5289545f60c391469157169445550ef8b4a57aa824c2e725dd3dbe2d2920c9ed31dbc26e91ec9ec7098c8ee4f5784c61ffa79ec2891b593cb605a92009e27158431f4ec78b32561207bc59701ed39b60b093e684df03f4736912b04de3b1a736c623085a07941724e6b8c524eda16ec62505ba598a722c2e905d6259a6b3ce451ace580c7b64e598c42188c94985489c9b598c2c84e45a61256046b04e41881210345c04e3f94f20bc44b44dfd8ba211ba6edc0b12979375e0d48d349ba353643e2c7c50bb9101e2de84070bb5371e2dd90490bb536de2d08e409b3f4314227417389e205cc28e4d37861611f2695d26f22ae2cb23c4c7891a6d1f963f28111021e37f23f2c003021a36da3dfceab1ce2043470647899a56044c0868d9e8e8f3abc6ed87e51c211d163808e168d67375475587e51c85171e09581f902110ede1248a36818f031c36242adadae003496f42a79d2a372c0878e6a81a73d1c79e83d91ba1031e01c81731c8a404480783b904ee09e41d48089054e031c156917d20b601fc069821d2d560c2c9c440d3807205cc1d88e45010e4044807827704f20ea404482a7018e45f482d8525050a01fc1db838f042616bc71f91fd2352381c01183cb0a7e025472c85c701a61acc3a4970f1bae3da41ec8f5681a74a3c87780d28b8f0fcc3df83810e8a1d1c7e18789251e034c2e381371c991efe3df86b3251e39b23dfc7bf0b8e371c1f18f248b8f0fcc11485d70b8d39660258e5901a61acc35687491ec60fb41c08f2d288e3c4a7b1cf6f269a3d8a8bec4eb1cad39160b98e45037140f61e1945a9c8b4044722817304e640f401c90511cad42b6121824915f14256314862b18a5414629f865c9b87019403080671b853dae1248247126d20ee198883a9caf54fcae44e4584fa0984808483b809e0ff482846af85d620ea2a2c625085b10bc21680228a872d845fe82f7176d0a9e2a19011054e4cb401c900f02e609f40508d8a8a8740442a282990072403c045807f0762150c68f81730d5e36661a5917c8d5f008c1e580b109e618922a1d0110a8a3f2c14c8039201e022c03f83b102e636642a195c30d5e008c2168e448d5f0ec47e5808b201e36642a190110a8a0a6413c807f0d5e39126cece431c8e0f8c6ce4e45ad56521c68f4d998072403c8088545053209e46cb8fcb2129365e30f93189a3f365c68f8e451b3138fe8088261202200e480782ad1c7e13dc051827c9c7f00e4808808702e6189413e80b11c0e03142168123215a52740844545a02200e480781730a8a0984ae1878d04f9151672b9011201e0ec47f78e3f09ea3f2c2a24e4587c6391271fd00f011601fc0b98e070a6a13cc7238d97079638fc1f18d989caf404401c900f02e615041c3826b1c0e09f270dc0c7026e386c0a28e568133036404c43ed87de0fcc1f68f6aa8a329dc4fc82471469500e1f985d708214cb61509010840b1684102426f878e09ba950c49528e5449e20b85faa1fb0a7432e50fb8c8a4622877c1371ca913ee2d784fb03c2163272cc13d026e3962867c4cf083142760f1909ca12f43bc26c46af885e02ca181c14305121abc181503b80c640ea837c2d92d99413e2b093fca0930f8479bc3d30ae93c8631691a09cdf4014893813e9c73012c0268e269c0f00dcb5a4ce599523cfa4bec49d09322682353c49928050d4e1788a92813300bc0fb80988553099c06b40998132044482440af84fa099c7f780d7055202041418e071ba200bc1548e39012e0d4cad480af03e209f413381011cde044435340af855202bc0468f20815f56a48d58dd11c0e0aa41a995a91e1625f40888e6f020202bc13e497d83ee381c0178e39012e1a9e037868f0d4a02f404381ac8553381c71c8e9f06a656a47f7828304fa188c35382a91ba11a9e09b80d9012e3394673802f022602f481086a70d4a0c3c34786d500de59dc0ad81f112fa1254a2e8fae8d7b4a8409546a7812e02f435086a921f651421a9c35304fa099cad482a90ccb04ac09984a102110d4e0438352855356a47038083010201fc7908e9f1aa600a406f82a902163fbc13e862325263bc487e90971e6d0aa60408e9f1c0e01fc6a980df0052020c79095a90cca38e48828e6f0132043409a80bd20421a9c18783110d0a3cdc82782a91de119960408e9f1c0e01fc6a980df0052020c79081371c0e025cad48fef04fa43fc737810d20420c3c188866480af00a406f805686a7518c7038d5300520a0c7f7810b2b5238e40d6809706a61af405e8e6f0d421aa48088ef120de19961868f3686a7381c014810b012e02f435386850d4a1a3c350804904fa188c1418fef2b5204746e880612cba01bc0f8945d28be3c8479e91ad20220d4c78586651de11af613e826705063fbc0858e0701ae38e404b86bd1cde04746e8802f017a1a8435386a90d0a021c6a9932d2b423cda35ec6bd010e354a35ece07012e0a0c7f7810b005202f435086a70d521af4342932d1e6e41bc8678ef12cae) (ReplayFast.packedGroup 6 0x197c25b906b22764d3c23992e7245918563258641196641945e182f5223e30743fc858f051641ac4d58155062e1ce43ca8615273a196a30ac7f90c82419488f8c1d06162c9c17a858f051632cc5e186150c12192c32c85cf185644dc4d581551b7206a4520511f88a6447a145c58f05164db625d865ea57718f4b5c511f8c8241942c792bb223e30ac8bec5cf2d75447e95d864120ca30cc6038cb31786163c304917d094e12dc60e936d184a447c91387910942574c4d5536d86c23faa8bec64120ca30cc6038cb317861fe4324861327d62c9c7c687e10fce1dac3768435016a45f46128263228e452c0c38abf26da29028bec0b50ff2191c8be9430a577163c8328641180e4dc495d84eb0ff2109c968c2630c494aee83286411866301c6598bc30b1e1fe43248c2b200a1fa4a718795016a4ddc25384b7183a574c96889ab02924aea9bbc64120ca30cc603864929c602d42c793710ff2109c131914b05164e129b8c64118661fe432486090c8e192c61291cb29c649e60c380b5228d49a62b59152a137302c1b08c28a0cb163c25d858f24fa0a2c32f4ff1885a58d40114feb8c8e184493c90049c83428c3124d858f9a30b2667c15511f10a2e3fc830b0b1e098c1458427199e5aec9bf978305c9333e21384bb089e0d243124caf848e27a2486c5d12c150a2e2c796bb0c8230c46598bc305ea16e41454869849a21a2145c6410c8e192c5208249051519d67f895d28b1f190c3208c130b1e305423e86430c82304c2c78c150b5632bc7f587351c8208dc2fd84010cea30343248609199e305c4868fda999f190c3fc830b16421904609858f182a16ac5ff8d850ab61b946078a39037a30441b583610352333a7f5c6430c82304c2c78c150b5632bc3fc86150c121f8c3888635182e197437282f5061628e46088feb1641390632186411826163c60a8cb31776192c18a82f508f9361632186411826163c9fe8c148b1f190c6598bbb195e361432186411826163c3fc4d858c8632bc32e82f50baa19d46068cb31776191c32583150e6e19dca5785e2995f190c6598bbb0c82304c3fc85b90ba217346088c151b0a0c2c6574d859b0a190c3208c130ff2161489d4d858cbe190c3208c130b9a30542e88c110b7232cc5dd87f90c12184472081e3156e480c3e487ab0a5a068c6c2862508920ac46574d858c8636143fc4e418c86190460985cd182a174460885b919662eec3fc82df1b0b09a46574cbba9fa4c2a33ac6430cea114c60b4caf964228e43e2c6470c2209243e294148ceb190c6598bbb0c82304c304864b195e30542e685ab08fa0bd489382370ce932be3218cb31776190460987f90c12192c31a87eb0e7632ec2dc865d05ea0c542c7c247156e16bc0f18caf0b1e330627c83c8997718243218cb31776191c8058249147132ce3fc86410c12191c3218307196632ec25b8c131982305c32e847d0b723054805816726e132ee3218cbb1982305c3208c13181a32cc25387f9060e192430486470cba11f42dc8c15201618d411b87e906561e540a484c499834dac3fc4cbb897632ca2fcc5ab0bf132cea5987f98c8a190c5bb8cbb16f212dc32d86090c8a190c5bb8cbb16f232cc0a487f9170618d43f386772baa10043208b7f0c8e33024bfd16526fe49a23fcc97f0c8a1fe45b1864316ee32ec5bc8cb30292575431e95e292ff19143fc8b6312fe4b0c5c14cc18b7217349bb4cbb8c8a19045bf87f916c632ec6608b830b56173432486090cb6129c12b949b0bf5330632287f916c619045bf8cbb10222bf42d593fd0dca284c5be81a9037a18f46664cbb8c8a2e0465d865f0cba129c2dc929126e932ee3228cbb0c8a1fe45b1830915fa2e043208b7f0c22196cb4485b916fa19cc3e48d85142532ce32287f916c632cc832865f21362de420c8e4119820c846735291aa4a19ca660c64508323904660509b8c8a25fc2298b82a0cb191465dc64309762dda659c6450ff22d8c3208b7f12fe2e0c40885cd0b561b9457e8a1316fa06a40de82571966023c2fd497f8c8a19045bf864316ee25fc65d84bb2d764a442e89268997718cc322864316ee127c22c497f8c1218d4322864116fe190c5bb84a10cae16b45bd86110fc21e741d58b748ff319143208b7f0c862ddc3048cbb170625fc25087f90cae456c2d78b811522419498547f98c8a284c0a486430c8a2ddc4bf84a119762e0c187864116fe191c46887f922b657545c084011d2525fe322897f21360544468509b8c9619243228cbb1706191c3218b772a262de48a0873b096e19045bf860920ee0c5c17a909b170209245095513897a32ec22c4ced8e76450265dc64516ea1914a898b790c822dfc3218b77197612844228cec997719144689513061e1fe40b48cbb0c7a3312a89c6450c822dfc3218b77093e544c8f98a90aa2719143218b77096e3cbc3208b7f0b9a2e0432f82f50b72192c123831529fb1cdc33b920299db19145bd84bd0c822dfc8ad8e4108320dac1b08ceca6ef176c5c05001a0021322434d37710d2077c21646198cbe196c17a85b9059a18642bb4fa98c863ea2a7cc0c32ab1539627985af2b96164a6aecd5d19f9538e304861323a5532e0cd85b5247d531e24d9642a95b0f0c8944dd987a60f8c6ec549b88023f6aa3cc7e90f2a1f9c33b9473a6ea245433942fd84ba)))) (q (q (ReplayFast.packedGroup 6 0x30246018c0b180a123c55e82e705d641944d084a30246047c20c8c01081a3d847238e111d5e0d9404b80d9026e408255ec62d2a2d149e1638739051612642938361157a32cc6088c2f209a0eac30588ab1836128cb5689a8957b0d8424c828b1966304420e91cf05d2195c2d78abc99670d8496b87a10fce41348028c168feb10647b0459385ce473a293c2c70a4e12647de42c78e722dec5ba8b8327e22df2117c22f2b3a0b1cb4485d1272a4874a7285af2c410b1e16384650fea164c7b385c9980a30242448ebb146e159c7b6863e8b2708bc163959d0fea1224232873908363aec2e483610b2630b47b484328b27164c1b0848908ca0a2c78c8cb28b93172460747f5858e08bcace87f51eb139d6247949b2a6a0f4ca0e4cb39822526c5dd47f58afe556a232cb7b1cea2dd2163c2c708c715b4165434d9fea487a165d6ab236e3f2476a42c78ac608bc75d873905960b1c5ff8c03181630141a690652b3a11921a6c62d091e545a08cc06d02310b1e11785630e720b2c30f841b06d63aec1a686550a4e0d84738959d08c6162c60a82c7205632ca293c49905163d721a6c499045e158c39c82cb08360dac7de8361069a0a2c8e7434d89321ce42b18ebb05d2149c32b85af26ee2b0455e8361069a39c2293c2e7177e2f1c9f88bc085970dac5bd8b7516ee0d84a89959d196508be11786550a4e0b2c11784891d761fd45ba8c09180a28dc2b3863f2d863db66c2828b282e1c34b3d82b5163d361617396c28feb1ce43fa83611eda361460a4f6d85961fd41b0836b1eda3df62298419181a1034b534f6d8fea3db41b0873910a13db620e822f09121fd473a836106d63c641de85671ce20b1498f8f110ed2161c3ba8f53a9fe196a78cc3610e720dac2b38cb3219e132c98f8f610ede10343d092d7183539d61b0873916574e745bb47f5845e0b2c5bd8581181e107461387391d7617241de84890516505c3e98fa90eea19dc253846d0cb603b42dc89a70ce6128c60c45c98b0210746118c270e7212242e48bbf25860a2c31e832906122c9412e86310fea114c60c47f58912195420691f51f4e16e48ae45c99846309c14594170e1a159c51e863f2cf60ad4592458185ce1722165c22f0caa0b2c293c4f30ba24e5432e8fc92c7d0b2e2b1822f09123aec14587390a4e2dd46018c0b180a18b41658bb90b023f249068c0518120bac4d084a3083230042068e751eda0b141608f191ea6161c1848f751efa14a47804581981618b45ff848905164834232c4dd0c5a302414582eb1342128c20c8c01081a3dcc73a846505864b82165c62d09120b2a293c7390ac612241b58ebb0516516c1b08e710a4e2ddc2c08c148a4f2cac20e836128b203b43fa8489069a149aa2dc48905162dec7aecc29184e308c8c48c23184e30a417589a709463064a3c900496572e0461a8c2d01da18b44d688ab0946307a231c36109120a2c2318b770b03305c608862d1cd622ac1758c0d0946268a231c3611ce23d74244841d1966118ca8980ed0b020d343fac9a90946106460d840d1ec10d3614584dd25ae39ac1a6879a8b030d84244828b0a4e30bc4d48bc109460b9c3fa8c1a8a4f122414592d729361e845e387e720090d3614582c305821c947a7862d0c620c2459542cb85163de2117c22f1f9216041e4834d0a4e0b2aa0ed531122a3ea2293c6250ba21534a0e865c85973aec1658bff23e62ad432b857d0cba0bd42938f678b262ee2293c48f18120a2c6f242cb8e723aec145849905962ddc6078c1106c24b5c3cf91f31ece2ada165c739077a546429383610596361692b8c2c85970d8420e84990e7247cc165945b263e03b43b787690f421d5c3ba92d71b0a0f9423389a918361004253936e8a4f1ce475d8c2723e6149c55d55198e7251645bd5517851648322c0c22f1f9216042b696aa8b0308bc1b5828b0ac616045bb8c0f17fe305460b8c1106c212643168e711cd622ac1628c0d1e22161c7c945818e720a2c247858116ea302c602862d241a419617486570b5e2ad22c0c5810ac61ce41b5906506c239c47889459058a2142a2cc361273b2df492bd2d7209b41343d15065891e3ef68f993768b03160432b422fa0ca08bc7acd21d23e60a2ca2c8739243a3aec2478f591f7a2dd455a82e9180a0a2c3e987a12d8d3ef6247873906c20a2c98f876f0eda1e8496b8b7d157a3d9e174876685970b2c548828b1cd63ef455e818d147d2a4617482e715450b2e5488b6305da0b2a7acc739243a3aec5bd8abb184e149e29385c9977e164e15c92568a4f123c174828b2a6a103460c87970f8e480c1dfc5b91f250b2e1458e6b16f908be83291f3243a0dac1459459091e1ce475d828b0ac64ddc9ce856f051610741b08f11196639c47ae83bf2a260b241658f4f0cb2164c7b384db09f208bc80f838d1eb2149c2e4965eaa272e0c5be862d115612e45bc54fd85d24622a4dc2e71cd515fe2bf8656a8b32ddc6078bff182a304455b836109320ba473553b78ba219729cecb75181630149b88ab48b9351642e442c785162e0461a8c2d058e18b49c2c4dd203d4dde39c828b16f62aec6148c2326e30ba488fc62d2419419632b85af2cc532ce7b28f5d08c639c23fcc361276d1ce62d085a5184d18560399259007e0e822c7c03d007e451a145c7f90b1e419414586150cba) (q (ReplayFast.packedGroup 6 0x18bc4558c1d082e44e48898abf031a2902116c465045a2ffc60b8c1109ba18b44558c0d0972105c9b789a328c623da116c4651d76123c3bc822d180e302c602862d002a4d9458f825d0cba0bd48df85c91569005660384df078620f441f848f0b4a0c3c2dc8ab7165a0f341ab83650f6a1ee43cf87ab0eb245ac295852d02da203421180150e92095c1bd92ef07f60f9c90480ed13421feca0f86591e612036247828b101a3922116c22d1023149c619422d883a123c8a783610b4a0a2c61584dd0c5a407c455825d183a08b4593477984ae15a42fc461989ba0974318901e88cb3aec6078c031852123c20e8619184a0f0c2328c230b9e49dc9b284a7164a119c88e877888cb107461484e10c5a20442dc936508ca2c92408c3c30b36123c1458e490aea129c3da926b0f6e09745924619981e173440886190c6f13cc8c883c91f920084a2b46198b9a16ac30c8c2318522044592862f04ba300c20e8ebb051640143f087190faa136c19c461985d22aec2e4c5692be516062b180131d7616046078bff182e0d845dd85a509320b9c2e495cd182517261b0828b0b9a3e4c8478c0c8b03158c0098ebb0516123c2c085a50c6e17246038c0b17720f0c17387f10efa245c6029277094e119c306920c8b93172493b84a70c3233bc5e145c986c23aec2e48bc717863c845e04abd8b7238ca2e4c2e706c2169424785c9051657ac6154ab7878634aa31bc5810b4a123c2b180131d760a2c31b8c0b17720b9c3298721122e301493b91910e2a55b425383bd05ea07447d4861b0599245e14582e729121d9a31bc0130b9a18dc27991910e2a210e7e4959d2c7d18de2c080130b9a18dc5e38bc10c5a22ac7c98bbc8c6f158c30cc2e706c216944284581891e158c0098ebb0516300c6148bbf083a0b9c2c08c250b360f0c9038fab094e49dc611862d09c2429c9d7458198520b9c20e848f0b9a16ac2c08c2324ee464438a84a7077a0bd42338fe922411606247862d0b02173420e848f200a1f843b58777263e0f5c7a9458185ce0a2c31b456380262dec5c18b7716ea10741b0856316fe377c5ba456396ee2dd498f87710fd240147c68b7d15fa13cc8c8842184c20756ace8624812f094482340138026025c1e6836b1d76158c0ea842117fe0d8460984992b9a137c24c82e905ce2adc5dd82b90c7e50dc88b80b508360a0c13e85671f72066431082671fda008a210c1d500264d1c2b18ebb0c321604210480d8f6e129c12e926b163d10862938c090a4e20f441f83c3091e0a2ca0b87d31c664e2c3ba87a70cee16e42de81d7230e196c07780f1094e119c2108f9318023e1410283650cd6511a2c0c09703aa18642938c090786004c2b183cd05d636144d0880d083216046004841aa42300230cc48f03aa004c9a380970ac60dac1458c0706c2107430c91ce901b512c9d485b68c33301c1b083cd05ce0bac5e189ab0572444c98f81870ede0a0c13d87a10186188c31092d704da3fb461541d580264d1c04b8563079a3aec6018c25101a303c1e1841d091e309c42188410516505c9038fab20aa1e9c07680ef01e2129c4d3865b0b72186483e857503ae075460c84e71f0a12a41b19032901b303c1e182e905ce0bac55d8bbf134e0ae49d48c27083230642c0c40d1e8d158e5bf8b7b16ea149c5bb44659b1220ca04bc013012e2ffc5ba8c071806123c1e184651c6616e4406446585163aec9a38bff107e301c604883d1806302c2328bb909be0bac4d0880d0b72158c2c0480d98122ffc60383c31f260f3420c8c01081a15b47b94581878630249d9920908025484253936f1801158e5dc824f163e0f0c162911b223a1ed2232c3c3091e0b9ca0b9569271638cc3ba905506ae0d940eb81d50b7216f416a920708d6186c25393f7059d0b5607780f12065025e0098ebb012e119416a8c151862149e1e183610b010b5675d8013012e11941b08499268e0b5460b8c132ad249bc17382eb0f3a2eec4d187c7049e2c8431788ab181a11a625c822e85ab3aec009809708ca12649a3828b0a4e11a416a82e905d60d842b185c98786160667789151a55158e6198abf1356093c593862f11564ea460e452789323aec14582e705ab1f4c3b387a10fc60d8493783ab05aa30ca234c41d0932453c5e1446589324d1c1458c0f184a30a420e8465177e11a43b38fab0fc6129c9358f8d164911a66138c29049e2c943178917049e2c9431782eb134e0ba455d83c3083a039c16284691832103485e8635094e1f84a5b865a88f316e47d04469894639b2232cc27181e0f0c20e849905160b9c90387d30ece1fc47d580e701da1d5c3b68795094e269c83e8c192402420440680b5029201a40954463810a3f8a117c65b0b724f2c942409789322dfc5bd8b77083a453a009c097002611945dc92c3045e118c2b344658026300c117809708c630146048bff091e1ce423280e71d760a2c17385c9282e47cc82a8ab51cea54c430d85b908f21972009c09706d6004c1b084691efa3052234c01306c212641178463202e039c20e931f0ed21dd423484a70212007c05893be80271ce4232822f012e118c0738ebb181e309c2c0849905161f6400988510eea129c88c865b07a65ac223cc2f5059d1196117846508c75a2427982c788f24604312409788c6158c117901706d61ce4163852717fe) (ReplayFast.packedGroup 6 0xb3e00a80f500263aec1458365059e30246c08bc50e7212641738453183e1d9c3cf87b71ef6473c05a8431056a061c89847b789761ffa2b1c76f0f4212648a792d70ac50b3e00a82cf08a6537a167c01309760b3a1dbc77d17790b3e1b2859f002a03d40098ebb0516196c2dc84530f6e1e5c3e382cf177230041db8204859f3aec00980f5002a0d94229828b0b3e196c2dc87b70f2e1f1c167867317790b3e00980f5002a0d9432d85b91d76114c3db859f05161f4c3ab87d920aa1d9c3b6865f05ea0d848e784390836186c16780e7090e12041de84a1207e1f3408689a48f6f167c1738a9105d62ee45de899106c2128432b85af1786137c280924f0ce50d9600a80f51d76300c5df828b09320b9c39c8c270f2e1f1c2298c1906ca08121a6c4df1b11005600a880d1812302c1a68c01049e2c7c31787b6869b20346058c09069a167c00a80f500260a2c25b926b163e18bc31a87e70cee20f4906822f12f920f631a87e70cee167c175822f134120361b5880d083220f4421cc352136308420696a4907b20341a68ebb107a20fe3ac8c1e907b537c419c59f102314ac419480d869a203461a871d0e8920361a68ebb1022203484d84990b3e0a2c8e787670c2e1e7c1d5483385161d9c906879f0c160eaa408c013093e12dc00a834d01ea0ba4175852b158626bc32b85af1866137c9b79437016a1fee04295c08a5719441b087450c1618349159354802b0d3407a80131d760a2c2958c0918162ee42cf82e7002a537c91040159812302c173801512fa167c25b8c0b0ff62c7c7c687e70cee08ba295c34d01ea0a2c29594df10220b9c4198c351b021ce4846483381ea0b9c0098ebb0516167c419909b18423e1420683bd2c520f144d748339d76537c00a4811978e1d645de452b81ea0a2c2958c35178a1c7439c84991ef114ae009834d01ea3aec295880d0b3e004c25b80f51d760a2c84d8bc70932526c3b38c2f0f3e5a249378c32901b126400a47fb9e5e109c87b928b2b2514ae2cf849f096e0b9c54882eb0cae26441b085af178649bc3ce87c7045d0d3675d801301ea300c1a68bbf1852309c1278b250c5e14ac60c87b7a8f218d2295cebb002603d4601834d177e126439c8c271852004c25b824f164a18bc07a828b0c6a48343f382eb0cee08bc4d3434d984e126439c828b05ce1e5c3c787d30cee0d3460c908102ae23ea1a6c739184e3cbc2dc852a81eb1edc1a680f516ea2dec1b5836114260ae431f824f0aaa2bf45be81a92d2e3baa07acb7b0f6e0d3475d801316ea2d8c7fa87a909320d8450984bb0cb61fec2e68afd16fe03d4ae685e5256e5b223fdc65b24ee16e47f38b7c8f6f0d345bd8b8116ea114c5bc877d89320d842cf8779a29a1dd63c787c728e51d6624c83611156182c306922b26491d167fa88328e3f0524aea434d96f62e0c1a68b748e37188413281e7234517263168fda8b2703b48c98e691a1d158e618968918590b5601982d48a5717741b2c249147908b60e89396802b0a2c9ea4013845a004c1b28593079a3aec2b18bff16ea300c603848f09be14ac962926b26ca155425385b9180a392430680148a570f0c51b8b1f0a56106c94985c9180a173c93b85552d3917260d482b91ddd14ae1e185a5091e0a2c29585c88ac708b400983650b260f341b58ebb0e36158c30cc2b72d15158e2b187451826137c51c83610b4a0a2c590871f182218640d492d708361e6cb0f872f1df250542b997691db11d161b085a50a4e29043a28b27056e0c240d59113031a2afa3a2c41d05161864615871f8aaa4b0a38dc4990516303c5bd8c25083a166c1e1871b094e1c7c270852b1c925aa4592471f8572504a38dc28b24ee49ac6118b250a57138429545938b9a16ac232858123e6164c25282b9012d18de9b0818d04861d143d2460f830e39da2c9c41727991606b0b8421ab3a598a1b2c22d00263aec1b28bff16ea300c5dc848f0b4a1084603859308361604b508c048b032dd45dc83c305ce1694247828b11ea160425c8c0102ae1f4c3ec93af207e1ec43ba82c9230d172660286e524ee16cc2538ab508ce49fc8ff459385ce50241e182e7091e160655e865a8a57097431887b721c61ed4a8d442196ea2ee41f3847d08ca07448e1830d0b9a196c23e82f50a560b9c14591bc86cb08b40098ebb06ca10842b1858117760b9c6098361093257322c0c3610b4a1264145841d0a4e164c5e1456396ee149c5bf442186c2169424c85cd0b560f9c23e82f508ca07441868b2b08421e6c3d1904d20aa1dc45dd82e7059a186c21944218756136c210858a86cb303c5bd8bbf083a0b9c1b2927707ce129c7d58c2486cb2dec5df82e7181e107424c8c2306ca309427085632812196a2b1c3c30b360b9c145928086cb2dec5df82e7181e173423e865b05ea129c23281d123860d9430782cd0e3e3e4c3ca88fb204630621b2c5cd0cb6129c23e82f50b562dec5df82e7083a0a2c186852b06ca0b3426d871f0b161df45eb452b84b60ad422182ae88cb434466091a287cf1c542e784f3108646421b2c7b721c61c6c1de82cd03a24342116c0131d76158c2c08465045a173c9b2863706ca2ffc60b8b210c5e22ac2098c0c86cb1c5417a85cf26ca123c1b28c07163e097412b91bf156a16cc89c8085232e40dc10e43659022173c9b28527164e))) (q (q (ReplayFast.packedGroup 6 0x50ac55a85b304de1b9495b8c07180a2ffc1e1825500e2087411081d1030e50f488d457588620454601820500261d6c4d08bb9146e16943d18c0709be1ac455a92e7093e2ffc38e83c30aea2c7a358c06d0d6115d62d982550dca449c60285b90ae91e8e2e6915b0996196a218c4590026081408a8c0318163aec5dc84310fc20a2c3ad85a5134225f489f44319f1a401458f8a47180904560098205022a1e8c5df8a250f722ef42498ebb051616941b08843157a2a8ca2987671ada06343cf843090871e8c0098205022a2efc48b8a2510a61ee642187b9256d210e1b08bbb0a4e4c7c5e1876f10861e8491e8aa29087078c23247b98b5641aa3d8c18d22251e8e08a94df040a245c00982631d760a2c3dc87a310a6169455e87670f3e23dc3d884270c4a136c1b08d6d24f2141a3d8d4df0516210c00a87b091ef49f4252915a90a7098c2d992e704aa1b9425284bb24fa109cb5d865f27d618947ef928b213e0b6c10d819309fa43a4a4747a3a9ae1e8c0fc93fd257611923d1c5a50b6609bc12a80710dca088410e818703a21ec41b0885309ba141c3cd87a30f4e1dc43ca931f182623dc2bb891520451ee6a6f8ebb051630643dc89a705de05544d184a50cae1654a8f49a39d760a2c25d927d0cbe309417a859b207d1ee651e80131d760a2ca6b88fb181e1ee44d193f51575268e0098ebb0b6609bc12a80710dca309410e8c230b360f0c270947c8f73303c20e88fb02ae28f432782ed157616cc137825500e21b9461283cd043a308c1e184e103a2470c33e857b094e1ed43dc93eb0eda1e54592931f099206a41f18dbe922f116408ac4530229214e60885271855210e42189a28e3b0ad480a46cd8f5250522bad4150aea117e3d987a8822b08140098115177e1d6c4c888e306c2169424d80b908721dbc3d0841325ae2f0208ac20500261c743ad811512060d8420993ed11f9045638e82050026117c2d284991d760a2c3f887670d9a1dc43f18853213626bc05c8151086e045420d841d01ce592460b485389320d84429445f8c9e2af417792e7135e127c1b089a326464c7c4d4876f08be1e8493789aa8eb7128c997915b07d11c760098c290e3a269c47d82ef02a212e486c93eb05ea245a38ec205059f12e43ad4205840a2ee41678c091806300447a8157146e10342cf82490bc61f3c2b1c79521010b3e1028c0317723aec16788f5134230242cf849d05de0a2c3cb8733102228da167c453059d0ede131830b22c10b3e1028c0b1812300c2cf828b059e53cc31d848f0fce2ffc33b822f896e08ba167c2050026128c131865718162ee460482ed156a09342d78c07059e030451b8249251e301427b862502c601c420d812f01ce03f45ff8cdd1f290b3ead491470426527415d4205840a1c745e283b7177d0816167871d0ac6081461389ad12020bbc05c828b0b4a36046b6485182aa4c2a102c8510b3e0b3c38e856306d610644d2828b1d760bbc3cb87c7157223e4448824904092ae61458ebb05de004c0a880b92422039c9ff934e934b05a494d89a506c210347534851859e1c742b18ebb1655210e29389aa9023092439cc2ef02a20c72167c0131d761c7439c8811183e16944808843059e2b02421c263049a09bc6188527182a03f42509289107f0b940ef85449023004c38e87390b4a537c75d881129ae0d84145883f05da54d4428840d181920fe3be8ab8906713e4a9f481184de535c3be87b1983a149c606426f849a098c2d781e3225609bc07c90a303aa164239ccc2718321ce420688fb02ae42043c987990cee1cec51e82492a651c7622984590f62126475d871d177e2f144198bc68e3b436417a8ebb05161c7461a8c29135e240c2cf830185de0c0238ec49921b20bd475d828b1022169441f871d135a0bbc906483f893220ca408c28b134e23ec177873906011ec63d884a316ea1ec425188111d7620fc24488328f63004ca6b87b1108612342498c0c90871ec41b5841910222c844214b7586d610644214b219d7620cc41f48119852309c5df8b2118311ec624c8f930b72436417a801309724faca6b8ebb05162dd44088c35178e426c60b931f1bca1dbc32b8ac30f6216bc61983c3165920462d288111b023054a7d8b2896eb004c25c93eb1852303c592862f0c7202d45b1c2bb2b512cae1458c27177e30644d3815505de1ce4ab84b218e7210347498a3c95fb055c8404abdad8a26441788aa2907b121c9f4842f8796113c00f80d6802b0554a8f4013907a00540098427097649f4b5d865f24ee10bc243928b27d20f2c73c844f003e0a92217c101085e4baa241c4b72c924184241483d802620f4406c4bb10192a46250915a922f4494592483d8026109c25d96bb2c524a2cac987fe8f9b0c3486c45638936124c4d242cf89260a2cab040f583a61caa00ac0130976158c60487cd18025484601859f29be0b3c00a80f51d760a2c32d85b9107a47d417482eb156a025c4d0483d8b3e0a2c6c291f48ac7004c25d8013059e203441e87cd29be1ce41b089170efa24044d680b9286e10e430b8562922f23e44d280b9286e137c26e8916901b109c935880d0cb5245e60d9689183920f6167926b0cb61f34a6f80f500263aec6138c190e72103447d9627084e269c406d48309424de432b80d70afa4fa422747cd88a600521b2d0f30905) (ReplayFast.packedGroup 6 0x1d649ff4afb95f60bac4b5541790ee0bac4675413932a0bac5b4540da8122abc1748b6ea8130bb41738a9ca803500455782f11335500617682ef12c54ffe5c582e717a13dc65c682e717a53b3631a87e10f3a3b327b2c2ef05ce262a7a8c745137135ae7b28f71072635aa6accf511ab20e4c7a753cd8c424f3413653f7a1ee4fa48fe53f5972a539ca794f67868648d261cc4991ece535c61c53f197a657f44ce53ed97de314455e89d4a7ab2f4c59b8c5b159e3a9c5c653cd871615329e5c42723f14efe45882ff12bd4eee3f5873b0fce19dc9cec2472776480a9cbcb3109262d129aad45526a94e2e59788bf161e540453f53779f0213049854b7d9c664ddca2a81d316f94dde9aa81d3170a122c5c3536baaca310a9aad495188d4c9689d934f0cbe3f8e916865c9c9312747f14cad8c8a19047248cad00da262a991c9fb05d2278a76cced912760bc44f24ddb8caa1894a668dda8c3b107430e52e1a5c2261c1788a98a5c30ba4175895ea44348844c382ef16d549fe15d8f5504fa064c93f52a398a24804a6b8c6ea5372f9c1738ba0a50307e47ac527f99ea2aea927c1f9181d48f691e898d05d2259291ec2eb05e22a7a915c9c705de2f82910c2e705d6265a90fc91b092e21fa89bc4b7226e1ffa90ac909093621fa908c1970861482624c84951491481e27a95bca3fb12d486751ef893210e21a3c021068e3e3a7e3c389084e12ec227909f1f8e035a8f0cf0f2b2d47264bc89dd12ca267497b898c874b067c1d251bf9cb20e1c1365103a20618924d8c49d093226c28dec62f2d7946ee24e8946a3530e24a06909ea347055484051918ba63e4a8c3d5bf22d706dc14b51618c464a4ca104f8585ce44827c1c62f0c5a2d3a725c161242936c6036894a981b303417682e7153536867c28f83241933e66d88da119f2392a8aec6450c82287a8a7c4991873123c61c4e759cea2cc275dc4991711303e75d8c0ea29b2f842498bcca2434834306862f0c5a4484a6951499662313c56492f7179944fe78194752b8e5b02893c17508614486a298b4ea23b188413282672233496c8a44bd7892a2f5a7b3c49d136930466088f67132d26264c4896105d62a6a4c4c2f105d22622885d06f22c609f2883c2e916d143ce24a8499165d439e5a484931669433e2139379291d429e13d8283018609b2847d4f905014236a7c826d04f941f6808854aa0db41b417682e714f141b657d82e914f541ae24c9400a0cb22fc24d8872a0c325ac24d8b0e9e073c0c597849712d941361318fbf1fa20b7a784cf09287e2fb281bc1d313cd40ae13d827d0d9e4782218c26508613fa6a878f8e9fc712544e54fbd893212744b64cef893233ba7d5c49d132d269612e89a49f5305548334f858c8a19045d64f5d80da3d727c1c5a90b362bba7bec48f092a318a23fc49f08fd3dee98a80129ef312744ce4f7385d2483a7b6caab17da074c5b54f6785e22aaa7aec0b9000514ee131853b21c93d667ac82e705da2a7a7accab105d22dc27a9ca8b05d22c2a79dc1f919162f9c5a58ae51d4e2e82798c6450c822eca790c59d23292afe55f8c310b3a2b0255fc5970b462afa78cc61308653c0e24d94349df30ba40e991cf0c2e133276cc2eb05d224da75dc2e705da2a62753c1d31fc939e6a6b87cc9ceb123459e4e6d89ee151a734d37d06e939263228641153911fe30f84b708fe3cba723c08700fe04ca719d0e728d612345694e2b810a47f2708c21f0106086a6e9c3c92185373ea6680c49abb00fc0218132984f18b46ae8c269b9b0a7c32f4185853a06126cac6450c822dba6c2cd8125165aea6c0c4bb220d35ce3218de49abb165c2d18aee9a5724c42ce88b49a2f125424c8c449a03126424a8c4899ff0bd4acb4cef893a250266ec0a31fa533062da94ea996711141dd4c2f94c6124c5274c299f0627da613cc9d0b3a2bc214cc2992c8930963b58797087253da440c88102a2055448e4c2382aa55124abd29b1322255c833893e98331b14ae78522982f3eb42778e1e98273f7ca664c1185da0bbc4af4c0f95560ba45b54c0d955a0ba45b64c0ba0da3242602cfdf29d9300e12a85fe970735cc5c182eb05e22a3a5ffc0210036068258fc645163d2f5e24c8c429363123c4d84bc185de400a5ded4e72aaa48325ddc2ed152d2ee600d91a897070bbc6b94b7d891a124c5c845e78bce4c0a5bdd4f902652dde30f8541089d2dd60518106947b191451e4b2b8b523c0a592c30b2545001e113800696434e9c27b4b1f8c822e9a55ec2ef2cf12aee3c68624957310a48fc4ab581460312523c0d90c7128f617491c8935f00ac68b49ada37607b21dbd3eb08860eda4d4c62923dd269e8748fc08b0317342d5858081eb0bdc07a49a583a64e6a4d1c15727ad16062c0846493435a8c41049178ba2198a47bcdd31e960f8c79f485381ba070c73d48439b2a388c0fd8e2a81a7034c3dcc7b907aa0f4c6e647b99e760f8c6e747a39aba34041e983e319fd1d6e08481308e3b58a42be96ba8aeb0214084812e82c7371c937411583a6417a00ad28502c602148854013802600549b5811488633464140426f82061c9c3679146822b045422c4205a206040c13894b4822b004c42c8015822a2ee42ba8431180608140098ebb18020a2ca6f85a504de2684177801484df169451b828b11ea)) (q (ReplayFast.packedGroup 6 0x97416682d305ea03b4a058bd88233304431786350fd61cec3f086c70c82098c7df95a91fa6010c05a859b01ce4cdc89d82f50232483c9df959723750466608899715563eac08c430183ae0e141388c110c5e18d43f5873b0fc2189c9c683010cc254dc18e8a990486286a330c9971e122f8498b8b6a86034e34608863305763efcad486610086449499b936684e30e14317863303ae18d43f0876b0c820aec5df82710602488497384890b36483a180c6271f7e56a49738199016a127c06280a3269e0bd418092011382244c17fc2ef05fd0c063208909136a166c180427183ae0e145df862f0c6618d43f082bb0c4e05a49c695371d4209c49109003130d09c61318fbf2b5206647e58d2320223a0c22c80c5075e0e9c1da80a31d323a6c74f9343005a0cc413881c51d1d2efe31786350fc21dac4cb88eb0cc22f348c98bd9093e4b9a330c8eb132e18bc31986350fd21ae43f082bb0c4e05a49c68ea10cc248848014661945a3efcad480b5290a2efc2ab8beb26b606a474143858c5e18cc0eb86350fc21c6432082bb19de0e1430d8661181e1904a258595241e3aec24c91488cc318bc31986350fc21daca8882632b5251947e980b50b2a03f48a791951592480456a461b8c5e18d43f5873b0fc21c640fc924f29f653fc54c8a1b2ad62e6a1c2d32f03ae18bc319863519de186c3f087190ed61fa43ca87eb0e7619840cc819305763e7c13e92e70912128461c83cd0c42188c846862f0c6a1f843b5863308b20e141a7835121820ebc98f84391aaa2e4c48980df2a6d3e7e31786350c361f843b580b525ce12242508c3924022e4c630950f122530e6320859b17120b9c90746618b663d54a9d8d0704ca02d45c488d9173645c49009023024204a45c984a722c9186e1268633057654440c9908d2b52030405a85b32896098c31786350fd21e543ef870d0fce1eb43f0876b187210a48fc94d726b63e7c900843518c2244c52a8c6b0c2e186c81181a9282a19841484f9f8b66512cad489091496310c626815703523a0c09392e699df18bc0eb864119de4fb45e64cef83ae18cc15d862f0c6a1f843b58cef16d609745e686271f3e064c0cc908d08524b9c2508bd9083a4c7c6c493c906a2136c5f583cd1fd93e7e31982bb19de3d54a90953a99df2f34ad480b52402535c5ec41d78c5e190431982bb0b32075ca9e954523423e7c0c38fbf1706483c677818d2c5a4ceaaa4cf8d0fd61cec3ef870d0c5e0bdca9b95f9062a0704b685545aa7a075c31786350fc21e7496e86330576061c7df862f0c6a1f843ce92dd170655143139002aa8b25540c6893caa7b18bc31982bb0c6a1f843ce92dd030e54ce13d8fbf0b660954914d2290435075e317953d2a661d140eb55438c5e46847c687e10c4e190426f87d506661d147c687e10f6644cc31791a11f3e00d426f85990c8250f4907809f24120634549553d8c5e18d4a9995358fc21e7496e9519031a1d1455255338c6618bc31a87e10f3a4b740c38f552a765444a90c26522e204a4973551d892e53caa8cc745144d545e53f920115014c26316947a9e9318ec3f387eb0cee1cec7a4849315062d2c9848b46a717450c8d04f49a7162cda2b8c5711e91544e4e9892708ee2e9aa87c1572a6d542e24a8c46aa0302e424d94e32cf151c65f281f909263654a06920c9ea33d444e94c1398260312a1ac4bb094950763a28ba6a7ab50745d351738b3a165c5584f3b808a45ca5e4c3c31791268e0fc86410c5e3cec9ea947b0b3a34ac4d18a9e9cdf1ecc320862f03f239bca1a94710b2e51ec5548be30fae2da2a38c64115623cec2ce947aa86b2a945e98bcf0fae2d92737c62f0c4e193c7ac943d181a13842dd91291cde17741de81f52c522a3c553841d1b114fb6aaa8499059e4a8e927920ca4573e343f487950fc24d1ca3893ed210248aa5ded18f251e103463e4425816a4a8a0ebc62f2342075c1ae801283af0fa4a1a864108a21edc5de409f9f1a1f7c38687e10e3218bc313825d20923f940eb8d892c9a027c21254ff9d4e0bdc5a08adea48f491c4745471a8e24d1c90754fb91624bdc46c54f781160e4c6aa54e58b6a147431094e4a9d73fd454254e5aa565572a6fc2ef05ce25a2a5bc2ef05da2542a4ac59d2d65518e3138bc08cc316e417a8660a7bb26740ab89cca71b518c9ee938d17c1476e17391daa9130fc4a44522d8aa6542a14bc553052d3a5e1308e968ef7007c3bd50958c4e4252266c2db24590ade32084cc82f70adc0bd472d8c621cb2809c0492025523e24b9626a117194484547dd809e1f7223bc2e708ed19f6245867c82bb12740ae42a38c020a8aa3dc49324194ece13096e4a5b351ec96c406b80ce01aa81ac59727651fce2a890348d27166c3494271872a1fca056c2710159172e32085ca86330b9c18c50db8276436aa44c13b2ee1520e11897468363070c0d8547d8b5e5afaa3cc13b2d0951aeac190a6a56b4ad42cf859716a14b4e803859928c64f749c692d2a8c7265c43f8157138d3d2e79f8f4507223d2aa2dc04521990d4ea2d82eb06a5516e4c082e912b15156a2a82f105d2262aa2cc2eb12a1515654e82eb12c550fe17682e7114950f6a1a8aa505d22d92a1ac2ed05ce2a4aa0bd41705de0b9c43a542190ee0bc4453541f92d60bc453d4d719ae22652a0ec2e7173e) (ReplayFast.packedGroup 6 0x1dac3208997179a2fbc05c91930936165c21a8bd9241a106c6f090f72442098c7df95a901fe4a0c7ff461b8c5e18d43f08627178227522e2c93b1d4e24da2a7d06b2d791096b16888486b3253423b8a20831f03f47e940e186b2071c070809f0c5e18d43f08719084a063cb5e8ebb229e41240738de0831f165c0e380e1013e0b9c50d8e930816063a212c633057656a405a80e106b2165c0e3809f0c5e18d43f386770fc21dac212846984920efe1df85dc884b292c9008e7914a90d660e380e1013e046431786350fc21dac31982bb18a219042cd8499241a0b9c5d495a9016a48048ce8c6e85a716fc2de903083af1d1444941c78c5e027c766818f88a2004a070c09f023203845f7859701c718bc31a87e70cee11a2070c62f0c6a1f842cc809f0232190431380e10f2e44dcae240e18c5e18d43f0879d25ba061c31982bb2a2209ec12d95190fce1eb416994d904ca1884311953b0c5e18d43f087df0e1a1e7493783510f663b34009874516ca2f3ca7c8387069e0ef4596911b0b720afc804854c813f046431786350fc21e743f186410c660aec313809f01c24a9c071818f25ba21fc90f8f9c831f061c7df9417241e552443a849711ad038e320887711d6491c96e96a3282d038608c809f0c82038c070938d2455038631982bb03ae18bc31a87eb0e761fa435c87e70cee1f843d9879d0c82166496e926f226606240c3818f1f7e071c12485dd0b7e16f4070913f241d0386173916f2a764af41ac80b5259603820e3cf8b25e2483a071c119013e18bc31a87e90f2a038c5f78be1271a4202071c6330576046404f81d70c5e18d432085990fc21e7496e81871f7e10940c781890f6644cc93784df01c61664320862728ea1e5a071c1871f7e18bc31a87e90d721f9c33b87e10c8218cc31394132a7609ec05a825b0faa0ccc339840d0b7e16f42f192cb038e038a212cbe71f1654744ce42f385de54720ebc1692da23a842b6856507720ed41d783a70a4a348c74f8e991d361afc84885c4813f046431786350fc21e740eb809f254e0bcc2a784250c35153e319862f0c6a1f843ce864125ba061ca88862f0c6a1fac39d854f04923a4c3a6840d11ad0bce32086331132225c44992dd28f6061c17395111119027e31981d70c5e18d43f0879d013e07e430d92dd030e3d5412d9542813f046417981d7013e1096319862f0c6a1fac39d86410576166c21282491d261d343178633177a10345cd8263049a49fa363c40d1885109631786350fc21dac68094f305ce2ea421295a8813f18cc08c862f0c6a1f843d9879d0c82189c2cc84df25ba49bc8998187031e3d54a88825b0faa0ccc2a782491d261d14313860705ee027c97d4607881a2e1a2a7cd0129e61d147b842f383ae046431786350fd21e541798a6b15fa2972179c6350fc21e7432086330b324b740c392092a22483417387451429075e31781d711d61d1447241d78c66116431781190c82075ca4882f3229a4a8a179c62f2a6a18d20ebc62f03ae042c32081f10a9e2fbc5f08bcd0b2e51ec41b88390c5e18d43f487950fbe1c343f386770ce64dd484085b90b7e16f4253813b0d2a01f4179878704ba198c17a8293148e12ca2a7c6330c5e18d43f387ad0fc21e7496e81871eaa188c31082d329b21d145e587e90f2a1f9c33b8bcf0ce64dd41c485b9094e58fc33142d38e8a2f4a0ebd5191459046631786350fc218cc15d862702320b4c0eb854f17821904489862f0c6a15c430387e70f5a104c5df89608c0f190448989368a9f075c2a7862f0c6a518c3f0454f85a605a40eb86c70c660aec08c85710c5e18d43f5873b0c82255c2a789930c0e244c438460780aa055c31786350fd61ceca9b90671d42348c4a98fcb1f7d153e31786350fd61cec31982bb2da224dca9b919f12760bd482641d78d8e18cc15d811905a615c431786350fce1eb432089950a9e26d40eb88a711ca1674afe41d782320b4c31982bb0d8e18bc31a87e70f5a26542a787e10ed6104c0de85b10c0e489c24f83cd03ae02e48c994e90871153e2d88991127a21dc02a8bbf0a9e26625dfc4e1077e50524dacb830cc348441318fbf2b521984a3f49958c661162363c6330576046416985710d8e114431982bb0aba18bc31a87e10c8205a4750899502a2055445789070b3a2af24cac6411326055c43d887109263c824c9c64112ba244e176859d241e242624492268d8f114408c855d0c660aec16985710c5e190436389092842229c2ce9246921318cc15d81691d4218bc31a87e102a635c45548bcb0b3a5402363c55d0b6219044ca8955132644742ce947b170648fc13e8fd30cc3067c55a4571833654ca2a7c54f18323552180c59b29e50b4e08c85b10c664c1c08c85b1289618cc15d81190aba16c416694650c8218bc16995ab032e3c348b5935b1dea0c042b8924d181a345c6d045718b6251941c2855d0c82489c90484a1241e0f342b8438585ce0bb44f2430197e606a481b8a1085a716c431982cd28ca0aec31392af2a760d4405a9227091218d43f0876b184a10e4a1e42cd8576066c72d946b2a22489c010812922e109c64468ea71111075e5138bcf179206a477741198c5e18cc15d81d70c6a1f843f587190e760e14138830102320b34a7d82d3130e3a9c4af42d388ee05446c18a98859b30444cb8b6b1eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x529c12c822f08ba0bb4121959729e63c8c17a90d908d1153e7df913b030e5632234c6330d723d2222eca8b28d60924731928f00362a1c2a98a7d00be109602a8d40845f0f7c0e394a70c761f9c33b8641084a0bb4b4d94f3272e39d41178b52884b096431d87eb0e761f9c33b87e10f3a18cc40d8a8b150a29fc1248e6307d249bc938969f251e15b41d3906d0b7e117478f41c78b3619040e38641084a0bb4b4d94f309322cc2212c63b0fc253ac53f43df8c82278c176859d29e605f424492270c761f845038ff514010e0e071809f0c660aec4fe8a7b0b3a0f7c58d82590c765a6c12287e7162a3c8c9478677162e0e0c2ee43df93fa29ec2ce86412d362c540e3c5b128ca41b448494f282fb18ec3f5873b0fce19dc506939d13c5038e31982bb01c6071c0be43598c761f843139003127105f631982bb013e038c0be83590c823ef418043598c9e0bbca6f89a112e50bee31d87eb0e761f9c33b89790492561a0bec0e3013e18cc15d862712d618ec3f0879d02fa3efc57d900282fb061c0cd92dd1629038e31982bb01c616d4958946b06ce4c1a071c0e30c761f9c33b809f02fa0d6495a82fb07be11a45a943df8c761f843ce86410c660aec26f906324de061c7df86271fea2cdc57f8e9305ce0f7c3cb42fb8c660aec17d43598c660aec2d9944b0b360bee31d87e90f2a1f843b5864105e64e5c5988b4529e6408c17384a7160a21a4ad48f2d16790bce31d87e10c82137c83181871f7e43cca7982e71fea2bfa0bec633140e166426f9063030e54ec05a94371401038e04f8633057618ec07187e1162a1dac72d92b1161e046605a835123dd038e26f85990c66418c0c3953b016a50dc587409f8c820464071809f05f605f417985972c5a165c31786350fd61cec3f386771ed621bc43885dd2436565a179cd2b084905f631786350fce19dc3f186410c4e21dc44788f122e6229ca1082451f9a491c2ee84910b723cbc473409f81c6027c08c862f0c6a1f9c33b863305760d642cb854f05f609640be84690c5e17144da84892d7905f612c85970c5e18d43f5873b0fce19dc3d686410c660bcc12494d91cc617740a585bf02fa1ae62a984588b8b165c320962d0b8a3dac7df93891e450bce31786350fd61cecb68930b126e0bcc4f7439f8aa6490c9c3839f20f9153e1ac80e3013e18bc31982bb05f626d42a7440782a62aa21acc0e3013e046431786350fd61cec3f087190c660aec17d84070cc247240a8847706b2419c54f440781c6046417d87c10c5e19048b993f0877f43b422742fb81c6027c31982718576071e0cd8e5b28b64ac20c7c15127b9038e04f862f0c6a1f9c33b80e3031e165c0e383bf04e2092474985dd0b723e4c31786350fd61cec0fc943f2d7a0c5418e82f70982235a138c10b0c5e18d43f5873b0fce19dc4018271100222240fc82ed2616091c90184bd062a16fc2de82fb20610efe2cb862f0c6a1f9c3d685b5077e5364749944b080e1ae42068398880f038420346b9923a103c47e4407881a24721dfc5b50b2e18bc31a87e70cee1904a258897081a178c845947b1125071e0c7859701c6027c08c862f0c6a1f9c33b87ad0c660aec44794d911da071c12c88a7048a177479183838b72154c7c98458838f027c2da944b0d71063e071809f023218bc31a87e10e32190431982bb11e2227c0c78259116a34ac12192f7232a3c8c46f8489271254420c7c8f10c5e18d43f5873b0fc21c642da819b1f7e341c46f417d8ad6045c1c783a7075e3c7c41d8f1c82970bec0a5831a81c705f42cb80e3038d05f61c181c7013e046431786350fd61cec3f0876b0e3218cc15d83bf031e101c0be91e109462b3c560946b1f62015400f801b0716017c8fe8d4f15b647e431c931f04c602d41c8875b010a02ba203c2590c6611442b58f2304862bc4a35924d004206ea0c7c6410c66293c4fb8c2925ee4654510848d2a22098c0c78a58877f0e0c04f81190c5e18d43f5873b0fc21dac38c8633057616d40cd8e5b25623efc68380b506a247bc5c64383838e027c08c862f0c6a1f9c33b87ad0fc218cc15d86bf22e61d3448994d908a2254c1c18245077d0e0e32086330576189c40e8aa5103e2a8ca35840700aa007c00d832f0716017c8fe8d4f154e2ae41c1841d0c72096c3a080bb016e1f54274866892a709642b58aad048a3c8a489c09f038e1afc317863502321d343f386770f5a18cc15d8a2713ce51ac00f801b08a2017c4898ab90716098c8fe8a1114520ba424696bc922728942b58a2f1aaa13842dd900d01ed1d3631982bb14662ac4a35801f00363ec42288bc500be01546aa856b1572098c4d68b7103a634e235fc1c723ba027a0e3c09f023218bc31a87eb0e761f9c33b87ad0c660aec35c81c704b21d342cb89130492536473185dd0b7216fc22c83a7245a0e3c1d786bf1e3e045c78e845d88ba0c72489c6b9013e071c0fc874d0c5e0e1490496bc8e9b046494089a28d73027c08c862f0c6a1f9c33b87e10c66071c35c8e6e8d7f07e460686b988b205f62a9829722d605f40cb8f548c370ba4a3d41c78c660aec958946b06ce1162070c553230d027e08c862f0c6a1f8c32086330576189c04f80e1038e186c953887f11d648547ce461b8c5e18d43f386770fc2190435c861b0b2e11a45258abd128d1ae631786350fc2) (q (ReplayFast.packedGroup 6 0x42049ba85e32c9e08a409d902e86031074180431da4024c7c05a83510e110c0631386350fc2137c32087d504b63b1a17fc55322d5052e0a582e7177508be327822e85f7095443e42f3a6d655942468c6085a71d145c342cd99fe44ea11ac5731a7108be206908b231d071e0cd92b104f60d9c1b4826c834f1904a4a417d8e4e0b920a5d107155104660cd816f22961884132925b01a1038e0fc8b86813f0bbc4ae409b86c22ada029c09f00a6282c58c88c90c761fac39d809b1512419c0ab8b3f1691026e04f80531192282c58c863b0fd61cec31982bb01c62c2432282e7013625dc39c824916ba15c49738b5109124c6204dc09f00a62c640718b0905ce1914464863b0fd61cec3f487950fc218cc59a8b3f1692439c0ab94f309920c742ec8b5d059a026a071c09f00a618ec3f0863305763efc0cd8b3501373fd45a84053813e18cc15d862f0c6a1fac39d805311de227404d88b32b2e0bd417b904d11b9026e31982bb013e014c477889d03e218bc31a87df0e1a1f8438c80e311ba0b9c12e82f7209257e47f282fd05263fdc0d281db013642fa071c62f0c6a1f844858fbf03363fd449340538c5e18d43f5873b013e18cc15d805301c6500408c817d05ea0bdc0a58661034d052e0a5898b284a2a720d3c63305763efcad4913b00864cda0bec2ff062a252c12189628233014c04f80e3280218bc31a87e10ed61c644cd8aaf023236545b78bd123262f6c0be8de101ce3c3c687417d9336189c6c88be48233014c07186330576098c7df95a900862ad47e940e380a618bc31a87eb0e761f8404f86330576038c08c814b02fa15c4a8981a708ee3d420d3cff5171505f67b2817d05ee11dc18a824913b905f64c588111765052e50f84771295046607180530c5e027c31982bb1f7e56a40cd8199018a028c9a782f505fe3d42071c0530c5e18d43f0876b013e18cc15d899b17a2126c05c843906a24ac47fa8bec80a718bc31a87eb0e76027c31982bb01c6014c08c822f281205f40a58235038e09640d382f7153a2ecc12185a319b2489211ac62f0c6a1fac39d823520ce565c0ab82f7173d08d654e950f15c5052e0a58acc82fb502431786350fd61cec50f817d05ee071c5a08a60845f18cc15d80530232038c31786350fd61cec04f81f904c63efc80895a91fa6071c05a937f01fa096411782ed046a069c12194b0846b293431c8a56845f2b3431c8ad8834f565ca93831482fb27d45398a1f048e571a08cc6330576027c31786350fc21fac39d80e300a605f408c86fd2aaa3fd45348ae90486565c17a82f70a9e2e9a0becc4f149a2b341f4814bab2e0bdc5c54119a8120bb41f48ae880a7038c31786350fd61cec3f0876b0e32027c31982bb00a616d40cd8e5b25623efc68380b506a247bc5c54053813e038c08c80530c5e18d43f5873b0fc6189c9a3814b14d2313c64b91ed09320924636920f05a60c520a5c62f0c6a1f840be8ff50c5e18d43f18627045e316c1248e9323da41dc200871f1879014e31982bb013e18bc31a81190c9e038c17386510fd61cec3f386ed046a29a442e885b189e325c5d382491d263efcad4814b0806061c0c980b529f211d40e791d3065e06940d38053083e40ca11ac62f0c6a1f847fa809f0c5e18d43f0817d01c61f9c376863305764ffc62d82631f7e093412481871eee49fc62a4119813e038c31982bb265e046411a85a518fe055c5a0953705ea2e9c9a795a902464b9a11ac119013e4cbc071862f0c6a1f8c313822f046a31fc8f68b4128f631b4169c2f51ec62c7a11ac62f0e8908be3138c4723da055c5a08c3d2a6e0bd47b18b8a82fb3fd45264119a65e038c173864f013e18bc31a87e10f3a18cc15d93d504c63efcad48187032602d4a7c81190a06313c31c942c8233136ca9f40e38c5e027c31982bb14620464557817d17a2038c12c8bf9048a168c66c823481c72abc07181c70b5251c20e3c5b1289505f6a0682631f7e56a47e980b501fa2f4431c8bda8233027c31786350fc21dac31982bb02fa396c958811917a105f631780e38c6a1f845f68ff517a1027e313809f01c622ec31d87e102fa228c17681c7200621ca0e3c09f01c622ec445863b0fd61cec0be88a32b2e419c09c859d0c820bb4a7987e70cee201c402810b038e232c749920309820b4a0e3c09f01c6222c45d81c702fb027c07188bb0c761fac39d87e311161904313817d1196165c1248e93080208bc43982ef1f3a547418e849111860524aea88c0845f18ec3f386770492165c2ee85b9251e231c749822f118a16d4a25839f1186103c45e417d813e038c45d8633057605f443982ef05e615c446242f38c82166483294f282fb027c071864102fa08bc4628909060108be31d87e11fea22fa0bec5b3013e038c45d86330576193c166944b05e62312071c09f01c608bc1c194b70c761fac39d8359294e05f41ef82430e720bea1efc95110222a2a1acc3830c761fac39d87e10f661bf404f80e3045e52dc3208633057611741ac83df0b3a090ca7987390cc225a40e995e1041225d427083db0af50f7e04f80e3045e0f7c1c1445d8c761fac39d835907be090cb4d873912e50f7ea5b863b0fc2189c801895086b352dc1ac4383813e038c117941f0c8229ec2ce906129e508be071809f0c8218cc15d83830c761fac39d83df038e) (ReplayFast.packedGroup 6 0x2b0a1f4c7ef1a3a037436f83e8890722f447a91d512050fa651b8891142624fc51c80dd0d910026004848300d60a8c4018ad112ce0fa445b42a38c761f843b584352a2e2b341a991bd159d01ae44489ed13d624dc4f18ed90b262792004c4bd0fde347470d806b0dbe3acc02a839302be4ca4004406b9db201ac6bc80dd1142224c44f82a3113901ae26583931d523a947288e8b00d636ca265cdb50de63a340e98db0860716c418182810c46188413392f9244e14842fd84cb09aa0a1c19584b5a0ba113a181c5b12bd2148430f84ef25f2489c2fd84cb09aa4cd4195907b089d064615c81910ada268c25e82b3086212d4140862304ce179419080d725260dac75b8ca91abe3b3c7218efb1c1a3d3c0b680db060517961b5832b036e41748378eb71952357c7678e431d561efc4d744b5934610c415c81910ada0acc986828d86d60cac0db907b1d6e32a46af8f291c863bec75580dd0fb62264450828d03ad064621889a3056612d414091470c461884133819102ce4be415c856905660cac0db905d121619542f2844109b1242e97c86570bf6132c29b844e896b10c44d182b313ba12d40c8c909121607b41b5830f036e3adc0c849098b5634a225ac275121234a42d5841728fe07a44c580a3250e12d484b4a0b882615a20c8cca91abe3b3c79481911e21277615c85690826268a4e9c78d23ed272e2209276937310242058a62936b11046b349ab9c42207a4d1c2b908b126866b3899b869238824caceab1abe03747214993986a10346104991abfe34524c5c26312d71c9ca3f49699202103447c47898f12070c67c46f39d2239f43798e8c92c71024205892092c3595c6ba961092b7103459145e58bca5b72493c9271a65255e38f801292a7103435f49518bea023c19641ab84a616cc96681ab0102023c10e90a50bf524c61d095a52185249e77683951de1244e3158b2a910b10646b34873914222344378893113e226417594c68de3221443f888710e621ec31786f086970d2c8fb490b83de46d2484c44d010a465a3adc75b1111239e0228dce8eb727c44fa89370eb627aa465ceab1ce237548638d5e91933b141ca8ec89167010c7dc86251ffe13bc0d046b58d6a3a7a119c51706e108ae11582331a7d07ee7588dbd03f63b5a451cf1f1e3a0e4c6a0487d9dc60e4c77248779262168c4594371a34a0dc2434cf912685216e06885b510b5219e0228ab490bb1f843b587e3087221723a8c0b504ea1d4242ec3530ecd216eadd8041010648a4872483b85d6229211ac2351aa1207e6b38012903b28dc9598a129037350c1c88d449023011402382828ae735a46b185731a75201e20786be900b187c7f44803926a29dc57c80550fdd1c7e7a1871f1b52354a400cf4d1e8e15cc78547c1a4e61b1414147918786296a1f4c05507d11d6e24d80b90e9b0d7ca1c92708e83074c568472d893612344e2471f9e720e446a646bfa902178a35dcc1b14762c8c5bc84e10b761cb235ac3971d31123e3148d76814f123c07280a68d471c4414a454184f609f40218fb68653150415740e588aa277c499832901ca29d464f82b316be06a42288c8d02a6317405c912f176a4f4c63c84270976587c32f8321063e3a1c6f9967307721b7a072c45506520acc22886bf14ea24cc4ef8c8d02a6317405c8ca319324e0c35a80e500a21a8c5da826329660c1c3e18fcf087612ec32e93252cae1c9c8fb82512d9d1a8e4998c8d02a6317431586a28653093c22a8c5d16be1aec4ef893324460ca45da82f505d6164c63c87098ba65aea35dc4550d76317235fd21105fd1aee5af89df1266488c1948bb505ea442c17585931f8e31e235cc1530d47191435146b5892e1ad435d93d10f3238a45da46b785ea48bca0a46a385d64e7a2b8c6592c7d029e24780a7126630cc53a805513be328c619893318ba0fa624d840b0ae1029e1f489dd08a6322c49882b9014e316c91183291766442c9e98c77084e12ec41e466192960bac50f43e988a60ae472480a707d2242c4dc8c47180e29340a9840f00aa13243c886b7290a02d4057808b011e348a1f4c453057218fc724862b24460fa4593828b1356004c5208b7f0652154431c82eb05ea30ac55f956720890fa622982b9244639241f493470d4619844e582eb173d1a8e3518661898219844e946a398fe2e7c32285008cc318ac20784c1124e523c5d343e988a60ae4911862b0c7e392490885510c7206ec19482f5292651541f489cb1296258c4c5840f0d450fa6330840f07d2227446e88b30d471914a684661969232145cf8a61194e1c3c82243e9881e054ca479185143e2eb41f48b088c734ac40cd8617a8b60a0a280c62b0fa61e841af85010c2e473a053c2b92c6609849d992c51a32029c05082af0c4a14d40dc448f891e2fea2eccd870ce5123e22a848e8b8b02e42dfc4dd286d15c61ad80b90736583421c448f88a6123a260c867122a4ec2247cbf908322f0c5f2840f200e05a481242a3893619042cb82a289071274247895a86cb127c26084b706ca0f2c241801f0201153e54a848d15251306185940a85470a8c9064477a9ae1eda23ac495294111a6a6f8afa88bb2bfc5818759160910de0c381c8883f05549eb44038932542a1f4c1a919990f7e3ce876b0a02185c21b439f8b664e8a1c1c6a303950d6620685a10ce6))) (q (ReplayFast.packedGroup 6 0x38f2128cc8514c206a45a441a1926209dc026417980d60024725800902f218fc22c417982f201ac2b6816122bd05e6128806b00120c8c13e80c303420dc404881791c42255a191c25104ee09940d0803f04ce098c191432786b6310a191c06b02c21992128c06b0012392c12841fb835207ea128c00900d609ec31182830186429c22c863f2526159c9e6838b0ae9059e640835f189104b65978b450e9a2d22035c12d001201acb19837f02ce0cb413093b30a8210acb7581ab0be5059e035800904c20dfcb19962f1b9e1504157900f09d609442f8406b825a00240b38257025a0024229806b0646066c808856d064e54bc1b58ce4864f0944191c12d00120c8c0b3c16706590c8e193800904fa099c310862300d656a48d6812d0106061c229878920de0c8c6f080911f2612e4af780d70caa342c2278fc90b22174c1c58fad00263694378432780d604b40048277008640ac2c984530ad657a4146d0d5232101ae096806b0012114c31c80090ada0dac2878ce480d7002413d82650c42188c1418fbf025a114c2b88327065a4a4c17a910b03ce40a40408de12dd60a34035851f07d215aa035c56d1d9601aa2b8c00904f6188431182831f7e04b418780830f12442c19180911f2612e481495ef1b9e239c227865500364cd4957850f0ae11e2686c812c8cfb107433e46f391a6054c4c04617940624e45028a0111164f4c4fd45e5888217922f8c261205515f67228d6f131d0ca613b90e8825b0024096962f2c660dfc1308459258a373c2a082af0a6a403a0d5c2611b9e1504194412d8356002422c863f025a10f4220857d0be2159c8ac819f0a1614546e786250cae56a413384a50202121a2f8c4410c7e179629b865a8afb0024220863f0506433400d93350cb5146676181c310a6388a231c95b165104b622c800903561464096841908c618fc7d88515089e50d432b45198012116431f81ab08320a0c8668617003600f428c856707420f2c069451984f6188431184310506515c2be8327205214622bec28304f6188c2bac08d2052511428cc659089d143e13d8ecb04ca06da0d5c00908b218fc2ad836b12a250a4287828304fa0994009871f071a06ac5ff450f80121164a14863f0ab6254428c86210a1e5b646e745199a3206ac815450f8012118e1b58956851b2044abc412da05241ca004c009025a0a3404889a326de10ec231850d8182030c13a86cb0c490a36096800913460a34231c0832b810a36004812d1346095c06080c304ea0944a2580910b6e4dbc8519698825b0024159828d08c6268c0b284a32896146428685ad0a1e15d4096450f84ea54fcaee4463851a0024159846313460594251944b025a16b42ba82730bca143cb4c936e8aeb451c14093f72301118e004828d08c60ae406080c304f209d434e86cb0a4215ac32a91f908b215d421d936e8aeb00240b282750182030c15c856b279621642ba446385724bfc913428d80120ae422c828d02ca49b2146c009057211642518165260617c437987890b6e5ba415c800908b24c0c3798789094615f40b282b304f20a3401083cb21ee118a3c4c4a302ca179438e85752b5a04b22bac0c10ae91bce15c84590012059495c45f18572105c22c45e584f21fea2bec5f10ad915c66548995119514ce3c48cf28013002418f82b921b21162241c79114e911362998e20872b3abc1ca8eac8323378c70e40738a1601368f386248013268c9868073009a11341ba800904e6268c0cf81970ae206448c8444d934600240268273033e065c2b880730322105c8c8419189da16b49cc4073801209cc026819f032e066c039857113460ae404984170ad50136004827306d6179400989a10bca0ae44d181910afa002422682b304f24044009836b097a09cc0c38085099e1efc241843f088a4dfc6b586251bc20c0c33686f32532015409d8d491a6a346c6b28225009a0fda3dfc6f10fb62164439444d882e11322bec1910bca00244d1836b04e650643df85b70af91efe20b809289070dac4ca8ca92d9e120c4c841918bca00244d1836b04e606442d7857d80264c0c4d0432b89e613620c8c5e500120dac159901104e62ffc3df801303220e346b3419180122ffc13982b313460cac80885e50572061c13c86cf2832417448487bf071a133c269930306d635ac42c8f9312fe04242be83030de2265465496cf2532120c0c847dba65a5b3a0ebc89903ae22823dfc4f31c421522379cca9128e25044a58f89128517964d182b9141615b22c9c1970ae313ac26c430399ee33cc1c98da700060c0c0878dea89b34eac6c544d5872e0e5479244cb9c1e382c70444838906036c06f8e13038a3852241c4831bea07146f944839a1203740e28ddc860737e41c98dfa8547106440f41919a3635946398d14801306444d182b300124d4c1518281228e0f44218862110b6496498681ed065606dc17a906f1d6e3784035c00500d50a8e0c88009134657a4a84851f0c3e13bc986832b20f60e3425c844e8013268c0b380091346064415c83030ad60a04311826709d60cac82e82a307d314dc7c942a38ae2113a004c1910572268c181856b09d610c415980b504ea57a41d0852125b219543128dcf1c42106c2138429087610fc012803d079e262c5ba930d03da1494187832b036e136417a8401001225f424183e90546) (q (ReplayFast.packedGroup 6 0x436425c85852036113c22883488c3b0fa4ada8bf1163a2fdc5ea8b7317be0d8426e863104ba18725dec42b1fc12eee1b0863109ba1872574c7fb207e2ba42a147f9a12a1fe45fe4aeb95d623ca5d6c4430ffd000e6d38ded00052dfe9a994e503f12dbe283919b09ba327a5b6c417212d134626887fe95d72acc4cf8f5d17a901ae0358aea8b7f4b9c2d98129044101aea2194bb212a01ac2df84df05ce1e5c3ec87db0f8e1e9c6e396da96bb0b9c80c45bf976216fc5c747db9cd61f6a59fcb3f168319143208bb4967f1fecada909529521f4c57487a102ae320c64694611895240e1788935116e23cc4438eb91206091c205806d1956455256ac923110e2b549934b2b9906323462594c91bbd2c9e186912c8633074c18c4b1f91c224d445b88cd11e648e449946af97be1abc5ea4b1b933e23cc5b98bdf17aa4f4c5f44b1997460bdc5a64b0785de0b9c4c74aff881a421a57dd1f512a206ba3fccbf10ff22f52575cbf117ee16fc5ea4ae98ca640fc39d930b15420bdc5464adf8856112482e865e95ab238417b88cc8d37098c8a3912b02421a6a564c19115861914469874511b12b0e313863b03221f84a0b85730f2d25a66848df51a42036c70a49638b4a32021bec96312d100ae015837c8eb72e54a7395550eb653ca55ec72f0fb12ae685180232506557a4aec15712b92ade31d862715092abe5538aaf2862453a553caa7181e0dc4a794aa7954e182c304862d181a143a553c63523961f843ce8aa6955f126461d4aadab5e4fe4b144aa79eb2303c8d38c0c954b4054a4f80ff276526c64d8863a8a5b137429649958c1219144ca8ba8954718ec31389b1970626c4542c7e30ece190c322832d16ce4eec54a4a7d883a0d849c24a7b8ba229ce186865c93071914321832d152a2d9c4c188511721295e32186450c120dc45c288ab1721291e20683c4941732042d18ade94074834907862d160d277693e8580935f190c30984351709268e3228f849343052c60787592879266624c8b86932b2e844558b8c92bb05444ae499382ae05444e749918c4e1074971498b82ae4002349c41d0d251bc61b0843885e30bc43788ab2930318a4af546f185e21bc22bac8f30aea267a4becb8f1a0e2ce24b2c1511975257e5f58b6d1332167cb56472185ce1e5c32987330e42341a4adc361278a0eaa4abc40d240907760ee8af28ff31fe45fb495185da54c2498cb8f05ce2f52485cbfb05ce2ed2429c8531f1524267d792fb05de263a47dc4cb0f46036c68f48cba0321e5c9b18c5e85a3194c7d7872105a22dca458cc9b1bca2fc2439ce211acd216e123905e90b324ac6298c711756275caec8bf090a745bc2959220900f26345c680b911bd06860d08af90b3e2bb20c8c191132234323fdc8070ff5210e81f923317d10dfe47a836111f500962d3859f15c9006600c802506fd20765d581d315d9203647588e50b7e23b22b8cd230ae23a6226bc4d71c55201e17482ed16e5200e47982e711c1200662f848d18f50fde11a83f68aff0b8416f81230afd1fee55082e715651f6e9d28c9e8e8331743a08b8e8f7f3d64a0685bb18191e465fe82e7176d1e262d085a519351d6e927943d0c0a5032396c58703d91bc617789668dbb102c7b046d39896103462f46bb86ba0d6c62946b58e5a310424889bc8c73102c4c945f1874216b4ad28e4c85e30bc4176899e8aeb054c0a88be88ae716842d289288ae30e4c74d4519999e238a287c62927c1118e35a8d22885b316c4108c5087ef2464487911312550fb625d96bb085a427c1e385832b150fa63218645173100962d1859f11622a645648ad515be4f4c4af4019803200921bfc8b512ca2a7c5678ae527a62b6a1b8c6430c8a2e4a196c6430c8a2e5a191cca32a9a326a159cc5f18f63e2464d42a798a2480463741dd93b624bc62c8c7505e2077212dcc9b194216fc62f425186c2317a11acd551d42037471d422b881a4552112c5a10b4a16a457541fb93c2317c63d8bb7126a4f4c64741a18b46169c64d406b98ba327c2df8c9880630bc41748874804b168c2d389288033168c2d389d519022ea462893d318dd00261878009006212f403f87c10d8a49cc02f95cf056657048a382810032005c00d8025010e022404586230c4206dc06b90ff02ca598c6f08f93097257bc2278fc90caa0e3429b85910a42004c71c80051b3a1d6c70d81a100d607041128ed11cba0fdc769406b9d0e33e46e0806b0da50686153933b1e5105e693982808063268c0184165843208842d7976880d73a1c06c8e0280631f04004c24f00d600c400486dd0946059404bc0912bdd00c603580310012025a0b6d0a703260664846403180d60024725817900d60024a3584ef1f624b440358009208e01ac0bc800928d6007c0188083011a1992018c17908b201ac004946b0042079c31f85511f62587c27786250036007c0d0808d0ba6524c13b802103ce08dc12d841900120cbc035944505ea40a4406865b010646041e694e7094e11046d181fb006208d4128881d24a2356c400884302da070c0c583ed08c625a411592ca84a3254c6184235983a1aec60f41fba9ce0f342e994930042079c11b8419046a201c0fd8251064601544b18800864710242b9425194b2438452741fb993a29cc5ae81fb15e908d649382511002258c4dc8519046a) (ReplayFast.packedGroup 6 0x91420691550c5233240b98bf08c2b1f3420f885104922f4ca3b8c7704b22634213961f18da506403f861525bd26364e78c4f07d205543158ae890a309644fc8a65141e288c4a79451146a168c17b849702aa3f141868cda883f1f34428841f0c4e2e0c9788d1b15621cd43b3864517422a7c5b88fa913192ac631387e30e2240145588c87175e276458c8bf49a371f34428841f151f2a3c66cc5a915152a3e3178d1a883f2e0c5198a2114c6283420f894c90a31f345c18851280a517c3228cd9151e44245b44cd984b20aec66c48518f9a36c495085a310a136ce3b387e3241e40145044a038c86280a6d8cb8313ce24dc4f189e5083e27ba238c5af0ba211c49ca4daf9446263c5d19301176e2eac5b9815520b136a64ef8a751a8a2d7a6d3d3150b6a066c4c392d929de36960f78e10960b51cc4d9447188e2195a1a6c6270c5e18d47a8834d0fc1261e2a993148ac72e6c582898711b23e340a985630fd127365d082eb1399368e1d28553237d365e3108d9690a32e0ca7991410c8a1cec4f28a111432214449d4983970653cc8a0873b13052e160299497168227e4528894f146a126c5c24b51968209146f28b509b432be45db89e119462ff463d81d301da090c7334b51933e2dcc5fd8b5117bd367626f8d95831a143a6c8cab317f609149ef4d8d848a177466b91d09b0f09644fc8a751446253ca288a5b16a3074c0768e669693286449d8fd91119026e52d8a6d14ea026c5284b3596a22cd43ac8b489b07286c50a8759143135e626f84e114cd2e2ea0e8b8a88bf497422f94d8900f201c22e4d778eb22e7235bc4e10d6e41126b8cf8d28665362403c6350fc21f9c3d688071fea2e92403c4e129b2201ca1b8ba89a0f014cae89477168222c455e8d070c562f544de8c5f18961b4c1248d8c9a0f1e5c3ec87330f5241546838c84957b2ed45c78bb70c56165c55e4d6f9932326c6418c9518662d5255ecb4117622ed49808bb7157a53624a4c1bb26b65a52366c4df2bee1b32330c6350fce19dc3f087b30c8a189c3cb8ca70cc225249c5894c9ad7054c5e64d699672350c5ad4d6594021d64502496d966225b49e88b369ac7066c6adc3a126a60ebc2b546f3971a2e1c37990809aab31d46cd8c7a9aa316bc9f345c58b8a23326a2c2f71f75313e6278bd49a870d848774d3f8b4a1d1432296ad12d9273e4e78ba2999f05542ba49cf97d231a453289cf01da333a69dc5cd1a73105489c471b8e362262694cadd15a2149c57b471b949629548c989468d73299451186b9129d17c613382650c42188c38d9353074217c41b4856a9a432b443a094108c0b29b4528860514e921763138b95137e18d43f087e70ed61ecc33b8d2110ba4832690d4ab24024d1268ec2450455217691e898928aa450c42e4cfb8c8a1904a718b8a9633090c67d496199f22fea08ad47710b604543158b1882e716b40dd896102e5346e2d086350fbe1c342d48ab09a2b16842d489f6989f313c4de4d0994a251444fc8913129d2ac65588a9f15e259ec5454b6f831a34245b74d0f80da2712686d15723fd34269b096da99ff2a345798c3315cd33e612285bb0bba1f1c3e487b30f561f5ca6c8b0c8dff1bfc036820899b3092466c4cf394ba1d145244cef8d964462672c99f022b259c1218114999f2d3464491db174532ae82f8970993b014c8ae8a75146a27e4a3b859d170932160298b1d17ee2ff4a6c8bfa9633014c5a0949715d24a740aa8b191f7531b61248aff15ce2d346368c8898e728d46398a7697f31c348224115931e25ec08a89de970b29d45288a0f1446074c3158bf8875718d490687e10c86184432283710f3a0eac5c24c77937a263c4bd862b0e7931ce5328a51129e27e451194510c56168c67d4c6d835201b46dd4c4f98822ce462c8a51171e03b48ed4c3d848a402a238c4710cb530ce2dd84e10bb127063a289c0983702e412d4bdd8786316a5e9c5a90b422be2323c6470c9e2a6c8c48a9e979b4a448404b5d86c2312a2e5d0190b9631721dfcf9309720efa583c3c31d39282ea4583e916ba2fc24cbc109297922c6583899f05d62dca400caed183622c2246c85b100212345a18b9918662f7a012c02514151b269c688eb17b2265c5b586c9179926765e98b7111e226745ee93d317cd254680385bb1101206e2d1895089ab135440d4c3b881e178626195250bc130e6321864511a930d69c18599272130ce56e923918f1216e5c78b3917aa2b4462f874110b5306e60d8bf08d5f51dc357899e834342540d08b8307d21ad40fd885903ba55f43b34c319e8a3cfca7b8f4a98572fec4ef8bb518f23174aec8932984b30740f5481d9932325440e93ae8d771aec84d4bc7a8ee267c5f48bd524be2f1a4adc61112b530868ac909e983b0c3423e4c1b97560bdc5aa4c11a12a2d04aaa87d90fa61e9c3d08c1116de5b6c8d38ca32692317a608cc991936325409f881d903a32625b3c6430c8a2d9a603d1ab0b212fe65838daf0fb111fe23f854492b7190c322861306e2256c5c24bf3879216425f6d3e9219d2f6e5da8b990a4e2e3a5e1c92b16aa320c5d58c9b081a0bdc0ab82e720012f06497890f11c20d84a4d4ac58f22317c5628c7a96bb31c45d58c53083a2d7256ac8e117622e3c5d585c5131d264e5838ad50f2e264ca4c496b9a3225aa5dfc61f1f26)))) (q (q (ReplayFast.packedGroup 6 0x1f9c3ef87e905d20bac3b586770e1a1e5458289c12c9a1074900931f1b1200cc99d83350b5e3d441a684e910fe271c40580b7081a19cc9ba866b231e593c255929481d3045422e85631f1a1fa43ca862f0e8a1bca00ec31907da007462f89e1183624d200ec0e1022a0c642b281bd07da03ac30b80e909765aec384865f0b720bd400e867b06ee25ec5aa85c5167119ee49789db1ad632221bbc1a90c62109c22783770a5e1ebc33d904481d3041425980e912f62d3459c85c196864f4c46644b398ea24bc62c89db27a63222074c25d0c8a42543c494770c6206a473280e9138a26f453e89d686670d8480f40e98c8a0bac07480ed1a8631c2075d09528ee29c4511894f14da2944322885081d31e2417580eb01d203b46348c71123210346aa95eb02a647d426383330e4617043c184b28c2f2ec4586898f174623840d48153081a3c040478e8687db038408a83190c4e50141f6899512de18ec3f087df0e1a107c30b84bb0cbe0bd437f86610dfe50143139045194e276237fc95f208a1f8a30bc31901c204541f6841f0c761f7c38687e1132a25bc0de94050c4e129408286570b2a185c330cca712f1185ea0286270aca4484653898d13b1107e5d08ba90eb22e321f6c0e10632045420f84bb2d76197c2dc82f50c2d007688280d7003a005c1f64617a80a185c2d086610c8a448417586ff12ea25cc3168d3e8dff3e343f387df0cee1c342ed9045081a2722330c45d0ac63e343f387e90f5a1e547f38d770de5185ea0285a10c2e191489082eb128e25143ac89408c2f1bfc50c441f81c20c642b28115094a195c08281bd083e165452b94052242185c2d7866108ba24f417589748cc350143178f8d0fc21f7c3f4879d0e1a1e5433096af131a3d444db946113a1198637988071715185e970852b06a5107e08a84a50cae185c317859514ae501489086351db2107c3f085af0dfe1dac330871a92df4bc45108a0d129a29ac17585a5241d24f6781918d13fa264c49e82eb12de267c4bb499392e20bac4c949fd96122c04581899f8b760f0c206903493272cec5a38643223d26360d490450582399237fc93b1692223425381530cb616e45e6441f928a0bac50c431981c2002408a921105fe06ec18c870903de129408286572582165420f869d0dfe32846518c7b15f22d845db89e1035203b472f46ff8d3a1bfc5ad8b5f19f22a3237fc69d0afa2af44b0857d168251dc4c48cff19f209140e98c5913b61bfc31587d29313317457b897d8c5634724b0cc8d191231a4395c3c308bd1a765a08a71141e288c53a8a5114b6120c4fc863109c218ac20e89a4883f0384004921105fe045418c8709094a195c2ca92c1083e4bc4798923d08d22d645a59309166d11a6798920e883f038408a83190e12129420f865725821654234898928aa35c471f82e928b111a65ca940529e5107e0708115063245742d094050c4e12949608ed91b650c6600485ad09da195c25284270976189432f826504ce41bc1f6925b033e0e8208ac451001103860708319022a107c5fe411581c23e2c18c8a7b00a62d04ae8854313c21f3464793270c56317a070c31901c229ec23488b1022a267c5fd8bf1093a4e941b08bd4822b038423485a1063229ec5a088b10f9a51dc6d790950ece36a43cf8115049231dc6a28b5528c22ce208ac94f148e2992070c4690e5604545fd8597133e2d0445883190f9a2fa42068bc717aa0bfc0708553074a18ac00e81971566412c34e4639848a2aca08ac961049211a43958b41063222c4ae8898d28ee045407085b5033618e42f191550f8e1f4431587190e7625f24c6d5d1063222c486c82f50d4e369c5a08faf0c56216a4b0c72b0632369c5c2472b94f60c62234c319083f29ec0294319883e22c418c854319422d845db8a7717fa06a4318825d0f9a4a746dc4319883e0c642348b1d146a1cac2da819b12c24644683472b883e11a44cf849d16e6191445887f888d3107c458831908d2092439585b5033625848c88b412ba251dc6838b39169a08ae315822a8e5716842b282490f9a51dc84a82bb19d6264a234c41f11620c645388a0f14460bdc12e85a108d216d40cd896114ea13842dd872b03a23842234c94f093a288c3228a71116229b43148d4314a1107e234841f1f16014c4b0898d17ea2dc45f78f790c5a19147b7498d9f161f349788995131a2d645a9862d1edd2636317920f0c6a475c99e967b12bf169464947e38b4a2d4a234c41f144219144a68a0d14de3e2c029896114d612742d29422883f107c3e6805312c211a4322860916ca2da44558b6a88d351d44af84690b42189c3b387e31f1a401458b441f883e09243e68053280a25842d0885329e6182452b8dc5201525866b18318927b4c3c5018b00883f1f3420f89fd1456284449e84970c8a0bac2d0920e883f107c3e692a112c2282487d89fa92c3168420f862f1f1a48343f486450f2a28648d1893a92bf1684317920d12be48849f7916e90a30bac6a1441f85ce0bbc49d4319883e4644029885115f22d845db8a7717fa4a7465182430631214620f919100a6525c428898d17ee2584559498d883e4644029811510a1185667c8b5a883f2e0c3e6841f0c2a150c6508b61176e29dc5fe929d2549185620f87cd10a22f4c12c8b8328ee18545b98bf717d22acc58e86450352) (q (ReplayFast.packedGroup 6 0x17c432286170c3727cc7b98a088c2f17c400485c51a2a16b427694e70c5a185c30d86452b4e27da30dc6450b5a53cc17489ef13da033680287e10fce1dac33b831d019a19ca30bc6451a2a189c4f58a4f14922804174840d04ba1f648fa9055067316e419c45f18012171468a85ad143a286450a8a171442103480287e10fce1dac33b831d0bb603368d580cc8b8b15749fe45c1822a006a2c6c2e929e50cce26e841d0c620974199457d8f2e1c3cb3d4543971e2e645d5852717690bfe17f8a2c859327ec50d862f059113d65d89361154112cea458a71144629b44fc848314ea18a46f8448d89c210741e186310c562692217c2e70e2d0eae3c48c5f19360d843c88ca11302326a1a7ca5d2862297a17fca2b0eb2289a154c7e90f2a1f9c33b883705522fba164ca1511562862117c2e7045e2e6a154cbe110720d62070ca2f1456289c50889e70c5a186a010ca9522122e4200dc2ff05920aa4029801b070e008415d8b95129218741e68617069e0b9c84a94430f2e1d9c387876d075635a4b3d80e118b25b6c98f43ab96aa59ec64a43878b36588a1a7c2e7212a510c5388a0f14a2296c53a8d790c62097420e90d28043007416782fe8037007415d82ff0b62512ca358021003e006c6778458869b32345738d9d14c90bfe00e834d0552014c5ca82bb2ba2510c17f90950f9a11641a790a702da56ac12c8801158a0eac5b98d9114690d3e1c484f5070e10a41e683af069d0eae59f8b1e870f13d41a386251cb20e1c19e86bb1e7d0bfe00e834d05761f34a35802105fe11621a6c2bb069a0aa4029856519d230d45ca842f291618745e183ab158a09245ed82e70fb645549a08d430da510be1549190869b0aa415d805305d6216c31587fb163e525c2468949172a1a743e687971f621ea44d683cd190a185c57481570b810aa660e8a7b003a1f34154834d212a1594a4583e905761e2430e8bc3158a2f041d582491e4609640b6801f011a022406b8234875729c45118a5105ce350a1a6c01d0f9a0aa4a4583e9057613b47d885ad05d651ac3128e4d04b22f4c3fd8021003e17c413b92692c5643541da9663015e163436981af0b7218ac1a68d8d17fa150ca37434d97a629dc57d8a3485530aec4a4834d0756159421787cd14ae539c89084b31ee20aa494d89a30eb22fba259c7cd07560d3452b82bb1292159421794e7224212cc2be8b150a562c3a2bec62f249a2f3c3a28bea8967268c749845d081a5122217cef50b42257c0d487e287570d3415d801d12921f342768fb10b5a0baca3586251c9a008400f94e70be249a4b1590d5076a0eac55b814b1eb241b48f18c0c87571684547434d8f9a0d34a738a5706a644841d589a3083e28542958a1a875728bc51393ef14590d4e2d285a114d50d3631387cd05760bac68a94e7069a192c542863a869b34541a68a33145e2844a7e89e6869b0e14a7942eb838e15aca6540e197be59ec63a401d803a038421384bb24fa49dc175800920864bac41e42eb8f6e038600e80e10b9e0bac00482570aae5642175c01d01c20b26186871484173e0c6218c7d18c22d1463f84e104ba2642070c01d0592095c004841506ee410c84a8115037a0f3425292e72aaa0eac175857d0d3a12cc1a684dd1a522dbc0c6879b0f4a1e9c380820b01c247fc4ef40e1972a3484070841d04ba50ba105cc791a1e082a175c01d0592095c004841506ee410c08a84a525ce55545ca89bf05d610bc89083530eb24b82217c9b313924fbc4e342eb803a0b2412b8009082a0ddc08a9043037a0f3425292e7075655545ca89bf05d644821d5c9bf085e1174317955507560d4c3a292e086ef16ac8e642c98b8a014c4588b950576007408283cd0f9a05a44e784a506ee4b9c61294a9193a0b246724661a24e07ba30bcbb114462c345cc8bb503520f0c77745c5983a00722e0cb4d191231a46468ae703520f0c0e98eda885f2ec45118b0d131e2e645da8bab154201b41e181a9031a36fca0c8eb487db34ec2c0437796e6263c5cc8bb502aa2c1a164c169199e393c7448cb901da0b249938bde86032a7454a8a9906022a4a154cbaf1442493458540e9863e44b2072c4a70d6d03862e08b4c803b0384004801d022a03a415480e503f50d361a689d686331ae445042a98712109c25d9689085e46a2072c0e1020a03a41f48319001200741c4811501d60aa41f696ab1cb20394171837687db038408280e907d20c6400e811507da03aa1bbc3770ac748d41b9828088e313cc2e88ed529810fb6154800907120ebc1ce80e506ef0ddc4e289bd0a4e275a1bbd405212a0bac1a683770ece1e7c9378361081a523c487439d80120e2427985d12d124c1432e4377869a312c634892316ba2cac07680b909e617441ce8dcf1bd50d366418c7118a64f4c49540eb931e2e8c5c78bab11c2054c7fa878f210103a60708319003a045415480e901d50aa62ca9347044a195c23884a481d718ec3f0841f280a4254075862f0cc103ae20f8645280a4834b5789cd13761d644ea40e981c20074004838901d65aac72c82e307960aa407484bb23510aa67c78805086103ae0708009003a0e24074842709765aec22782a923ed03a6070811506324254252865701d21654a0280eb0c8a18eca7987e105d625b47fa897281d719142ca94050c5e097431a920d0fc2) (ReplayFast.packedGroup 6 0xe7463f94f107860b1423389150af101ee2e080210036002400e814d03ae0fb45ca807b08ba2cd42cd809d0602137c831969b030e06943ac8a7e813b166c7c18b31168a2cf45a7863528f610743f093c90eee0b0ca78407b803a006c0a68257294a0bd40de800907da058401081d70b82539c317820b0c6a1f843ce809d00f618bc31a87df0e1a1f843ce9045147a1d6456583e518a901ee5c596b725ba0f5c03d41a58b660bea04ec62f0c6a1f7c38687e10eee1dac5ca83cd29ce0b2412e904523b20bf4b268291022e31346358c0b192202740d2841d1322480498f846709ce00cc1c142c991b22e945c98b89174e06a490083c3051e0364742420b803a006c0a68257294a0bd400483ed0042075c2e0820b0c5e18d4160834f17f21f7a105cb9504162e6a0ebc0210b820b2c31782c904ba006c004814d29ce00741f68cf30c6a1f843ce864503ae28f43ac8a4d13d60f9696e83d78b66061c17d41d7949629545348d791321053600d85c10042007408581d7029a18ec3f387e90cee1e5416983010eb20d66a398b3686032d1c316830085a72d4ca398b44829b18bc31a87e70fbe1fa43d686770e1a1e540a682d3065a0d3c3a28358870712ac254903286b351cc62b434f8e8a3112196d04524363f9a169c41f28e60b0631782d2829b1fa43ca87df0e1a1f9c33b87e10ed618bc52b94e7061e053412e82c128e60a9c4948c930352411414a82f501b2482a160c7df0e1a1f843bb862f29ce310c6308c7d05aa1074906904505ea0b04a82414d883e23645d2882f10622e6c2d0920d221219cc84086712c9e170c0a6869683af295c16482cb04ba18bc31a87df0e1a593431a94e719e6075c1968745066b1fa43ca87e70cee51cc527432d8c6a1fa43ca87e70cee1f843b583531026292c5358a6714aa2644339840d2102480498f833509ca593c8c7814d252a02ec05b866a86031d1459742d58b42258a165cd65140d072e5359081069d01ee2a783008043006c004801d0042261c275855303660b2c6d19493172a18941a3946b022a539ca8385b900f618ec3f0876b0eee1ecc16a81cb0c5e3d4c9fa41cba9ce524cad38acf15b62b9457a94f1039651ea16acb8d03eb1d44074c04d050101ee00d8009004213ac2a989871b4618941a381152a0e16e416583cf083607ac5ca81b3292601ec07481f50c764fd43f382e90cee19cc54141f5a9ce189420d862f1f1a483461e87e10fce1ddc3d986770ce62b8c5698f9503970b147d040e981d22c0c8848a7881d318bc7c68c3d0fce41d454b407ba9ce2e5403d80e90c5e4c8c9fa40e98c6a48343f082e90eee27b44fa8f9507860b1478b407b93ca286450f89fb142e18bc20683c327ea463c0fa8f168043006c004801d004201ec2da865702de04640e39339025203a466040f1881a311a03dc0210b82007400d94e7061e042c03d81b3292603c40e58af116b20ba423441cb8c5a072c1748f5315ea2b3c9f28ada8397524c5ca94e7241903c60d9949302160c3c03d80f1175d06ce821800881e318b4a738bb3172e2e3427083c3083a18d43f087770f66546c233407b972a539c31385d5292603c40e5807b022e16345778acb10462a1c56b8ae1078618bc12e8f8d083a10340d987e10fbe474c392918f09521d4c3bb84e709d208fc1f282d529e101ee2ea949329ce0cb41c1835915062a2403d8a8086b318b412e8f8d035235c43f087e70fbe1fa456c8ae31052209c3b586770e1a1e549008295210203641ac4383959a35c453f432d8c5a48620e5c61b26e2278c4f589ed27ca27d2078c0cd065a1754a4981cb1ae203c41228a9c83972c04a568b0881e318b46b8918f081a2e7a066ca1f143a286450b807b89c2267a010c5c1003a006ca738009071e16b40b982eb0b8a17c4010864500f60e0c06680f115162bc456d83d715c903c632282e901e2483c5ac40f185d21914316947b18ce2d2c42b88550352097420e862d0b5a189c31d87e10fce1f7c3b587771b121bb4386931f063a48041f084e309ca0a54019818701e219a40e5868101b60162066c009071e16b42e285f1004201eca7380cc87af18b47c6947b0fc21f7c3b587770e1a0f841609044819b0f5c2b780cd022e208c5438ad715c218bc7c6840d231e3f6c3f3823f095612a433b869f2bce19ca066c5ad08422a0c0668a80884318b43228f8d241a1f843f387df0fd21dac3bb86770e1a1e5482282f505820f84569867324624dd21f0c5ad09da1074236831d077a301a1ebc6450b190e0e00e801b00120e3c2e085ad02e60bac2e285f1004201ec32294e729a60e0c2c68ace8707539c90c8ac714fe3e343f386770ce616e4b088421196101ee2d08cd900f616a4578407b8c2e539c0d490050fc21f9c3f4876b0eee1bb43ca85a915b62b9420e920100f60c741eb83e1030e11b41c184c88c2f16842d48ace804317c400485c502e6539c30b8021175e0cb65ce91091535008600485c50b5a13b4a73862d0c8e00841968b9716162a7c5d081a928f640143f087e70ed61bb418e8187235601340e4827303ea3b5a010c61d083a0082323c62d15262e34303945c8c3b40143f087e70ed619dc2198351074246acb0885b90bba176c122840d152d185e2d4864685d713b40048d3b05d605bc0cd8119074209d4a03925a8be3539c00485c51a2a))) (q (q (ReplayFast.packedGroup 6 0x10cc7b48c9e81cb2d5464a8c9904ba18c427083c30faa438c38787a901c9046612985b31672314c62c8c5d0d9a16e469c40c9870e02ec6b78543070e522c06c80c906c2149c64687791945032659c8c5f18b21cac62e40b7801205bc0cd8119038e539406196830e5101ee0a6801b0042170400e80350b5e01ec0048d3b01921e2405d83e9031606bc05b836124ae32247fa8775194102de20e90951256320c5aa8c9510ca218c64d825d035218c420687750ed61f5498f920109b6138c2728363016e19a435581b30b72170c2c5838327b506ce3398bcd0f9256dc35141af803600842e0801d006a16bc03d80091a761e2405d8565121e2ce462986d31896317c62c81a909ba17642dc84fb03763bd4780865d0642022c9d080711d0e34d413c86bd1bc5062e63d8c711882032e3be8c6881932edc5d18b8f0efa2eaa05dd09507d2283c5118a5114b629b41998a7080f700244c3817305d500d6010807b017600d45688add15ee149c5764035817601ec00e801b0b82008400480c9006a52a41f4869d0a86032c0e9909501b20f0c0798b55192a314c12e84e10c6210749cd40f39a1a2dba06ccc71168631d46208ff50e1e1ea419640cb98ba32643d88c78819302742a180c91946326c128818d05650326a4583e905d24254a54820b069a36744c440bb804201eca54801b0b82522c1f48009036602ec2758553074a368c0f58625290e106c0648aa1035e2b4456e8af70786164c9d580e92a12042405a83ad1ce640641628f148193007400d80090042170403d81b30176154c2758da30c4a0d1ca3595070b7252a4a4580c91946317c5db8c7b03a60f0c2bc87b50eda07d2064c01b001200842e0801d00f606cc05d84eb0aa6541c6d18625068e51ac2dc94a929160fa4065824501b20ba406480ef0f8e10342ef40ef8f661e5c315860318ba1d042bb40c985d2522c6348c4b191a0f0c06440d9a9162e8c5c7840d0bbe1f1c074876b0ea1032ea458a2314a2120c53a82e9019318ac8a240bba9521a7405d8a8d16c218545af40bba9521a7405d8af919fe2bda05dd4a907d202ec17482930192328c62f848d19410326a54948b07d225844c4824519f208ac62c40bb976e2ec467c8bb480f727742e080210176053404e909517a6522c1f4807a8177006c00480c90aa617040108bd329160fa414880f301762d3459c8a8d16c2103431581d6817703cc01085c100360a440b9800901922f4c13e865529160fa405d8af9035e2b44573882d10562b7457988b7035203643ba876b0eee0f8418e82c523560ed476e40c9a1aa4d4c1b391ab1ba502ee07982e904ba00842e0801d00360a440b984ed17a609f432a948b07d20a4c12b862b083a0afc49a8c8f194221b443581a90c6203bc16082fd052a411406580c905ea197c32e84a7058e16e43b28161294a139405d80830dd21ea409581c90a5e02d40c587dd109503be11b823901761c3c82282f5294902ee318841d0c561dac3bb8d8924020f8427184e5017602dc07783830782119a06cc63103521074315825d0fb240648e78fa70e1a02ec05b835509ca0bf414a838301b248ca15fc02107d21704a458173052203cc1748257048a18ac079825d004217042768bd304fa1954a4583e9057d0b0638787130ed61bb421b831c857f1f4c3ec867720aa0ce42ee425797a61b4c62f8c5904ae09140d48cc901223342149d48b18f631044be8c6881e700842e0801d05222f4ca45810b176e2ec45868ba3171e2e6455082450352103435f85e3094e1f1c3e4865f0ed61ddc375871105ea48041f081cd01e60a3a148cbd329160fa440c8817141e288c5288a651142296c4fc8a7714e20974315841d05d218c48f69019273e48dc8e78fa70e2202ec05b80d909520d542728293052a19ac8d9427d8b820084a4583e90cae456c2ca85ad212a02740a6807b80f606245468b5505d235a203dc09d212a522c1f4818904ba01ec105827d15a22eec579427d85d2063488982578da6534462f420b9906326c576840d03af0ba4a684189971e2e645d587b115410276a4583e91446294452d89f914da1074174945280f7522c63d8c7115ba31a420682450c520ba48aa40218036002400e807b004200d638a85cf0aae541c8b0841519ea17f418f827c8043170400d802100f6053404e81d7006a2cd431d87e10fce1fa43ce86770f2a49bc1b08358806b075c010807b029a006c2e0809d0eb218bc31a83350c5e18d43f487950fbe1c343f386770fc21ecc3bb94e7268e2e54906862728e6107c426884f187e316c21682fd17ba137c8d080350312446c6c48357058a108c1c1846a83af008403d814d172a006c2e0809d268e539c0eb8b4b165e14aca7941d78b8201ec1cc801b0042053404e9347172a18ec16087e11fea18bc31d87df0e1a0974b2687e10f661ddc3ce94e70c4e29246248c371092311c90684df104249bc1e18d89006a06241ab911b165a108c33482bf058a16f43c191d908d6032c258409d8c761f9c3f486770f2a0b4c317809d041618ec3f386770fd21e540eb862f0fbe1c343f087770ed60dc4a739473083e21844948c6f10be0a9c64b825d05fa107498f80bb016e0f0c4c8835508ce13a41c1420ba8e629aa0ebd47318a105361ce801a813b0dc4a738c431736318416a8635241a10743f087770f66) (ReplayFast.packedGroup 6 0xa7c011831f085612ec2279405075206441908ad5126a24ac479864517810c86564860915850c7e011831f1cad0c7615880d500450a4e06c801b04c20a040cc914b1f260a4c97385b30b9a19840ff801b04c2114419084d30ad2004c86490e91acd0a4e00d8fef04c20a048a596330aca066400d826108a21b1400990c92322097e2d78bbf260621ca0e5d4dd15be0ac20d9c8fb1255036600d80d9014e061cb19826105262ffc0be82f5064227740658427172a26fc18e825f10b206cc0e5431d972a26fc5c1831d1e1253ca18ec31d13850d3642c8b1b07d226fc5c196cb0343068456e4335914e25547ec8aa886433e4c22886c50ad2004ca26838d0bce359a149c0a7030e036400d963304c20cd422c855d064256bc25d927d065a197ca0c80d5274e0bd481c83a9046e50140b48b83195a064419c8293116d0ce68ef88a70b5253ca19ac0d90b621dfc19080a6863b4b4ca7941a195422b4418e88b681d300640d089bf154d036605380e917fe1b3c0c3801b2c660984a0c837301b20ccead7832d89765aec9458101213d0366112856504b22abc0d080d915d6114485686bb1e5103a600d80a704c203a438483218036305c18f8e1e851b067c00d826108a215ac872828c863f04149ac431dabb2259a14ac5ed05290c1e17a8301a12a09644d886b5057e361a138c4f304e2189217ec5b509d6239c29042f190a622c2175c21b043216d401e8c1285ab13b447383a0857f36845a882be85a705440aa8398859701fc0448218858b3eb41d04293921e244c4434271ad124f8c90e41ff80fe07fa137c85329e507fe044821c83fb0d0c2b1417da1e20ac208cc1690bf23adc11296d1254209bc66294f2822b27c44fb893713da27cc4fc8feb092239aa07dc4f32206245a053c01b2c6654ea04dc12b05b6197200dc01b014e535c13180fb016a40a408a87c305ca3d5415d81230236061c0be819b02da4b9c17188330aca014c04d83f7011204620bec01b014e098c08a87c31eaa404416f82f501f60b94090811b02460aec81480c1016a535c459861f08523ec40be81f922b644048c584590aca0aec71081fd011623da0fec259046a0eeca97880d0802227cab1888882fb006c08a87c3057603ec05380c104c63d544598fb10852187c172811b097211445b6856d0026363c7108c30822b006c053811502fa0c1cb1d417d822a029c00d80fb0186077c3c68263205253e4874844f00e212e422c83432a7e13bc17181e3016a535c7aa8053030e083c109860502324b9c20a9551024e17ec1dc82948233014c15d856503fe046208ac0fb014e006c13182930576045418381f90afe197207dc01b014e098cad482bb060e52cc32e963b03f9029e00d8263014e109c25d94b301f60b9407f826305764dfc7df95a9089e43a47ff40fb8036029c25d94b3084e03ec13881e304c60aec7df95a9033640a422790e927b2032a053c01b04c6029c3e1817c814f006c05380fb04e20b1415d8fbf04264f9a053c0fb0036451c109820f0422061cad482632296078c0e8827105760c3c0048fcf060e52cc9b9865701ce040c7c8865d094e0524043808f09122ef431285b9073e47dc87684db07760d4416580a7186a15dc3da879f0a0e320c6388d4718a50b2e31d87e10fd21e743b587950a0a131448d89c71886464c63042c9888e1532074c4ed01d103ee00d826305921f0c07d82e48593006c131829305763f3c1838fe329650a4e1318fbf2b52010c0ba878d266e189445984ed19b909c6149801b022a098c15d854104e23efcad4819303321e3455a80c5077e0b1e8958bbc85270b1c00d81150972098c24f842708a2189414984eb12fd0b1e00d811504c60b1c0bec17d16c50b1e00d8263022a3e4c7ee862505763ec414942c584c61c9c7e742c3881a227a160c2ef264d0afe57b896715662be43208fba8567096496f41b385e255345ab8bfb0e6606ca14ac5eb01250a4e15d902a852342545368a51129e28d4532836102aa32f4993427d8b9a17e42fd84150ad109be53b894f146a2994a288afe84af42b45fe8253a15a18e2128cc7107863262115cc9b194631ec81e8c5e83ff398c12d41f585da081c3a7959683af18ac3698cde839729d46bc894f146a29b417785990a1d06ee03f80831ff23ada04dca75013629dc2dd8a708367565c18b896702aa2b9a0d7cce11f5d04660298bf702322ff20c5c26304de0b920b7ccd519c60714652414d9ace0eec009411997f62c7422f8bfb07862f7a07dc2bb2b523efc0218ab481cb0b8429e865e81b3296c3218d0881973ee48754079894203ec03c40c981e251a436340b7832606641398544803b16bc95b401b803a006c05b801d0036128438e8656817722640e58149032102deb1484bb17d901ee2d692b6806b27e453b81ff14e10086a4b8a5115a231741748d9c8037006c004803501760e7c00e801b0b8200d4010807b016e0fa42a180b7070e522c06480d90196149c5958ff50eea328a065c0cb18f5036684a8c8318e2326464d840d083a0f0c3ba90bd0eee1ecc3cb84a729e20b1423c865a819342541c38c4118a61b4c6258c5f18ba137c1e190350b72196c25383c30eea48dca6287b3058a15ea05dc01d003600842e0803500f602dc004838707d202ec2a180c9023242541c3948b01b210740728361222e)) (q (ReplayFast.packedGroup 6 0x3cbca0585451f4a06120d5c4d72509068600c944b0b6216b48c841198ea250f2083d555212a1f4c3d08b6f15e6350c56840fba0321f4c62c916d15a103ae19187c70bba094ca2840c7a9c242c2053c5ad1571025e36585448033006400d949f04c2029c05180c7154a025c15081032b5e12ec5bb40978032006ca4f82610616025a063d49d293e0c2c13091c3012f025c15840a7803600648a3949d04c2527c18580a70562470c07d817503d2066417190512759029ea4f8097a77a12ec9f540198036098400c8097018e029c38a829d020e03ac2d9827b0332373c29a890481d7006c00c8097020e06ecab980ea818f09849b2926b1d2e1124ae140a7812e006c1308019036a029c07581990656041c13c80c7030e06ec84a8dcf018a06ac2a0861f09b614d49d383bf094e12ec0b489bf172a08d4a0b8399254e143c9c6923281d7006c00c809704c203ac86f40a78036006404b8107037655cc08380970032006c13080a72b5e14fc86f8f930231029e00d8019012e041c0dd824f1f4609841718b75014e437c14e90d9034106ee2758dcf11ce067ca84853921fa437a083c0970036098400c8fef01d70a74074c65d0cbe10ecae140a789e6462a04bc0190376025c00d826101d2025c05381990032006c13080eb0712041cad784bb1641041e00c801b014e025c0c9819904c20b8c18f40eb803600640538097032606640cd80ef08b209841718365063d029e00c81bb014d03666328458814f025c00c80a701de56ac367801b049e03649d980eb084e12ec6e693d881d703bc08381a081b3029c00c80ef2922025cad586cf0036093c86c810105ea378418040a78036098404b8019033e164a04bc019014e025c2099277286a4b9a04bc01b014e437cb17953b0862036400c80ef012e07bc16580eb0233109c25d81d881d7029c00d962f01b254ec00c80ef012e116408c838904c20b8c07580910ac60eea08cc1c10c3e006c00c80a72c5e54ec06c80ef012e11641c48261086207bc86f8531077203ac08c907b0886198a08cc237137e2e5484a82b1089e0bd42538083043e165417881191f5e15d442140eb80360064053962f2a7603640778097137e2e540b480b5212a4d1c178826f0fe21f4c42c81fb06321dc43ca867701d61b7c37886af05a62c120e0c01b0032029cb17953b01b203bc04b89bf172a10c40f780b5212a564ca608dcf083616e401e821f0432165411b826f05e2232a04bd0df0862098486c866120f60efc3c6803d043e086432a808d012d029e00c80a70377173c632841308b1029e0538d1901b2006400d80ef03da06ec21384bb21be07040ecd3d920f6197a0ddc1bb0c3e006406c80ef014e2dd468c81ed003658bc0e081a1972a42545c189bf29221f4c3d0898310b2361c0d096b71855070600d962f0032098486c83bf2036437a0ddc0a70036373c01e8037003203640778b751a3207b4b178259037605a40498459071235fc2a441bba922006cb17830721b106c6164959281df13cc2e894c081b3006400d826101b20bf48a540d98036098400c94e1084e10ac083829727e658bc2928285014e346416a80c524e607b401e81cb05ea524c5ca825915461a9c6c381a112060afc6d082530fde332466380550361006600c900f0032029c68c81b88033006c13080d901d2036468c8bb901de006cb1780190376304c27e8037008a00f4ac981c102d2076422c84152c81076614a955a8383006c00c80d901de06ec6098045006e34645dc84fd04c2105c0e08451135507060dd84510ad106ee06c8bb901de00648b183cb0376489c8e384a48377006c68c81ef177258bc7c990d90972437c80d81bb1e76540a0ddc5b11772157499a95e92b36113a08ace951d0e070473f40ef803658bc00c80d90b5611f42e6927d05ea3e4c32d84a705aa09f411b8255212a0d345c189bf23be2d9c36483350b4e53ca00cc0d900360984074801b04c2036468c80ef1772045427e95af1826011400c962f03de0bac8c881ba822b006407780d90b6a34646d240ef8036036413080ef2b5e12ecb5d858322c6427a077c019003658bc86f80d905aa159407789bf02d234642d78261106602d47b3895b0376076408a821a83770bc405a89bf12b611642b29095046e022404883bb088a0ac417a81190f1224243fc4119937e53cc8ef85a113390456178803d03760c741a982f504de0a42077cd19003609844198bbf1ece381c228825f0025006606c801b04c20064074c2790a820aba00cc0190e12036400c801b049e464468c81ed170602d45ba89bf172a03a4a4b8d8703f630ac0ee82530b76177407787c681d326fc4c18c2710b9006600d824f04b22e0c06c826110660b542b2811508b20064ad784bb065a04641d493a68033006c12789bf01d200644c1885918e606340d0c1a11565045668c856504b22e0c25c845122c6079c939838d1bc20acc9d380c5007a0014654811481b3006c13080d922960a040cc819305260c84973834f177a0ccc252434f906649f418f4321869e1c2406c801b04c20a040c9829322960d3cb19856502d2061c7f789bf172a0d5414f81ef06ae54fc26d8321116230d4287885886430c840ff859504dd0d5e065843b10110d5600d826102f90d3e1498459003658cc13080d9229615940b48281032606647f78833063a) (ReplayFast.packedGroup 6 0x56bc4cb4035802a4642005c02100360064005801f8182305a005c01b0042066c127809d002a00640c3801f0912128405394ed26b20354215850b01ce049408f912d05ea2e54a49800b0116174c05d8b95292609649fa803503ae3ebc16895951565002e22c8259012610041d1844f094e002ca79814b0b923032005c259006a25a449788b711c224d40058932814f006c60b8020803f006400d80210336093c04e8015032e0984a9594bd012e02c4054801f0ef6391c31283cf0a1614440538081010a403c2e982b105ea539c5ca949304b2064405d93f5006a06bc47940bba502052c3df840d1ee9029e0998149011e524c12c80a727ea00d47948d051b95029e940814b0f7e2f3204ec28d0041025e04b8996802b008400d801904c20054185949f293a078c0f2847d01f2470c41288332e46305c15894c329f215947fc8039013a5274185809b039652d204ec459011e32ca00ac0210032006c053801522b616ac250827d235a119200ec021084e42c200ac021003a064c00c80150186030485180f0803b006c00c8021014e005413080cc802b006404e801d0032006cb19809d0042064c0cc81f1002a029c2b2818704c20a1484a94e7023a03c426d84f92146158c9ac80d5024a047c1e480bb0f120fa41d580e102de03ea05dc1f10aca0a1405d816f811604862658d1f0d6637643a3411da3e6027207dd01701f6200a070c7970a1e1e3c07040bba02e15940908a5729ce53cc80b8565030e042c31d90630fd21e5405d8163032211641c7811c82c7236417382a8823b042c08e808f079202343d188fb201e1fb468141218ae603ee0c8811d011e0f2447d40f18036098472b40e1990624ac57e8bf0813b006400d8fef00420054b1980a70aca061c13082590d9e089404e84a11c8e56bcb1484bb09b6428c2c18d5d0cc6052417a829d01c21fec01a95b519c606bc3fc40e1844a09644d0906313862f5c17f816f0355027600d80190042029c11286cf002a58cc0c38261132e1954244909501c2136c55387fb07d20274287820b03110386312959d180d029e130952b0336065c27680a70a8a007c0f38dd2802b0984a2585af0b5a1b3c00a80cd818609e482d90b1087e0aba00ac4a3297a042425b80148043006c00c826105020084a4f949d0246046c0908825019a07e4973801b04c200641408021293e046c0918121293a0334185912c819b07944198b7a8043006400d82610502008406682550b7d03360b18019019a1284078856501f6008400d826105023d9c0dd928902420384044809108b258a49f483ba81c308640c181ee819b03c407d801b04c20a0405a962f268e058c03594e7268e2e54a7994e7268e18ec3f087e70ed619dc0668435240218343a282a7045e2f62066cf7101c203341248bd1179244a45e7416381f6464208cc1d50b1503ee00c801b04c20a0406180c1214656bc00c801b04c20a0406080c30042428c2d788331cae07845f940f18042006400d82610502030c060827b29ca1ca42da944b2d0503869a885dd01e2181c2dd82e7179d033606682e7144d008600c801b04c20a0405a962f030a03ec010811901c2058c0ec817e83431fec259417fa12a56d4a548b410ff61d9c505876d0de2041c528416380360984ad7801b04c2189420d81850042046407080fb050202d4b1780f3ab6a52a45a087fb0342406407940e18032038400d411981f6006c00c818504c20a0405a962f02c6046426d817f03b312846c2417faaaa2e54a7394f3287a50dc607411980360984ad7801b04c203ec0b19555030a0a0413d962f29ce4bd408c41638036008400c80e184c20a0406180c10d9616c440794d50a41008607d81850032006c13082812c5e09640ec8565004212840ee861f135a038401a84bb22ca43d40908e95000a22dc57381571565038626d94910aca096405a863b0fc21f9c3f5879d0f6619dc39d816301c207b40bf800515ca124c567417f8c3e128403f8121056612140bf93f883db19440f695b10492477c2ee82f50b7212ec33141ed89420014090934a81c3192461780e103da4ddc9018a5f0b7629820f6c9ef092627aa0b1d49119f6058a0eec0210377006c13095ae806b095ca28402181f60764a4885650032006c13090952c5e061414080b5172a06ec30f84db135a07743fd948b14161fc43e9850f0ee21e8401a84f5031a00849008adc806b00d453a406b941601ac12d41dd972a524412c863b0fc21f9c33b81dd05e638cc5be93552d363c1c617824701c107763d9879d172a52440b1d4f3250250346068163181d076600d801904c20a0413d81d9084e143208cc0b519f604620ecc01b0032098414080c301821b2c0ddc01b04c20614a7380fb2926189420d8b952c5e0a0405a827b03761fec80c890f1896317c62c8c5d17aa055c2dd8bcc837718ec33c81ba81f7006407d915b0942160208cc11929e503ee00c801b04c203ec14080c10186070685195ae81f7356c00d826100320a0406080c32146189420d80fa837702d43a8943d29e619144d740fb8036098484a962f030a0a0405a822529ce256c0d587fb013a03ec50541ab844a2684a79418580320b3c0c240f39882314c5688b8f01e631720d0ca6d14ea377c52841858342006c00c944b0b6e512c13082810186030413d90a3030a042425c81aa830b))))) (q (q (q (ReplayFast.packedGroup 6 0x13440b4422190de126c44941b1836228b210cc6290c56292a105d62503f507fe8a5819b0c4203420fdca43144a32ec4f441f3a4e61b14ae783d083df252c49d8943126e38b449c41ed9ca603741c98e3683c33bb41fd8ef2818f3fbc0218197018e387a0efc5510c7d07760ee82431ff507764f8824714d5076644f8889048e223a0ebc19b21bd075624c81f28007000c67b83910fca39543f28dab1bdd031e30f84ef04d6031c01141cb83d6161439694da8377168c8e89540836b146c28e80471cad06ce61485a30b2e27d20d8ca2706be28920d7c43f218905ee134830502f506ae322864111b9068631484991a8506261ae93a4830b167c280417f8c22184c145937b23e105f624a8499158d00c6018883b10e105be51392011451058e2d78d992219049624c8bca82430c2c9b4411f89424de47f8411d8b4e3652083c3bd03a2164207dc6450e4103ce1ae837e81e3066ca7240ef876e002a075c62b1df103862d0923681b3126492f40cd861e2202065c35d064d032633b80ba818f03542f940bb9b6e54b42dc960880371dac00d40b18c3e4bb2053c0d1075e41c204ec49522a9025e1b48367298501c65c8931f170d01ae2e69610804316d4110401d844e0c44998401b9e321e5a00cc6330015005631084ef09e2423a005c01b04c200640058015003a527ca4e80f9004209340ef8d8a80430c2c9db81f8803f34ac2cb8876803b007c00e80190042030403540218036093c00580191fde54ec05b819909ee13cc3bd401f803a002c00c801f0b660f9c17d819303de16cc053401f801600640108cf50036007400f826105c653e40da94c10b7205b413c9407268e2e5480e81d1018603048fc841b016a0054a73824f00e2282c2e5890b1262137ca1b4071a68e539c9fa863b0fc21f9c3b587b30cee1d447b880c90bb5008600d801904c2002c00e824f2a7606640c984d9002a0b8c011842b01aa4f649ac80e70656007c2b18459088200840f78071077601fc0448087242656e2038c091011e5ba403892128043129c9a38b950cda136c0c394e7021614d47e58d7f05620bd403880210292024c11b80971656254c1154097812e53ca010d347212a539c0108097165606cc48584c52aee4b7204bc63b20c623ec0b1401f84c254ac2da819b003d007600c801d00f201ae00c80150016006c13093cb084e56bcb1484bb01864a2c33193d9053e3fba00fd4e109d614841a092da803b002c00c801b04c20b8c00f801d24ee173c0358cf529f206d40d8406b8016007c00e85cf0e2a006c00a8fef053a036200fc01b049e002c00c8261002e030421580c72a75007600a801b049e002c13082e30032007c0618cf529f247e40da841b00d603bca6085b903d640740c3801c80d706d413082e31f5a0a5c80e94d5058a07aa00fc0150036093c005826105c600647f7953b182e089484a8109079211c400f865b0cba129c17a829d298213dc01f812b029200844d087fa80432e54a7393f51085007e005801b049e0064a9d8c1704c20b8c1e4847102120dcc0c38021007e04ac04780390b72006c130824f002a002c00f8035a3ee43b40a640218b72002c00d824f2a76305c13082e3079211c40c3801523f2007e20d801d972a425411294e700d61e5c9fa80ea802b006c412801b04c2005400e8199032611fc00a93a90031007600c80150016006c13082810182030c9e593a8802b005400580192896007420985b6803b17447c9401580160064a2584a300360984a9584eb1bb600540cb8abb012d005600c801b04c20a04a2585ad0b6a07ac00584eb203a54ac55d400b80360984005830b293a470c0be400b802a008400c800b003a007c0c992e703de04a412a9212803f007400c801b04c2007c010800b201e09e41558309018602d400a82cf030e42c420d84270eb603ca00fc01b0042007400f8018803b006c00a801d180a00640108015001600d432a809d032607bc053c2552371027600c80350942122400e801b2c66008400a800b059e09845ff80cb0836555403593f5034242545ca810704a22072035d40d287a377c6074035803a006c00c8021002a002c13092e7132e2ffc21380ca803b006400d96330042005400582cf201e0984142819b244e122425083cd014e53b406a850b0a224d6415880e7024a047c17a801d0d8a022481c401d89b62e542d88459082a40e42fb82370b72007447d890f12321a4c499401d83220ce4a1f812105d2233a005c0150042006c00c82610016159404e8f67003a064c01a8655025207bc90981ff012253e4874814c806b006c00c802100160984127801d032600545568019013a00d4a738015172a008400e81930016006c1308f6704f2030c05a93470aca53e407890e90c3e17cc80b80b100fe020c03594f3201e54bc6c182e705fd02c6097808f010e053200ec00b0032027400d80c3016a00d400a8021030e093c00e875b29ce02c204ec0350016159400a8021013a06640c980bb0caa07bc0ff80f11fbe00840c981990032006c13080232e4643a422c83bb011e01c433240bb804202740c981990016005405d8fdf01e102ee00c801b004202740c9819904c2008c9419629132e006204ec019003658cc00a800b268e00840c3809d0912128455380b18ff6304204ec0210036002c130801517fe032c30f86cf0032) (q (ReplayFast.packedGroup 6 0x2146de802700c2023c74180911dc23b0c06f81c11c0202842228443087e3bb40f08ef30276035402d867f0d061cfcb97944721960dec7748ed71dd60cbc0d78183008a008a06ac08b1a66023c7418ec301be380422281c1071e535492a405b8092022c048805b29ea3af42f583b51ffe0484197823f2389015e0458d33010a36f4013808f00ae035477982cb24aa04d402c820d88863b0a09ac2cb1dda0ff406a8ef301223b84114808b1a6601240428dbd00c2023c741867f041a1a5409a8e6085970354164c4411de50a7e1ec8eee81ab015c0488ee1045216e40458d33009202146de802700c2023c74183ff02764e0434b86950e861a0c34686d10436495414f901301aa3804089910f0486056206ac08f1d0604ec0428dbd00c2022c69983ff01223b84114805700924e0434185b90e86086c92a829f01aa010c2228e25087a4c6c7dc80950652008a14fc08b011e092e2228ec2843734ccb2e8ec3088a086c776420d8d021a3433f80571dd602447708229011634cc02480851b7a01840478e83041a5cbc34a8ee9026e38941ec8eef08f6585480b810b216a0b6c76b420d87fa0fe4776927b1ddd03560308d3300921a5438186970d1a009c7708ebd1d62092c8094057811e3a0c02b813b026e3bcc2218e2480af083477683fd01223b84114808b1a6601240428dbd004e01840478e8327021a5c34a86830d1a1c0c14f901300ae3b0c0e0824b1c0210fc06a8eb11f7209dcb91429f875a022c69980851b7a009c0478e8301223b84a7a8ebd0a2e011c1b78bff03e201bc8878e01021657a2106c0911dc208a40458d33010a36f40138061011e3a0c19e8441088a10f47798e251d860ffc09d901326363af404a8fb922fd07d66998ef1124e0e5c86e8eea83833a0c6998ec301be40a4700417d802a379a0b1c90702aa21ea098c6290b3e1f62092c00b0ba2243432e8163061901ee15a81eb1e0901e6a27936080d3002c0be829f024a482412194e7280a19440348187031a2f5c73b90f305960c54399871900f60b4a034c17d053e0494904824303e25014326806903f2100c16481d31c2e1bec82a82d321e607d417a82b504c2364a034c17d053e0494904824329ce07c4a0284890c9a194403c81c121e60b2c18a81f50e66074437e8719041a01a485482c921ae412468b80e72ada04c412c830d1d7e09e478d41c1856a098486f8fef00860702169c29f024a05f40f8940503f2100c97b82c885a3157c96142cfa4a64d82162c2b9249600220bec17d053f0aa4005417d801605f4a7382c5091219343288d01241247cc960840317ae137c0928249059e43ccac4829e859f3404904812504921224a0292c117ae47cc20184df0c9a194414295890a06061c16587310e6a1cdc3d5867729b2177468b85b904be19740618cf5061a03f607e8263107d0b2ea0282f505ee3d8c1644125892a0492164c49513310b1624492e702f90afe15a923a8577174c2c4415382a64a7a159c5a31bca553c7cc42b185ea197c32e84a70b72131c18885de855701fc75b42a988aa0022153c51706d50a8623d83c88167187c31080b28437432c1c08f410a523baa0ffc5a32a810486005801304362e0413181210aa2077c27582b52a7e013412f95dd2a1104860048bc51486086c5c08263002630b40ff8fbf2b5218fc0c3819b0a16145480780b51582189432b81210486106c2448b291eee302421a876b0dd107fe0048bc51486086c5c0826300260a2c48081ff0cb618f42298c1f1812124c31582a10336013456084ed157e50aa150d3530ba507fe25c8c1f097630542458009178a24040ab84a71486004c2628c090f1e1e6420e876b0e7610cc900906706a202d40ff8ac0845b174414e421b80122f14521801305163024315849908a6307c10d92c10cae2b042ca82a0843700245e28453183e004c1738a430caa0a9c560819b1cee59645948c2d21ae59ec11b870f045a086a153c009178a302424c862b14860a2c2d482a1a856240207ac59d01e90a7e3078502853b11bc0094163856a13cc7f784fb02c639dc02196b483bb07745f78a2d048a2aaa0cec19d032a008a14bc3951a4d0a56ad980d685273cac6b081c51df9092e100909902a2092a115ca2d02ae29720c7c6c50455054e9ee8153031e2f9a148c55120e10a360ab951e84fb09f4005425f8016097c1408e59228e0a0c13ec2b904d109ae176946e84d311043ff425f801618f414141cb856a44c204bc08b011217fa01fc25f007e1584005403f84be114404b9337008600fc0ba825f04d211540e5426982c204ac8ba8b108397072c8d5826904d616ac04b9337008e097c20a95510bee3f7471041cb8576025c99b80432b5246aa04bc5b12896097c20a825f0aba09ac86a817504fa025c8d681cb0bf909f6135825f0aba16c40ba90d506ce45d42ff8083011a53e4095426f888e3f02135c1f92b55097e005825f0b62156c8d5946509da4354333836d04c654fa12fd337007e010c1358fd123560ddc046825e84d74cdc021803f011e3f448d5825f82560b6c23e40c98eae032212dc0091449095e16c918080231aa439f83fb00224c4a129c253114e092412188b484a7091412188f083eb090c0fa42519aea29ca11aca27145a28c42938a28845f4a0c1e5422ba4e601fc72391470502021c250948c844b) (ReplayFast.packedGroup 6 0x8340168eeb00b200ac77a83af054d01660078ef100020144776807f010208340168eeb07de016c33f86870d121c2c3b180a10822016477a40a9888635f4712405981023a0c0418ee100fe003c77883ef009e016c1d7812100b23ba432c8ef701523bbc85785170032156c52240a98452013c88a814f22f2004c28b8ebc81430004028807f010208340168eeb1d06020c770800f1de23bb41f7804f00b6175c77b8ef5075e04d402cc2f506225cbc1928834805b01fc6998eed00b600b402c867f001e3bc439f91e480af196477b40018002003477680519dea00ee1d3843d134d00360078ef11de612fc74180811b7a021c6998027011a3b8402d800d1dde10341f180511dd63bdc19f929704520f2c01d92bf29ea43e475e403b9de20f8c7758ee103e208040fb806d1d623b5c0238175266e047c28b952f0bfa2532006c00f1de212fc741808102b100060078ef11de60004776800d1b7a00ec74180d500830104028c08d1dc2021c6998061009e003c77883f100b60f8c050928b1dd63b5c19f929704460f2c2b780510dea410437c86830d2e4a3401581411c4a011c73080a9052901460fb8223067e013c0ed917b02d63ac4b158051288e05040a28e6101523892028c68321f2044a01dc04100c2013c0078ef107e204ec06790530d2e01448208d3307aa0f8c0448eef1dd63b8401d8ef50766015a067c041001e3bc40338d3301123b841118ed701aa003c77880a187c64ccc19f8eea80cf04ec0078ef107e201443c283d507c63bbc0c18eea80a301440a4805b001e3bc43a186832cba3b0c06f81c11c02028421f92ef065e3ffc86f4041801e3bc406a8ef700823b84044808d1d06013c02d800f1de2019c06786e30eba1e04a4440cf80823b840468e830276003c77883f10b860f8c77580cf0f0a060e257845b252d033e02d87432e1d019e6998e83027601840078ef107e2016c86d90530cfe1d0c77a965d01be380410d8045067e41e2020c061009e003c77883f100b608dc11485d728063ed43af875d1d061a0c34a903b010e00ac0a28e61021e389477780a907c63bacb028fb92c5500360008eed009e3bcc02d800f1de2020c0408ee11d060034777806700823bdc11485d71f690106777800f1de23bcc1e98eeb1dde019c0408e830276020c770807f1a66013c0078ef100b6010476b82230fee3ed429285d50ba63bd486183af002501060208eef010601fc0078ef1019e00ac10893370a2e3bd2015cd331d7a00ac75840cf866e003c77883f100b64b22006c0811d0604ec0418ee1009e003c77883f100b6033c20894030baa3bd477b81af1dae088ca23800d0e86060a0d7d33306964442006c0831dc2013c00683310d2e3bac8208041075e015a0c1c05b001e3bc41f8837a819f0204741804f001e3bc41f8805b0ebe1d743a180cf26ae436a067c0831dc208a41118ef71dae161c11740018002033c7778345030636f404181ae83073bcc00080cf1dde0d140c18d33011206be0d78ee08307033c77781bf1dc202340c141bf868a06be11482231dee4ccc76b4183819e3bbc03b800f1de20fc40c1867f0f020a6a0c1c05100b6092cb2e415987aa36f2089d4f52361033e0078ef107aa0f4c6de8eeb01063b8411481128003003c7788ef300b6012c6de807f0106020477080012806033c77b8ef51dde0a1c92240019a663a0c0078ef100b6092c024875f0eba1a0c86d800100b1033e7e4805b001e3bc4a018ef7251656ba025c00f1de23bcc1f88061088a38940258145019d044e77b82871de9043e00783d51de103561ea8eee819f50ec22d83d5019d016e02d8ef4819f3f24777405b80b60e3c0078ef1019e0a1c29b81f522b201fc3dc40cf8cb6110402dc38f001e3bc44938eed0722573c7754057867e4ccc1e5836f1dae15bc28b917b1d61003e048808501163b846de8d33004e016c007966100b247ec758838f29ea015c153925480af015c77b80911dc2022c69980851b7a016c00791fb29ea009c02c838f050e14dc0878eea801f016c02b8ef7011634cc0478e83010a36f40488ee1080219fc34086830d1a003c1c781830226380406780d521723bac77a8537021f456414f40d5871e34cc024806124aa0784b9794471dea3ba476b82a71d624264085810f1fae46bc73040cf899e3bd42f58d7e81473bd41438eec801f015c77b808f1d06060c06a800f1dde028c164400f8802024477080851b7a023c741808b1a66015c77b805b0306044c70080d50746111471286810db619fc3548027068a456499a843d21da54bc06780a5001e3ffc8508eb08147023c74180571dee060c20080911dc202146de808b1a66016c0898e0101aa0e8c34286d70cfe01240df822704463ba476b81af02b2042c0878e61014646ba0d7c0911dc2089c02d808b1a66023c74180851b7a332c6668313047a08ec1208ec107b204841ed83dd264e35b420b8c0082271a1436b86810d1a19fc0248ccb199a044c988910f2cee056c0ac90b51d6207c4101849504763b5c8558f87037e3bba0c1c13b02723bcc09ac6591dd1035677686850dae19fc354805b00ae3bdc0458d330092023c74180911dc203541fa81e11dde110c71290bb019e398404a931d0cb2042c8498ee881ab19fc39f8683288e3b5c1bd9619065e4ccc777405b80ae3bdc0458d330092))) (q (ReplayFast.packedGroup 6 0x4ff42d5855b256e292462186b1136501260248a490c8630dc0208b2f2d76190462385b90ba21f146224049848e168c2ea804105da0c3c0f8806914920964024804b1f5e486c0dd404b965e18a462185512b4606f4664404980d20bb452485d5061e07c412c82470092012c67082b28097061c0c693531885012603482ed0b46175418781f104b2091c0fc89b3120e05a439c81510e6632d43cb4041808231240248b870096190c61b830b0cba2c9448385b912ca26ca025c049170e002c0208c4900d20ad4027404180922e1c0208d37188d012602082ed108e21240348645009231242d182470096312c313920d19da503c40d91550c5a4c2c17c83f32bce59f2025c0491892091c2d1864505da0c3c0f88069056a096466b8de50f2e485a024c645001629241768069278255d46218c4509ba0472020c00b0082012452493c12aea310c31b8c44808301240348c4900960104625404b848e074c2ce864105da189c3ec8653241a45543d387010c1615ec1ea82088093002c0248c490ade07c407189b30b3a1904176830f00d2012c48340498ade07c407189b3170e167432082ed061e01a402b8a490486241c0b4815100921ce202bc0691896483418587150c5a3112027c24705da0c3c0f88fbf04b2061c66b82b2809705a40a8930b00931ccc3cb82b519710106624824703a60af42b7830f03e2096403d403d979613fc2928069149201045c3864505ce00f462481310e1a59ec59782bf001500f6292803d0015010602080ef165e002c27f869b25aa311c5248bcb0a4a00f462480458b7609246e840418a4a26cc7df8bcb001639dc0de8b2f120e05a4ad181510c7a3a1a01ecbcb0b6639dc59795a3007a0bbc17389b3170e4adc7df869b186e311c1e181bd079a18f477f403d979639dc5978629120e16942d98069007a03ec5c3403da5ce01a4131914701ca0bd4a3e8c470c8240fc7d78151046e16fc4d9402d85720002015c6e50379009ea518ae30b46322a00ec55b06d5004606280431f7d003e28c8878801b114c00540078c42239a000c001002200346de807f004e00346de807f1a6601240418ee100563bcc0088e830276003c77884bf000e0fc4000805b007a3b5c01681f104223af402e801d0cfe1a143448ee90dae1d8c12b815f0dc63984120903a807b012409d84bf07e2019411191eb288e3ed436b868302be092402e402d801a36f403f8d330092020c770802b1de60044741813b001e3bc425f83f100021884311818103ce0b7416b8e611dd2018c188902c804f09840e04011810236f4006c007001e3bc41f183d51dd64a5c7774007801e3bc422d8007001a39840088dbd02223804013804507c63baa013c00108b6001c0068e61002236f40888e01021618846e7401180560004311845b001a120432a84871cc2001c08580811d060434700803d216609dc131826d04ca0f1c6d2400d8002001c08590fe800f003c778802b1de60fc402d80111b7a01840278e83010e02346998ee10092009c020800d1dda012c2228e2500b259a4730802d00ae01bc77480070d150166013804900c21b0436186830d2201f48d8823900dd015e0468ee1010e34cc000805b20de00b408d87ed01b63802025c02b001a3bb47798145088a3892020c04f1d0600446de802b1de6015c03b804b021e3bb40208eee80af003c778805b00563bcc1f880111b7a013c74180871a66023477084ad004e1e143c187870d061a343b091b100de0914208404f802236f40078ef100563bcc1f88001029212fc09d80591dd2013c71283e31dd612b43c2878b0d5a1b64adb815b1c02015c761405980563bcc09d800f1de212fc0a480111b7a01640ad947906223b840448d331d8611140338eec80b300ac779813b001e3bc425f83f100b100460078ef100563bcc1f88001010602047708e83097e04ec008804f1dd20c44a3c80598da21e04256404f81560a92008c00f1de200ac77980811d0612fc0418ee100fe34cc02d8e251d8635ec36a86d10db21a0c00887632972013c77694031dd6437429b8ef680af0ec4939405180322282016c0010c42188c0f881f700a100ae0078ef1005a3bac02b802b1a66576c33f873f23ca016202bc02b00ad01662208eec805700b4775807f005636f202bc443005a3bac0078ef11d860204963402d801e3bc401683f307de028c77b405185ba3b5a027cd3300b6597402e8dbd010654ba016c001001e3bc4016844108863bb4712805100ae34cc9548fc3009d015e0288eed00b602240438ee11d0604dc156822900ad014686080011a66083406d8e01014a0114062816104c60984186404fa176460c730402d9dd200b4741808d1dc2089c0278dbd010e34cc013804900c2000402d844108863bb47128143055a1a7c34c80db0e923af4700961902ee0294b158eee805b00b48608d32805b003c0168ef0809f003c778807f010234cc741802d888202a47764001805a36f40008eeb0057003c1f18ef08003430400080511dda00b402c8e83011a3b846998dbd00b6003c77883d507c63bbc775833f009e1a0c08990f90055013e000802d1b7a003c77883d51dde0f8c775833f05423984b2893e300a23bb402c8e83011a3b841f7804f088618947128583027a4e0477b40599a66003c0548ef0805b01447768001001e3bc403f80830102) (q (ReplayFast.packedGroup 6 0x762038c9ed240227aa02ec121195e2892019c94900cd00b60058455015600cc0168a1911ae02942ad85b116f2015460c80b11a5d00ce06f8ba1143200b45bc824911ae01540e786ef0fa25a32016c05d030e02945bc80090032005450c8b691746379c73b8ba1160600b41248b9d035202a429092b706a201c43b786ed006502a650c8b79174200b45b480410c5601a405285b502961064054405d830e26140048b6905de286400c8ba3008218ac03480a516f201742d88e7708322e8401680a880bb261400c8ba300122da41778a1900d201045bc805d06a2235c05c8055257a509a02ec0a52cb22e741d08523173e1904020862b00d202942ad8a19174209242dd805c81bf00245b440d59a8218f46a440a9881628645818b9d0352092493a81bd19a502965bc8b9b1432002446b805500160354581804106be02942d28ff501521ba43a58b9f073629ec2d58401173a06a405094670399029601680a481ab0ad45bc8a19173601041af88d700aa033c79f8d4d1f9649cc0e540cf856a0984062c811219102a63d48041160602a45ce8631035214b42dc85272d762e42054c0191746155406280a8805b033c5cd8a7b173e16645b48ba1049200b43ce87c7278e02a2016d4610059034eb3a91c0819f2da42a895e11742092446b931504b211545bc81f300aa3522052c0a516d1031631f84ff071e0314020835f11ae033c50c80551a5e430476740cf808201a41628a19031a2a5c12f8125016a1d345cf40c596f22e6c020835f11ae1b141398a1900aa46646af40b18ab618fc15a845516f228642ad88d700aa1b1458195e1173a4d6c6eb40a5814a02ae00c8ba2814b2e8412480a5015311545bc40a5974216845ce8b0303524f1c3e486eb0067073402a88d6805f00bc0198cfc81473ab475583931a4d01b6036849d0b42102c1ae926107d61844af8875481433f9c8b492d680fb1964aef407ba13e129203bc63f114101be042812e80d719d48f840678352000202dccc32a3d0126046808f06e90106020800b158e00b413082b504f60aa45e5806704aa012202cd5fb1aad01266248041158e00b400582b503ae310c130827b0326061c7f78043149201a402d821500920bbc4d9908d01224a0c1a180d2809309242cf8b570dd21ccc0e496370e6100b659780492b4600b400582b900972524000404980160b14016403da5fa59643f98047210500b60208ac7005a31242d9800b0dca31140248c4300822b1c025803c80930104563819b005a31240058041158e16cc59796592b4606f40058041158e156c5e580f1120e26cc0b481511d0d00b65978bcb00160104563802d188616d40cd96592b4606f4000804905ce0bbc5c389b30c7a2dfa024c00b00822b1c2da8a49049201240cd9659188a0c5486b8735170e1eaca3e94d9188d01260208ac705ea0bdc5c392c10336098c0728280805b29245e58249165e010456380690c52167c39e8b87005a0bd432e85b9227a44ec2ee8c4703a24f3a016c041158e01a45e58b2f149209242cf86290e7a2e1c27f802d04c601241078217042a0b940258657011202444868c470c823eec4d992b701f2048c1e6890701ae07f447d404980d22f2c5978a490492167c314873d170e13fc02c805700910166a91800a805b0104563806917962cbc52482490b3e18a439e8b8709fe002c016932b188e19047dd89b3049a098c01e8281188a33d407e81fd186e521c1e18f331e4e1564abf402d97962924124800b030e00b4035855900b201045638199032630045248273120e0cac02a935f188d01ae005802d0c7e29245e5806700d631240208ac700d2066c0cc8279188640448db8c47267e55342dc82ef05ce196c736854713662e1c22180f91b2d01ae0058041158e16cc3724067979600b4005957500b50196275819529da06d414c819c80b7016c6244063856a3c8a02ec5970f95016e5248249001600b415a8059920e29240058f230ab230043628424805b00b4025800b201e0ad4000402d805a012c00581a3056a002c31f80590abe3c4c15f4059801618fc7e58907179631145248c0100aa35041248c4922ce0164afd8d570bd61c7c023826121910166222843d0162564a025cb2f26b6568c0208ac70332012c02bc4550015012e52489070002002c600805f00aa18f469a402d849e002c597935b2b4600b2024c5d5180210641b580cb0db90106005804105522f2a020c05b00822cbc0248b8705ee01a43228057188618a4025805880b7012c0208b2f00922e1c17b864500d2312c313805984d6292202bc041165e01245c382f70c8a0bb4034957b00ae31246f2905f062a18040e881d30e6a311c38885ad1eb6568cafc40578ab601045978049170e097417693fd2bc24fec6238c450b72138407a404f8ab64ff2025c5a31892167462385a718860124020957b165e2e1c82f81d100d5012600580491892010459781f11492090c027804b0b624ff437281bd03f2568c77389b3011a3a1c0a889068097310c2d38a49031a18a4121804b00822cbc17681f100d2015c62286530b4e29240c680491892090c17681f10e761bbc38081c9040e068c0e891c1227607e448382f51366054418d405794923e6ca36404f9492090c0208b2f03e2156c2aa8c43188a568c0c6925328d9012e0248c490c8618443208c37188e) (ReplayFast.packedGroup 6 0x3c11688fe8093012407788bc809317540f8825911c6003c47f8049091221140094049809216e414e82850b460144124828b11fa06a432e81bd05ea33241354049850a0bb40288249001e23fc14580131bfa16b447e81730cae06a42448cc90375003e03188bd00d60144024812100ee22a4122800b03fe1f1c3e487190f56536400988fd00121544471825925ee33844688453001e23e2031c06300d701ac009406380a20124090807711520914005801301a623f42a88ea304b2018a069c07711520144024812103fe1f4439d87c70f66002c3eb813f11a207440bd82cd11c501de004807680d70124090800b0b7216ec0354077802601dc024812100a2238c12485970016154447e85bb0bba1f243d594d9117a02ae0cd8e7680ef0124090805111c609242cb800b1ef623f42dd863f0bba1f243d594d9056a22f2024c0490b72002c9fd801280930124009400f80a2238c454856f097a07e443c800f034e4222024c5b10016156c60c800d00a2578403b88a92b7e06e40048049033603c4007934c80ef034c05580770012238a069c62b11e902ae006849511f101de176800d11f20c3c2ce81f12bc223f427085b10ade0a2ca8f82b7001e074ca3288d080d711bc47e40518016114c44b80510032006c03b889880a3002c02884991125014603580ab0946115c00d889922b6227426f859901d60344028801b11320d744d440ab912e03ac24a80d3113655d405540eb80d6190c320889515222272070c00905723c4a069c01b113201447cb80b988aa0342055c88b112e01ac24a801b113218a4372871501a616cc17a889d111207e46f4888c80d7002c07080d10012223c05c8221112621bc055801b11320d7c02893a5113a49f42e688950cb61074253806a81c302e411080510036226431485612586223c8278457113a225cb6886410b32547a064d1b72cae09c205cc01b11320064006889700ef1df4449405180161154328864f003622640688009111e0bbc17682e710de2224446800b11260d7c028874b00ee02ae229889680ef0d7c32884090efa0e6c00c8ec107ae498a028c79d07be49e4284401b80a2114c44b8051112601a408e80770abe0344055886f017216841ad801b0ee902e617780b88157047444b805100ee157c068840f0aa2226c44980690156227407b85bb09c21f3c81a8795077a130c253953921c22252055c11d0b42014403b855f01a201a444984ed0b5a0d6c95b8895263e03243b74077912e04742ea88930c56014431982c30b42038443780ab113a19041e2888f057201da055c05109da4d4c0558643112a1bdc38340aba1aa0d449a981870b5a13b4070886f112618ac055819b1111038608e85a1112e224c315806900a21154068835b024616b42da889d111207e4320888d05d203ac48a80e08247014422a913501a2225c449863f024622548708ff3113a129c6fe90d51f66197c7eb84b4824758a4b5d928b22a50476449862b00a2225c00c85b10ab6115406893fd113a1904091888f278610242cd90e1078a0472091c2a900a1047644a962910dd02e6154888e814705a4b6880a280330034531801914ee048c519811d129a055444f8169025a293c05c8df70c7a37fa096c0b5024628cc08e894d025a04840068a63149e125c611835b259d047644f812d024200345318a4f024628cc08e954706b61e3c3b5931f08ee2962096c01908aa29da091c019055229da08fc2d10011047600c8a770552006453b82b51fde28cc00c8a77056a09840068a630c7e1154090889f02ae043413d80c7818e13ac70f410da4e6159c678844d0ae2023c38f402f9e260432014c029005d04662758290822301a409640eb8c8203aa083c2050209006e315801a81f7011c11940f58aa25422068c01300bb002451280fb00160a2c51b805d02fa048444880d113d2168c22989571475034600580fb00ba39dc4ff817d0242005451b8009144a046414585b501a212642d087210a76284a02ec00b01f6002451281190516066c4f482ed01ea044428a855b02420174a25809d147503d60838009144a066c4f482ed001603ec51b8119056a22444ff80f5147e04742298a3b00d2055c08f81210b624adc3b98a39083a4c7c1a890d5148207e42ce924104ba284a08fc009144a0bb408c828b0b46547a08ec273021d04663158a3681f7002449f800d144a05a407d8113824228ec0aa82ef092e0a2c20c840d0b4232fc1608797022503ee448800d147624fc512815505de125c009800b01f616c42ad85230ee60d44b238a3682271f1c158410da2ce004a07dc0fb021a004c088c00b0336156c4f485a30241043e0398012821b03ec08382730026066c02689e909da167452041078c7e002a07dc009144a061c49f8013033627a407d8121021a4c2c0fd81070e6616e437e961103a21ef2086c009144a05444484107801607ec10585b9053903ee009800b127e002451282ef051600342ad8a3b02aa125c02dc16900b503d62758551051603d49a993f320e22afc09089e908a628ec51b8891081a481412d40f58aa213ac31f90110a9209cc710409d881a027205dc5a10cee1d5c3d0926706ba136c05d40e589da173408c40e38c8a01a4020862b2cf2485c97d40df919234b2058c069030a0102055c147020e0572054ce311a92036c70240a584a6)))) (q (q (ReplayFast.packedGroup 6 0xc440148061221e014c261868f0d1608c43c786a506f21e7405f8925271e24b201fc067002e002c00e82b508a6021404780e108ee09e401f807917fe1b3c8a890d10b8d01e600b803f0016007413c806700ae0ad42298085011e04cc32a86e502564dfc808809101c211dc13980590d8a011c085855b033e146c07293c30d9607e46e18095061a0644007801b0062356494c96cf052604e401480bd20421a8417b82f906f2231a033c00b002e007415a805708a6038423b827300b21b14023827900f200bc041800f0026043c2d8819b01ca4f0c0fc8bad11f50116022891c808f0074139800b068611540334017803a002c00b804704e60d0c033845706e6065c28892270a8a1292033c04706d9005e0338017010a019c00b807f0106015c03cc01d04e6002c15a80e100b200bc009810f06e9019e00580e1001a05a200bc06700ae002c00e82b526fe09cc02c960108a6040c7c884a5002e4b9c91390b080cf007400582b501c2019c03c9027003a4d3c13984171faa4ff4a3f822f0b664b9c03e807a80f30074139800b056a0b947ea807900b21b14070802f0126043c9fe934280f3002c82781e900f24b9a033c00b08aa019a04cceab1c6a38347388f111baa026479440a19c32349406d8df8813b0bdc4c5406d82c62392033c01d04e609e400586c508a601640338303003a09e400582b501c2409c5d693fd00da01a40c8941710fe21ec247888280db16c40cf851b01661b2a033c00b003a1b1413c82b501c2003c009855b175a064202cd0e913960e32017d0271acd00760058f130f82002ca14801d03725b9c0de401d80163c4c31f855b06d60074200802f00b2098415784450e3d01965d690292b51016600580e1003a1004789863f0ab60dac02c802e80c701943704059801618fc38f84411eae00ea029c87d1a61007600e800b0c7e17ac32d855b28523c4c070806300b2014c539406384c210ec22185f280b3002c00e808b0c7e17ac32d808f099e50a422085f5005e06f4221806300ce38f4b7180590ae2002c31f855b005e03841ae822a80b3344c02a8d231a8234446a781c100b204dc11483fd2dda045c33740678016022c31f85eb0cb63c4ca1484410bea156c017805100da03cc033892480db228c032c001038a3532031c00b003a18fc2f5865b099e129c2ad802f00c623144618069117e12ec261835f27262302031c00b0c7e17ac32d8443285206f404580e1011e133c220855b005e018cb71835f14022ccc02a805880c72c545a281570ae100760058f13005e0074031844100ca02ba031c01d001618fc789802f00c60984057803b00cb49cc38f4063801618fc00e8f13005e018c131803b0f821c7a031c00b01c21ffa02dc8eb117623bc36688ec80a7098c062401d80163c4c00e863e807b18f475b40318062003401640318016047401881ab00a6237c46e8597007a21d424b805b00ca415a02dc05311be00c446e803d0016505c162861900a2236c61988b88063014c46f803d0016016c018941700120ae40e380a111b1016e005845500c601b402d88d880db013c005406380a6237c005806311b2157c007840f097a106431e8ce7007a21d402988df0b42002c03188d90abe003c06c88d280c7002c02d855911b6018c61c81a111a5018e469805311be10341b08dc502e1016e007805311be167c314803d10ea125c1ae806d114a16bc05d87d302fe234a029c03d10ea125c005805b00a64ff482780630ab6003c46d88d91f2e49f461c405b81c2505a029c8dd007a21d424b800b00a6156c2b088d90312003a029c8dd0b3606ac01e88750016014c24b84bd061e055402d403d801600f446e809d0b9a196c253904f001e49f446a8ff311a5027607580650016237c07b88a500ae027415488ce813b168c187943f048e027461c84a11b023614213936d097611dc8ac8d9e81ef237c01e88dd001616bc8f992b70912235446980f7023b115400740f7883a3fcc1ad84a7086641fc32d40eb807a23740058dfd11b2018c46f80a18efa234a031c55527f900f601e806311b5019631588d2807b00f446c88d30a4e1df446a917d11bd00f60058455001e190425e846f0aa257840ef85b911be234c0348597081e18ac8fa80a10b6a0464032803c80c7018c46a800b08aa003c87088d280c714942b7800b09424db425d82f510124b9c22a88a520d218fc725855b00a2233c03188d88143229400582ed0572233a029c0e1119d011647488c30352014c491891f12364ba407588af0142011449040a1835214940de800109c216cc06985b90142505436687a90bda17bc3d98f371e01034e06992e681d7090c0c682ce81a7195431e846080f319542b08415180501de173857c80d716cc2e682550bf6021484e8c1c80c701e4acb404f8b5a13b49a991350e0d0126461855b0abe1544490891d00a218c40d4800911d209240e486e90dce1dac386872f2bf25364016891f04c613b42d68625084e013402093b91221003e005800f11fe0124090804f002501260058009009222a403188bd0156004a031c00f11fe018c4688013033651f2031c8e300a2092400788ff05ce435c09288fc8093238c0288249001e23fc176804911a2018c45e90d7045a23f2031c5d503e2096447180510492003c47f82b504c2018c791856709da189415a8fb080c7) (q (ReplayFast.packedGroup 6 0x322008c00b01de0e64131830f00b200bc30f8011010e05a4040808f03f209340fe80fd079a008cad4825f0c7a201422588fa8047002c1318037024e046c31e865705ca084c7df4011805e0164077800d001600440fc8023006e18f42ac8d7f0f8200d201bc00b04c607f430f800d08aa388400992731109008e126800b2b52097c056863d03260d1c0114035801603bc13181fd073240a401a863d0ab25b8c0658012806b187c023800a802300bc30f800b01de0074187800d006a096401b94cd1a3200440db863d087a152201bc61f04c656a412f80b710d100d630f800b01de00d4ad4825f0c7a10f440240359b9e533468c8043006e00440db803c805f01640058041003a0e64131830f0c4a017c22a800b0c7a03bc94982630c4a0c3c00680130692152c01a825f0d8a466420c802e806b002c31e8cf104f249cc01a80911d6d017e00580ef04c6003431f80652b52156467a801300ce04341af938c80b30074187800d0016154498a825903f2009c99282f5007e0104014c0690c5609ac04f8028807f0c3c0b486411916401c1248cb6805301a4315830f1f5e016481f401d861e00340058019003a297c02f8a0500d20104315806b0c7e00a427593151bfa27bc01f81b314c20bb4a20873d0c821dc401682b30ea2061c12f402980d60104034805f003a297c00680190016297403d802d04c60324530864100f2007452f805f00d6002c006801900d2010452e807b005a098c06482ef05da25144f7824d005203f467a88ac80f719141738079830a02e2035c04100a2017c00e8a5f061e003400c800b0c7a15442ac806514ba03441af8067005a191417380b080cf002c2ac85510c7a003413195a90f82005c0868cf11a9a05240f6405f803a297c006801900160ad4077802d0c7e077c32282e70ab2297405880d0803b00340058525003a281415a923b00bb031c86f401d803a00b41318525001a017417a865f0cba44b421d913d2969017600e802d001601741318525001a006422a80d108325d2c02089b906b6558c4f7824d00be4394a0d8d6680bb007401680510a4a0c3cb68894505de0174529806705ea0c5c399876b23260102033c263001a197c32e82e1225a44f4083405d803a00b41318525001a017417a865f0cba0b7c170912d099a11cc8f9405d928a0bbc18796d102d20c5c39b8677001a006400584552d76044c2dc8db6803b0a14292830f00160af45d6801d14a60174b68842f01ce115425d8c212c010176142830f08ed0076173825d0c8a18c40068019001600740338069008210746cd8a5d0abe075402e406785ee0b9c322830f001a00640338315007e03c452e81a10081019e17386450e6601a4020862b0b421e5a00ec30f2da200744a24061816e03fc851405ba6c21e9437781c903522c4c176958880b3054c1228052807f54344f7402b82d200640a986de803b03b4217401b81ae4dfc16386ce802f0b8c29b826f0cb50036005801d0c7a00342e7800b003a0ad40158017086206dc4e5854a801b002c00e82b5037a006c9fe802b002e10c401f8057001a098c8a3947f0b1e2ad2006c01d001a016c13a8cf10106016202dc00b01c2007415a8bad08a60034015801700fe020c035403f8016007415a81bd01c200ac229816900364ff40068017007e195c02b801320d20dac1e6806703d62eb4030810500b201ac045827d061a000c02d81ee80d70dac0b48eb700a25b4465480a080b30034009800b003a114c015801701c209d493980591d6e028a033c26312d6451a02dc115000a014e02d8066807f006c00593fd0056005c21881e908aa006c006802b002e002c00e82b5007e098c8a3818b00b240a4b00403f8016007415a80e10056114ca1a87fe8037005c12a801a80630644028401b8b664df42ff400d802e002c2ad85b1001a39a412a800d801600742ad80170b62148c86082b527e606f46f384f10c42136c070802b001a05a489181e9007e08dc9fd85b900a62eb4035801b269a401c0c8803100ce16740e985770f761c0470b8edf038634f200dc1690322006a037d6d1052d01ae2d8855b0a461154af4406790e2229c0aa88ae80b72574203895480a7451c43382e4807f002c2ad80170b62148c01585ff075a00fcaf49146807f002c00e82b5002e16c42ad85230bfe0eb49f981bd21823adc00d80e1005600340b48bad2bd20642015c017001605f4015800d00a6002c2d581f9007e11540c7403f802e016c32a800b003a0ad40708067050207f40608455007e004c02c8d67011e01ba030c00b003a0ad4070806080cf002c00e82b504ea099c32a80e1007e52f2030c5e914e500fe23b81088057002c00e863d007e002c00e82b50056005c03080672da617fa033c0170502451c95b9181011a020c095403f8016007415a802b2896014c00b80e104ea3d9c02d93fd012e07e40308eb701221ffc220803e80c3002c95b93fd00a6512c0fc8b952aaa195c24480e100a2086411a8385051a00a202dc01d0c7a002a029c0170349011e710803f88aa207a014c04114a629742938a60802f002c00e82b501c2061c13c8273002e042c02380570d8a0164229806900ce1004048808f010a4044099812b0caa4dfc372803f00d608740cd80d322ee004c2dc85eb0cbe3564253819103e2014402d92992d9e0a4c0228d03029e) (ReplayFast.packedGroup 6 0x760cd827a8023002c15a805d00160ad431f8261001a0afc2ac80130022033c01d801b9afe1c7a008cfcb24e644c2004c00d00160044004801b05520ad45f088e9145618fc15f85590026015415a8041019e437c1af8fcb1a99006e00582a90016006c0de800900222f844748a2b16262f8c0d480010c7a0104015805506be54a200dc0090022002c162839917c228ac00e802f0c7a01a4020801b04e6115400991990d8a0154990401b80160b148db8be517c2097c05a801a805f00440048399003a002c1628a2b162618fc03280010ab2004c02a802f04be3efc9398ebd1a2202341868f3c805f004400582c514560e64004863f0ab2004c02a801d162600040328be11f9634441448d4b00820d7c033830c803b002c162801d005b18fc12890111f7d007600582c517c218f401180690082097c05a827501922f9400dc74d00550026005801b003a002480881b701ea1154a774009803a13ac00581df0aa200440138a2b00124aac02b81f31c4209cc75b401d804e006c0048011001a002c0de801c804f047c005401d97ce28ac5898be30352000431e802f1dce5434554401b804e002a004c00d0016006c013800880370b142a8969080130044006800b037a002415c863d04b2066c5f1825914562f9c956935321822f942dd82ba80130044005863f0abe00245158b1300662f8a008c00d00160c3c008802d0036007412c80ab03364b041868119091219742dc85d3010613b41d0935323d2029c1a887fd03a20a0c02080b508721dbc3b4867720aa3dfc5a58db71645007600d800b003a009e15a805c803b006c008802d05ce0074187800d00162eb401381bd006a00dc31f802f007200f475b827912d257d486b88c2807b003486090d5164d00de01a800b004e06f41878011175a006c00e800d006e43047e583a1164d00de31e8ebd030e066c024803901aa38bc06e8e8e806b002c01381bd061e00445d6801b003a00340438169011e1ffc1868081164e33042d684ed00724adc22084550876013c726863d252e1c7c9248b22804f004400d802d00d2010401a800b001a37f42a89315004e13ac173864520224a4c28f841b2a2900d600581df0aa209f4955402380160ad4808401b803600d4187801104e6002c31e82b5001a1ffc0fe8037004611040a6403788aa1b1201ac01b002200d401b803d00fe021c01f866504ce0a0201fc00b003618f415a8035037a00741878037007a021c0088089022a01043158069005a0b9c322800d019a4e340a9859f0492038c03b8970807b002c15a81bd0c7a0044016801d061e003475b8237011a096418687ff0cba0a042e9826723e616bc04186652daa087c29981d1195500de005801b056a00d40de863d00220074187827500ae004c9398cf1004a3ada01ac00b00360ad412f803508aa49ca01ac01b0016004400e830f005200ae22a80128053002c15a825f04ea18f41c78cf1004a3adc18680e8804b002c31e82b5012226d43ff401b802200b400e830f001a002c31f801b07321564009802521be2eb4128825f016a49cc75e808d04b20c340928dad05ee0442012c00b0c7e3f2c00e801b073215640098055001a009413080cf002e353438f8167012209246a04025801618fc00d85591f9600741cc801300aa0044187800d175a009406a808d04b20c3468581930332197413b89d2804b01040c3800b0c7e1564009830f001a092401c8c8102ce04940cc8d4d191642147c4960118cd006e005800d24750046006800b04c6004400d863f1f7e01cc91d401b81de00440de801d061e0034005863d004a00a4015801b011a022401a80f103360aec4a8934c806b098c008800b004a003400d880908820224048863d03fa053200dc01d0056092401480110016009431e80ef037a0c3c01780450036022c860807f1e6a3ca41f18dca8037002c31e80ef037a3adc13c80a901de098c00d402b8052002c31e80ef002206f4187800d006a00dc6408cc101e2066c03f802a806f003400e80ef002206f4005863d190e2d2c0d480351dce00946458921008244b417a803721823a0201bceb70e0a34d413c92dd1c061e6c06d870d051d00d6008800d190e00740778b4b03522484012800b0c7a06f404680891012110c7138e8701ba34d2017ccc103360aaa014c04100220034012912d05ea0074187825903f2009c01f8028804b002c31e8263004a13b40269352804b002c31e80ef002206f400e830f001a00bc0128b45190231f40d482491dce023412c8e87006a4e32012c263005e0b94012947d0332018401780251aa200d6a3e819904c60b9485480f921463904ace8074804b18a489d82f5001618f40778011037a0074187800d04b2009401c8035215200dc6718ee703522d2c54184751bc900de6438ae11efa35cc6314035801a007401c830f04b2002c31e801101de05a401b402f801618f40778011037a0074187800d03c60964012802f02d200d401c8037806e321c066954a807309241218ae4806f00741878169001a0964005863d1d2a054c029818d00b500d60b48259168a31f49c681dd1ff900be0f2800b0c7a098c01780c101861e34720402f83c6098c8a394bf17fe3fe41b98039005e18942c2865b01361104047814c805f0034005861f1c420534011c455083100460778263001600446fe82712576))) (q (q (ReplayFast.packedGroup 5 0x7c253929909aa1afc0a9402d8016000415c800d04e618f400b90d5002201342758b26802f000400b8273233200ae288804c802f005c013c3432bba0a02010c16900de034200bc0110002001c7d981bd2182188413a826704c6035cb008109002e0daa00dceb70152014200bc00b000218f415c8011001a41c428e82590caa3adca5e8051044a25a2003c00b0c7a001c1a48e21087a1c1c13a825e800f002c31e8e5905c6001ca7094ef1f1d001ea268d8f04bd0006008800d001618fc00382c50aa215640098021004e00ac00b8001014a179412c88a301f63af2000c00b000e0b14008863f0ab2000423b8551024a05b41b583cd0716481a000c02b0022002c00382c5004e000431f80210aa2156400981690036348c0e181c51cf63a3c0488f5f216e118a00dc017001618fc00385510ab2004c1628009001a054c9c684c100d9005e005863f000e156400880210aa2004c006802d04c63efc8cc8017003500b6008800b0c7e001c01082c500ca00ac2a8855900260154688802700021494004802d1aa61014a41830d1a9500b6003800b0056004416280270c7e0084032808f01221ffc6858ebd087609dc8fb8a728057002c31f80070aa215640098011058a0194004800d003201442078069043200bc0158a1b145a0b9c04e8a068057003400c802b005900be028800b0c7e15442ac8013058a003413195a900ce04340ab81b0805b103c50a8a1124ca1e3c40a402b801a00642cf864520ae0b9c3be8a26804f00b40054021801615647e5927304bd001e005800d2476002c00881bd0c7e002400680270abe019400387c11afe01a423b802f0a2e144ca778fb310220db47df827b0506195c19f92f3016a04a4253802b004256ec11b8cb10b7200cc068804b006a4b946a94035881a0482019c7c10066102402580df0386354a019c01913721782015c06904b23af400c80d1137200ac261402f804e0044003800b0c7e157c23b800d1afe1f0403281bd00124ac412c802f0e3e03440078ebd28d63ec4285807304ee56f42278d0b035a0ef42538149108219f4a57402f86925d2c8ac801d0b5a0e841318c06803b00342208808800f009c006800b002206f431f855f003a1f040048065000e00bc0cd816904ee342c129800f04b2145c6bf941906fa1c7c0318dc922b23412017cebd04b24ac4af48282800f1f0413181690032014406896d1081e342c13b800725620e845c181b322ba35fc9508cbf27690076013800d003a09640088065001618fc2af81bd00125d2cb00807304fe49cc75e806902d2006402880d12da2342c20780b5099200ae3c787930ed619dc0b78f8100e1) (ReplayFast.packedGroup 4 0x5940f381dd013200141af8958802f3adc018401586d60044000800704ea097c0068013001606f400482370c7a063c75b8ca913721fd2003c00b00020ae4008800f175a002411b863d002a005c860800719e243240de833b1d6e05a40184017802a002c000899b0c7a003400b818f0545005e00a8013001e266c004823702f2002c000863d057200440518eb7005206f200ac0110002266c0048237001618f415c800d03e6009c07a80150a3d003e0088001001618f413191472052266cb00800f26a62dfc4b58bb92bba4ab2007d14724e60004131899b001618f4006801319e22212004c001001618f40068017001e00241319147133649cc00c82a280130044000800b057209a4007801700220004005863d0032004c00482751cb24d7400d808b01123cd479483911e55006e0058001057200445d6863d004a006a00cc00f002e002c000863d0572004400681f3255a03d428f8259002b06f420c8eb7002a0082004c00f02f2004c00780170022000400580690c7a0ae4004800d029a00943ff84a708764a4c53996d30b7230ec00c400f800209cc4cd800f00021b1400b800b0c7a0034151400f80021b14011827304f2005c008800b00d218f415c8009001a452c0cb90d504b200b4a3f81f9009a4dfc0b4861f069225a42278051001e)) (q (ReplayFast.packedGroup 2 0x340cd802b110a03440908245299d000e004823700220004005863d057200340078bad000e188413a826704be06f400181f326a6147420c8eb7003a19540109601132d000e00580110002001c13a825f037a099c13286230572003c5d68009046e18f4006801306d600540b48101002e022c03f827d0006) (ReplayFast.packedGroup 1 0x16114c00584550016000431e800d000609cc362899b000a466415140058002000c139899b0d8a0024005863d0572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43844 : (runProg 6 (evenMask 217) (s43844,get4 s43844 0) p43844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h52 h64 h72 h76 h84 h90 h94 h106 h107 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43844 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3977 u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R (R Z5092 u84 84) u106 106),Z1088,Z1088⟩,⟨Z2030,(R Z5665 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2933 57),(R Z7097 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4746 u76 76),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5214,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2344 u125 125),Z5840,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4846 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1578 u63 63),Z5423,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2581 u52 52),Z6726,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3534,(R Z7625 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R Z4969 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),Z5529,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2755,Z6893,Z2755,Z2755⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4213 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),(R Z5112 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2100 57),Z5691,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4766 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z5866,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,(R (R Z7451 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z683,(R Z4886 u76 76),Z683,Z683⟩,⟨Z1638,Z5446,Z1638,Z1638⟩,⟨(R Z2611 u122 122),Z6782,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3596,(R Z7692 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z913 u84 84),(R Z4992 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1847,Z5569,Z1847,Z1847⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6919,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4489,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,(R Z5134 u84 84),Z1191,Z1191⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5766 u106 106),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7267,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4805 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1450,Z5255,Z1450,Z1450⟩,⟨Z2469,Z6331,Z2469,Z2469⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4911 u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5485,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z6829 u28 28),Z2655,Z2655⟩,⟨Z3644,(R Z7747 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z971,Z5030,Z971,Z971⟩,⟨(R u38 Z1876 38),Z5593,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2831,(R Z6969 u52 52),Z2831,Z2831⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4683,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5174 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2306,Z5817,Z2306,Z2306⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7322 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4824 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5293,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6525 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u72 Z798 72),Z4932,(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R u38 Z1729 38),Z5506,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2709,(R Z6867 u52 52),Z2709,Z2709⟩,⟨Z3692,(R Z7810 u52 52),Z3692,Z3692⟩⟩,⟨⟨Z1056,Z5054,Z1056,Z1056⟩,⟨(R u38 Z1936 38),Z5632,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7043 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4031 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,(R Z5097 u84 84),Z1100,Z1100⟩,⟨(R u38 Z2041 38),(R Z5669 u106 106),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z2938 57),Z7146,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4751 u76 76) u84 84),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨Z2348,Z5845,Z2348,Z2348⟩,⟨Z3359,(R Z7424 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4862 u76 76) u106 106),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u127 Z1586 127),Z5427,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2586 u52 52),Z6737,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3548,(R Z7644 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z868,Z4974,Z868,Z868⟩,⟨(R u107 Z1799 107),(R Z5545 u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2764,Z6898,Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R Z5119 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5696,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7227,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4772 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5240,Z1384,Z1384⟩,⟨Z2403,Z6031,Z2403,Z2403⟩,⟨Z3422,Z7465,Z3422,Z3422⟩⟩,⟨⟨Z696,(R Z4891 u76 76),Z696,Z696⟩,⟨(R (R Z1655 u94 94) u128 128),Z5451,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,⟨Z3609,(R Z7710 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z926,Z4997,Z926,Z926⟩,⟨(R u108 Z1853 108),Z5574,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6925,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4563 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1200,(R (R Z5150 u84 84) u106 106),Z1200,Z1200⟩,⟨(R u107 Z2228 107),(R Z5771 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3182 62),Z7293,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z496,(R Z4809 u76 76),Z496,Z496⟩,⟨Z1461,(R Z5271 u106 106),Z1461,Z1461⟩,⟨(R (R Z2480 u44 44) u64 64),Z6405,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3454,(R Z7526 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4916 u84 84),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5490,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u123 123),(R Z6837 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3651,(R (R Z7757 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5037,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5609 u106 106),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R Z2851 u63 63),Z6987,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3828⟩⟩,⟨⟨⟨Z247,Z4699,Z247,Z247⟩,⟨(R u121 Z1274 121),(R Z5179 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,Z5821,Z2318,Z2318⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩,⟨⟨Z602,(R Z4831 u76 76),Z602,Z602⟩,⟨(R u62 Z1509 62),Z5299,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2525 57),(R (R Z6561 u28 28) u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3509,(R Z7588 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4952,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1754,Z5514,Z1754,Z1754⟩,⟨(R Z2716 u84 84),Z6877,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3707,Z7818,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5061 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u38 Z1949 38),Z5636,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2908,(R Z7058 u28 28),Z2908,Z2908⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4143 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5102 u84 84),Z1108,Z1108⟩,⟨(R Z2055 u8 8),Z5682,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z2942 57),(R Z7165 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4756 u76 76) u84 84),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R Z1363 u28 28),Z5223,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),Z5853,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3376,Z7437,Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4876 u76 76),Z657,Z657⟩,⟨Z1614,Z5435,Z1614,Z1614⟩,⟨Z2596,(R Z6754 u28 28),Z2596,Z2596⟩,⟨Z3575,(R Z7665 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R Z885 u26 26),Z4979,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1819,Z5559,Z1819,Z1819⟩,⟨(R Z2770 u125 125),Z6905,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5123 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5702,Z2145,Z2145⟩,⟨(R u57 Z3033 57),(R Z7246 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4778 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1393 u123 123),Z5244,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6271,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3428,(R Z7491 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u94 94),(R Z4898 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5467 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,Z6807,Z2640,Z2640⟩,⟨Z3614,Z7720,Z3614,Z3614⟩⟩,⟨⟨Z941,(R Z5013 u106 106),Z941,Z941⟩,⟨(R u108 Z1859 108),Z5579,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2809 126),(R Z6936 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3801⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨(R u72 Z1222 72),(R (R Z5155 u84 84) u106 106),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5776 u106 106),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u62 Z3193 62),Z7299,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4814 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1471,(R Z5275 u106 106),Z1471,Z1471⟩,⟨(R u108 Z2487 108),Z6429,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3469,(R Z7555 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z770,Z4922,Z770,Z770⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨Z2694,(R Z6842 u28 28),Z2694,Z2694⟩,⟨Z3663,(R Z7780 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z1023,Z5042,Z1023,Z1023⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5613 u106 106),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u127 Z2862 127),(R Z6996 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4734 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 Z1280 121),(R Z5185 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z5826,Z2323,Z2323⟩,⟨Z3327,(R Z7375 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z618,(R Z4835 u76 76),Z618,Z618⟩,⟨(R u62 Z1520 62),Z5304,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z7592 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z5518,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2729,Z6885,Z2729,Z2729⟩,⟨Z3713,(R Z7830 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z1076,(R Z5067 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5641,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2916,Z7068,Z2916,Z2916⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4183 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),(R Z5108 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5687,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z2946 57),Z7194,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4762 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5858,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3385,(R Z7445 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z677,(R Z4881 u76 76),Z677,Z677⟩,⟨(R Z1630 u64 64),Z5439,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2605,Z6771,Z2605,Z2605⟩,⟨Z3591,(R Z7680 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u90 Z907 90),Z4986,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5564,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u62 Z2777 62),Z6911,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4447,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1183,(R Z5130 u84 84),Z1183,Z1183⟩,⟨(R Z2162 u44 44),(R Z5762 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7252 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z453,(R Z4799 u76 76),Z453,Z453⟩,⟨(R u90 Z1433 90),Z5251,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6309 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3437,(R Z7502 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R Z4906 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R Z5471 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,(R Z6819 u28 28),Z2646,Z2646⟩,⟨Z3618,(R Z7741 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5017 u106 106),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z1864 108),(R Z5588 u106 106),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2825,(R Z6957 u52 52),Z2825,Z2825⟩,Z3808⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4675,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5169 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z5781 u106 106),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u127 Z3257 127),Z7306,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z547,(R Z4820 u76 76),Z547,Z547⟩,⟨Z1485,Z5288,Z1485,Z1485⟩,⟨(R Z2504 u128 128),(R Z6495 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3475,Z7570,Z3475,Z3475⟩⟩,⟨⟨(R Z779 u8 8),(R Z4927 u106 106),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1720,Z5500,Z1720,Z1720⟩,⟨Z2700,(R Z6854 u52 52),Z2700,Z2700⟩,⟨Z3677,(R Z7801 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z1044,Z5048,Z1044,Z1044⟩,⟨(R u38 Z1931 38),Z5626,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2894,(R Z7025 u52 52),Z2894,Z2894⟩,Z3839⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4739 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1328 90),Z5208,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,⟨Z3337,Z7400,Z3337,Z3337⟩⟩,⟨⟨Z631,(R Z4842 u76 76),Z631,Z631⟩,⟨Z1555,Z5310,Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z6719,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z7606,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),Z4963,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5525,Z1771,Z1771⟩,⟨Z2743,Z6889,Z2743,Z2743⟩,Z3737⟩,⟨⟨Z1081,(R Z5071 u84 84),Z1081,Z1081⟩,⟨(R u7 Z1993 7),Z5647,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u128 128),Z7074,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3979 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1090,(R Z5094 u84 84),Z1090,Z1090⟩,⟨(R u38 Z2033 38),(R Z5666 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u57 Z2935 57),(R Z7105 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4747 u76 76),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5215,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2345 u125 125),Z5841,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,(R Z7413 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4847 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1579 u63 63),Z5424,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2582 u52 52),(R Z6729 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3545,(R Z7632 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),Z4971,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),Z5530,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z6894,Z2757,Z2757⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4233,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),(R Z5113 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z5693,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z7205 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4769 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5235,Z1378,Z1378⟩,⟨(R u126 Z2390 126),Z5869,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7452 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z685,(R Z4887 u76 76),Z685,Z685⟩,⟨Z1640,Z5447,Z1640,Z1640⟩,⟨(R Z2612 u122 122),(R Z6783 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3598,(R (R Z7695 u28 28) u52 52),Z3598,Z3598⟩⟩,⟨⟨Z917,Z4994,Z917,Z917⟩,⟨(R u108 Z1849 108),Z5570,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 Z2787 62),Z6920,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4491,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z5135 u84 84),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5768 u106 106),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7270 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4806 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1453,Z5256,Z1453,Z1453⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6341 u52 52),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3446,(R Z7520 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4913 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5486,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6831,Z2658,Z2658⟩,⟨Z3645,(R Z7749 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z973,Z5033,Z973,Z973⟩,⟨(R u38 Z1879 38),Z5594,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2832,Z6976,Z2832,Z2832⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4685,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2310,Z5818,Z2310,Z2310⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7324,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4826 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5294,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z6527 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3505,Z7580,Z3505,Z3505⟩⟩,⟨⟨(R u72 Z799 72),Z4933,(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R u38 Z1730 38),Z5509,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2713,Z6869,Z2713,Z2713⟩,⟨Z3696,Z7811,Z3696,Z3696⟩⟩,⟨⟨Z1058,(R Z5058 u84 84),Z1058,Z1058⟩,⟨(R u38 Z1937 38),Z5633,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7051 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4099,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,(R Z5098 u84 84),Z1101,Z1101⟩,⟨(R u38 Z2042 38),(R Z5670 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4753 u76 76) u84 84),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1359,Z5219,Z1359,Z1359⟩,⟨(R u62 Z2351 62),Z5847,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,Z7426,Z3372,Z3372⟩⟩,⟨⟨Z652,(R (R Z4864 u76 76) u106 106),Z652,Z652⟩,⟨(R u127 Z1592 127),Z5428,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2590,(R Z6738 u28 28),Z2590,Z2590⟩,⟨Z3550,(R Z7647 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z876,Z4975,Z876,Z876⟩,⟨(R u107 Z1805 107),(R Z5547 u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2766 u125 125),(R Z6899 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4245,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5120 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5698,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4774 u76 76) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u123 123),Z5241,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2405,Z6057,Z2405,Z2405⟩,⟨Z3424,(R Z7466 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z699 u94 94),(R Z4892 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5452,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z6795,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3610,(R Z7716 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z935,Z4998,Z935,Z935⟩,⟨Z1854,Z5575,Z1854,Z1854⟩,⟨(R u126 Z2800 126),Z6927,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4571 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u8 8),(R (R Z5151 u84 84) u106 106),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u107 Z2230 107),(R Z5772 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3183 62),Z7294,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z499,(R Z4810 u76 76),Z499,Z499⟩,⟨Z1464,(R Z5272 u106 106),Z1464,Z1464⟩,⟨(R u108 Z2481 108),(R Z6409 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3455,(R (R Z7529 u28 28) u52 52),Z3455,Z3455⟩⟩,⟨⟨Z764,(R Z4917 u84 84),Z764,Z764⟩,⟨(R u65 Z1703 65),Z5491,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u123 123),(R Z6839 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3653,(R (R Z7761 u28 28) u52 52),Z3653,Z3653⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5038,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z5610 u106 106),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨Z2852,(R Z6990 u52 52),Z2852,Z2852⟩,Z3829⟩⟩,⟨⟨⟨(R u38 Z265 38),Z4721,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u121 Z1276 121),(R Z5180 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨Z3321,(R Z7351 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z605,(R Z4832 u76 76),Z605,Z605⟩,⟨(R u62 Z1510 62),Z5300,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2535 121),(R (R Z6563 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3510,(R Z7589 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R (R Z1759 u102 102) u106 106),Z5515,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2717 u84 84),(R Z6881 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3708,Z7822,Z3708,Z3708⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5063 u84 84) u106 106),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u38 Z1950 38),Z5638,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2910,Z7060,Z2910,Z2910⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4167 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R Z5103 u84 84),Z1109,Z1109⟩,⟨Z2073,Z5683,Z2073,Z2073⟩,⟨(R u57 Z2943 57),Z7189,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1364 u28 28),(R Z5225 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2360 62),Z5854,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z7438,Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4877 u76 76),Z663,Z663⟩,⟨Z1620,Z5436,Z1620,Z1620⟩,⟨Z2598,Z6757,Z2598,Z2598⟩,⟨Z3577,Z7672,Z3577,Z3577⟩⟩,⟨⟨(R u90 Z895 90),(R Z4981 u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1822,Z5560,Z1822,Z1822⟩,⟨(R Z2771 u125 125),Z6906,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4403,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),(R Z5124 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u44 44),Z5703,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4780 u76 76),Z436,Z436⟩,⟨(R u90 Z1421 90),Z5245,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6299,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3430,Z7494,Z3430,Z3430⟩⟩,⟨⟨(R Z704 u94 94),(R Z4899 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1668 1),(R Z5468 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2642,(R Z6808 u28 28),Z2642,Z2642⟩,⟨Z3615,(R Z7721 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z943,(R Z5014 u106 106),Z943,Z943⟩,⟨Z1860,Z5581,Z1860,Z1860⟩,⟨(R u126 Z2813 126),Z6938,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3803⟩⟩,⟨⟨⟨Z155,Z4655,Z155,Z155⟩,⟨Z1223,(R Z5165 u84 84),Z1223,Z1223⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5777 u106 106),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7300,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4816 u76 76) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1472,Z5285,Z1472,Z1472⟩,⟨(R u108 Z2491 108),Z6431,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3470,(R Z7564 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z771,Z4923,Z771,Z771⟩,⟨(R u38 Z1713 38),Z5496,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2695,(R Z6843 u28 28),Z2695,Z2695⟩,⟨Z3672,(R Z7789 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z1032,Z5043,Z1032,Z1032⟩,⟨(R u38 Z1925 38),(R Z5614 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z6999 u28 28) u52 52),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4736 u76 76),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u90 Z1316 90),(R Z5187 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2325,Z5829,Z2325,Z2325⟩,⟨Z3328,Z7383,Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z4836 u76 76),Z620,Z620⟩,⟨(R Z1521 u26 26),Z5305,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u121 Z2544 121),Z6715,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z7594 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),Z4960,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5519,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2735,Z6886,Z2735,Z2735⟩,⟨Z3715,(R Z7835 u52 52),Z3715,Z3715⟩⟩,⟨⟨Z1077,(R Z5068 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5643,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2917,Z7069,Z2917,Z2917⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),(R Z5109 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4763 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5230,Z1370,Z1370⟩,⟨(R u62 Z2367 62),Z5860,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,(R Z7446 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z679,(R Z4883 u76 76),Z679,Z679⟩,⟨(R (R Z1631 u28 28) u64 64),Z5440,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2607 u122 122),(R Z6777 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3593,(R Z7688 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z908 90),Z4987,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5566,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6912,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4451,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,(R Z5131 u84 84),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5763 u106 106),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7255 u28 28) u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z455,(R Z4800 u76 76),Z455,Z455⟩,⟨(R (R Z1445 u76 76) u84 84),Z5252,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6311 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3439,(R Z7510 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),(R Z4907 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),Z5481,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2649,Z6824,Z2649,Z2649⟩,⟨Z3619,(R Z7742 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5018 u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1867,Z5590,Z1867,Z1867⟩,⟨Z2826,Z6960,Z2826,Z2826⟩,Z3809⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4677,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1235,(R Z5170 u84 84),Z1235,Z1235⟩,⟨Z2295,(R Z5783 u106 106),Z2295,Z2295⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7312,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z548,(R Z4821 u76 76),Z548,Z548⟩,⟨Z1487,Z5289,Z1487,Z1487⟩,⟨Z2507,Z6497,Z2507,Z2507⟩,⟨Z3489,Z7572,Z3489,Z3489⟩⟩,⟨⟨(R Z780 u8 8),Z4929,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u38 Z1723 38),Z5501,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2703,Z6857,Z2703,Z2703⟩,⟨Z3679,Z7803,Z3679,Z3679⟩⟩,⟨⟨Z1046,Z5049,Z1046,Z1046⟩,⟨(R u38 Z1933 38),Z5628,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7029 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4741 u76 76) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5209,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2336,Z5835,Z2336,Z2336⟩,⟨Z3339,(R Z7401 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z632,(R Z4843 u76 76),Z632,Z632⟩,⟨Z1559,Z5418,Z1559,Z1559⟩,⟨(R u121 Z2551 121),Z6720,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,(R Z7610 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5526,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2744,Z6890,Z2744,Z2744⟩,Z3738⟩,⟨⟨Z1082,(R Z5088 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5648,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2928 u128 128),Z7075,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3989 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1093,(R Z5095 u84 84),Z1093,Z1093⟩,⟨Z2035,(R Z5667 u106 106),Z2035,Z2035⟩,⟨(R u57 Z2936 57),(R Z7126 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4748 u76 76),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z5843,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7417,Z3355,Z3355⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4860 u76 76) u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1580,Z5425,Z1580,Z1580⟩,⟨(R Z2584 u52 52),Z6732,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3546,(R Z7633 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z859,Z4972,Z859,Z859⟩,⟨(R u107 Z1793 107),(R Z5543 u106 106),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2758,Z6895,Z2758,Z2758⟩,Z3753⟩⟩,⟨⟨⟨Z35,Z4235,Z35,Z35⟩,⟨(R u7 Z1135 7),(R Z5115 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2105 u43 43),Z5694,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7217 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4770 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R Z5237 u106 106),Z1379,Z1379⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6023 u52 52),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3415,Z7462,Z3415,Z3415⟩⟩,⟨⟨Z687,(R Z4889 u76 76),Z687,Z687⟩,⟨(R Z1653 u94 94),Z5448,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2613,Z6785,Z2613,Z2613⟩,⟨Z3599,Z7705,Z3599,Z3599⟩⟩,⟨⟨Z919,Z4995,Z919,Z919⟩,⟨Z1850,Z5572,Z1850,Z1850⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6922 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R Z5136 u84 84),Z1195,Z1195⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5769 u106 106),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7278,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4807 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1455,(R Z5269 u106 106),Z1455,Z1455⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6343 u52 52),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3449,(R Z7524 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z4914 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5488,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u123 123),Z6832,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3647,(R (R Z7752 u28 28) u52 52),Z3647,Z3647⟩⟩,⟨⟨Z976,Z5034,Z976,Z976⟩,⟨Z1897,Z5595,Z1897,Z1897⟩,⟨Z2848,(R Z6980 u52 52),Z2848,Z2848⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4687,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2313,Z5819,Z2313,Z2313⟩,⟨Z3317,(R Z7330 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4828 u76 76) u106 106),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5295,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2522 57),(R Z6549 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,Z7581,Z3506,Z3506⟩⟩,⟨⟨Z800,Z4934,Z800,Z800⟩,⟨(R u38 Z1731 38),(R Z5511 u106 106),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R Z2714 u84 84),(R Z6872 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3699,(R Z7815 u52 52),Z3699,Z3699⟩⟩,⟨⟨Z1067,(R Z5059 u84 84),Z1067,Z1067⟩,⟨(R u38 Z1945 38),Z5634,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2905,Z7054,Z2905,Z2905⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4103,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1102,(R Z5099 u84 84),Z1102,Z1102⟩,⟨(R u38 Z2044 38),Z5680,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u57 Z2940 57),(R Z7150 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4754 u76 76) u84 84),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1361,Z5220,Z1361,Z1361⟩,⟨(R u62 Z2354 62),Z5848,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,Z7427,Z3373,Z3373⟩⟩,⟨⟨Z653,(R (R Z4865 u76 76) u106 106),Z653,Z653⟩,⟨(R (R Z1600 u79 79) u87 87),Z5429,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2592,(R Z6746 u52 52),Z2592,Z2592⟩,⟨Z3572,(R (R Z7650 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨Z877,Z4976,Z877,Z877⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5548 u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2767 u125 125),Z6900,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z5121 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5699,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7232,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4776 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u123 123),Z5242,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2423 u43 43),(R Z6095 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,(R Z7472 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u94 94),(R Z4894 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5465 u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),(R Z6796 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3611,Z7717,Z3611,Z3611⟩⟩,⟨⟨Z938,Z4999,Z938,Z938⟩,⟨(R u108 Z1855 108),Z5577,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2803 126),Z6932,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4577 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u8 8),(R (R Z5153 u84 84) u106 106),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u107 Z2233 107),(R Z5774 u106 106),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),Z7296,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z514,(R Z4811 u76 76),Z514,Z514⟩,⟨Z1469,(R Z5273 u106 106),Z1469,Z1469⟩,⟨Z2482,(R Z6411 u28 28),Z2482,Z2482⟩,⟨Z3456,(R Z7530 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z765,(R Z4918 u84 84),Z765,Z765⟩,⟨(R u65 Z1704 65),Z5492,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u123 123),(R Z6840 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3656,(R Z7762 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5039,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R Z5611 u106 106),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u127 Z2853 127),(R Z6993 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4723,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u121 Z1277 121),(R Z5181 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,Z5824,Z2320,Z2320⟩,⟨Z3322,(R Z7355 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4833 u76 76),Z609,Z609⟩,⟨(R u62 Z1515 62),Z5301,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2538 121),Z6611,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,(R Z7590 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),(R Z4956 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5516,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2718 u84 84),(R Z6883 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3710,(R Z7825 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z1074 u69 69),(R Z5065 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1981 7),Z5639,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,Z7061,Z2911,Z2911⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4171 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5105 u84 84) u106 106),Z1114,Z1114⟩,⟨(R u72 Z2075 72),Z5684,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u57 Z2944 57),Z7191,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,(R (R Z4760 u76 76) u84 84),Z387,Z387⟩,⟨(R Z1365 u28 28),Z5227,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5855,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3382,(R Z7442 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z675,(R Z4879 u76 76),Z675,Z675⟩,⟨(R (R Z1628 u28 28) u64 64),Z5437,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2599,(R Z6762 u52 52),Z2599,Z2599⟩,⟨Z3579,Z7673,Z3579,Z3579⟩⟩,⟨⟨Z897,Z4984,Z897,Z897⟩,⟨Z1825,Z5562,Z1825,Z1825⟩,⟨Z2772,(R Z6907 u28 28),Z2772,Z2772⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4423,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),(R Z5125 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u44 44),Z5705,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7249 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z440,(R Z4781 u76 76),Z440,Z440⟩,⟨(R u90 Z1424 90),(R Z5248 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2428 107),Z6305,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3433,Z7495,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z707 7),(R Z4901 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1669 1),(R Z5469 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2643,(R Z6816 u52 52),Z2643,Z2643⟩,⟨Z3616,(R Z7725 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z958,(R Z5015 u106 106),Z958,Z958⟩,⟨(R u108 Z1861 108),Z5582,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2816 126),Z6939,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3805⟩⟩,⟨⟨⟨Z161,Z4661,Z161,Z161⟩,⟨(R u72 Z1224 72),(R Z5166 u84 84),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5779 u106 106),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3207 126),Z7302,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4818 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1473,Z5286,Z1473,Z1473⟩,⟨(R u108 Z2493 108),(R Z6443 u52 52),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3471,(R Z7566 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨(R u38 Z1717 38),Z5497,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2697,(R (R Z6846 u28 28) u52 52),Z2697,Z2697⟩,⟨Z3674,Z7797,Z3674,Z3674⟩⟩,⟨⟨Z1038,Z5044,Z1038,Z1038⟩,⟨(R u38 Z1928 38),(R Z5615 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2878,(R Z7014 u52 52),Z2878,Z2878⟩,Z3835⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4737 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),(R Z5188 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2330,Z5830,Z2330,Z2330⟩,⟨Z3333,(R Z7390 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z621,(R (R Z4839 u76 76) u106 106),Z621,Z621⟩,⟨Z1553,Z5307,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6716,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R (R Z7595 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),Z4961,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5522 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2740,Z6887,Z2740,Z2740⟩,⟨Z3733,(R Z7848 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z1078,(R Z5069 u84 84),Z1078,Z1078⟩,⟨(R u7 Z1990 7),Z5644,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2923,Z7071,Z2923,Z2923⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4201,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),(R Z5110 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z5689,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z7200 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4764 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5231,Z1372,Z1372⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5863,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3388,(R Z7447 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z680,(R Z4884 u76 76),Z680,Z680⟩,⟨(R (R Z1632 u28 28) u64 64),Z5441,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2608 u122 122),Z6779,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3594,(R Z7689 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z909,Z4988,Z909,Z909⟩,⟨Z1845,Z5567,Z1845,Z1845⟩,⟨(R u62 Z2781 62),(R Z6915 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4473 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,(R Z5132 u84 84),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5764 u106 106),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u108 Z3117 108),(R Z7256 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4801 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1447,Z5253,Z1447,Z1447⟩,⟨Z2454,Z6319,Z2454,Z2454⟩,⟨Z3441,(R Z7512 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z4908 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6827 u52 52),Z2651,Z2651⟩,⟨Z3620,(R Z7743 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5019 u106 106),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨Z2828,(R Z6961 u28 28),Z2828,Z2828⟩,Z3818⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4679,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 Z1248 57),(R Z5172 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,(R Z5784 u106 106),Z2302,Z2302⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7318 u52 52),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z551,(R Z4822 u76 76),Z551,Z551⟩,⟨Z1490,Z5290,Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z6509,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7573,Z3498,Z3498⟩⟩,⟨⟨(R Z782 u8 8),Z4930,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u38 Z1724 38),Z5503,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2704,Z6858,Z2704,Z2704⟩,⟨Z3689,(R Z7806 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z1049,Z5051,Z1049,Z1049⟩,⟨(R u38 Z1934 38),Z5629,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7040,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z4744 u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2339,Z5838,Z2339,Z2339⟩,⟨Z3341,Z7404,Z3341,Z3341⟩⟩,⟨⟨Z635,(R Z4844 u76 76),Z635,Z635⟩,⟨Z1564,Z5419,Z1564,Z1564⟩,⟨Z2556,Z6723,Z2556,Z2556⟩,⟨Z3528,(R Z7616 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),Z4966,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨Z2748,(R Z6891 u28 28),Z2748,Z2748⟩,Z3739⟩,⟨⟨Z1084,(R Z5089 u84 84),Z1084,Z1084⟩,⟨(R u7 Z1996 7),Z5650,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2929 u128 128),Z7077,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3991 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1098,(R Z5096 u84 84),Z1098,Z1098⟩,⟨Z2036,(R Z5668 u106 106),Z2036,Z2036⟩,⟨(R u57 Z2937 57),(R Z7132 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4749 u76 76),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1352,Z5217,Z1352,Z1352⟩,⟨(R Z2347 u125 125),Z5844,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,(R Z7421 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4861 u76 76) u106 106),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u127 Z1583 127),Z5426,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2585,Z6733,Z2585,Z2585⟩,⟨Z3547,(R Z7641 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z864,Z4973,Z864,Z864⟩,⟨Z1794,(R Z5544 u106 106),Z1794,Z1794⟩,⟨Z2761,Z6896,Z2761,Z2761⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4237,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R (R Z5117 u84 84) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5695,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7225 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4771 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5239,Z1381,Z1381⟩,⟨Z2401,Z6029,Z2401,Z2401⟩,⟨Z3417,Z7463,Z3417,Z3417⟩⟩,⟨⟨Z691,(R Z4890 u76 76),Z691,Z691⟩,⟨(R (R Z1654 u94 94) u128 128),Z5450,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2630,(R Z6791 u52 52),Z2630,Z2630⟩,⟨Z3606,Z7706,Z3606,Z3606⟩⟩,⟨⟨Z922,Z4996,Z922,Z922⟩,⟨(R u108 Z1852 108),Z5573,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u62 Z2790 62),Z6924,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4561 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R (R Z5149 u84 84) u106 106),Z1197,Z1197⟩,⟨(R u107 Z2226 107),(R Z5770 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3181 62),(R Z7285 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,(R Z4808 u76 76),Z493,Z493⟩,⟨Z1459,(R Z5270 u106 106),Z1459,Z1459⟩,⟨(R Z2478 u64 64),Z6357,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3452,(R Z7525 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z725 7),(R Z4915 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u123 123),Z6834,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3649,(R Z7754 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z982,Z5036,Z982,Z982⟩,⟨Z1914,Z5596,Z1914,Z1914⟩,⟨(R Z2850 u63 63),Z6985,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4695,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5178 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2316,Z5820,Z2316,Z2316⟩,⟨Z3318,Z7332,Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4830 u76 76),Z599,Z599⟩,⟨(R u62 Z1504 62),Z5296,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2524 57),(R Z6551 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3508,(R Z7586 u52 52),Z3508,Z3508⟩⟩,⟨⟨(R u72 Z804 72),Z4935,(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1741,Z5513,Z1741,Z1741⟩,⟨(R Z2715 u84 84),(R Z6876 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3706,(R Z7817 u52 52),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5060 u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u38 Z1948 38),Z5635,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2907,Z7055,Z2907,Z2907⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4131 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z5100 u84 84),Z1103,Z1103⟩,⟨Z2047,Z5681,Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4755 u76 76) u84 84),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R Z1362 u28 28),Z5222,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5850,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3375,(R Z7434 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z654,(R (R Z4866 u76 76) u106 106),Z654,Z654⟩,⟨Z1606,(R Z5433 u106 106),Z1606,Z1606⟩,⟨Z2593,Z6753,Z2593,Z2593⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩,⟨⟨Z880,Z4977,Z880,Z880⟩,⟨Z1818,(R Z5549 u106 106),Z1818,Z1818⟩,⟨(R Z2769 u125 125),Z6903,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5122 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z7238 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4777 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u123 123),Z5243,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2425 u63 63),Z6269,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3427,(R Z7481 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u94 94),(R Z4896 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,(R Z5466 u106 106),Z1659,Z1659⟩,⟨(R Z2638 u52 52),(R Z6804 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3613,Z7718,Z3613,Z3613⟩⟩,⟨⟨Z940,Z5000,Z940,Z940⟩,⟨(R u108 Z1858 108),Z5578,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2807 126),Z6933,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4579 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u8 8),(R (R Z5154 u84 84) u106 106),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5775 u106 106),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u62 Z3192 62),(R Z7297 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4813 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1470,(R Z5274 u106 106),Z1470,Z1470⟩,⟨(R u108 Z2485 108),Z6419,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3458,(R Z7544 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z768,(R Z4919 u84 84),Z768,Z768⟩,⟨Z1706,Z5494,Z1706,Z1706⟩,⟨Z2693,(R Z6841 u28 28),Z2693,Z2693⟩,⟨Z3658,(R Z7774 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5040,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5612 u106 106),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u127 Z2856 127),(R Z6995 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z3831⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4733 u76 76) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u121 Z1279 121),(R Z5184 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2322,Z5825,Z2322,Z2322⟩,⟨Z3326,(R Z7357 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z4834 u76 76),Z615,Z615⟩,⟨(R u62 Z1516 62),Z5303,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2541 121),(R Z6665 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3515,(R Z7591 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u102 102),Z5517,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2719,Z6884,Z2719,Z2719⟩,⟨Z3712,Z7826,Z3712,Z3712⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5066 u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z5640,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z7063,Z2914,Z2914⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4181 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R Z5107 u84 84),Z1115,Z1115⟩,⟨(R u72 Z2076 72),Z5685,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4761 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),Z5228,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2364 62),Z5857,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,(R Z7444 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z676,(R Z4880 u76 76),Z676,Z676⟩,⟨(R (R Z1629 u28 28) u64 64),Z5438,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2602,Z6764,Z2602,Z2602⟩,⟨Z3589,(R Z7676 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z899 90),Z4985,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,Z5563,Z1831,Z1831⟩,⟨(R u62 Z2774 62),Z6909,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4445,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R (R Z5128 u84 84) u106 106),Z1182,Z1182⟩,⟨Z2161,(R Z5761 u106 106),Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7250 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z444,(R Z4782 u76 76),Z444,Z444⟩,⟨Z1427,Z5250,Z1427,Z1427⟩,⟨(R u127 Z2430 127),Z6307,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3434,(R Z7499 u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z710 7),(R Z4904 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5470 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z6818,Z2645,Z2645⟩,⟨Z3617,(R Z7736 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5016 u106 106),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z1862 108),Z5584,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2821 u102 102),Z6941,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3806⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1228 72),(R Z5168 u84 84),(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R u108 Z2285 108),(R Z5780 u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7304,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4819 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1484,Z5287,Z1484,Z1484⟩,⟨(R u108 Z2498 108),(R Z6493 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z777,Z4925,Z777,Z777⟩,⟨(R u38 Z1718 38),Z5499,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2698,(R Z6847 u28 28),Z2698,Z2698⟩,⟨Z3675,Z7798,Z3675,Z3675⟩⟩,⟨⟨Z1041,Z5045,Z1041,Z1041⟩,⟨(R u38 Z1930 38),Z5625,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2888,Z7017,Z2888,Z2888⟩,Z3837⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4738 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1322 90),(R Z5190 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2332,Z5832,Z2332,Z2332⟩,⟨Z3335,Z7398,Z3335,Z3335⟩⟩,⟨⟨Z625,(R Z4841 u76 76),Z625,Z625⟩,⟨Z1554,Z5308,Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6717,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R Z7596 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),Z4962,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨Z2741,Z6888,Z2741,Z2741⟩,Z3735⟩,⟨⟨Z1079,(R Z5070 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u128 128),(R Z7072 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),(R Z5111 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),Z5690,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4765 u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,Z5232,Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z5864,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z682,(R Z4885 u76 76),Z682,Z682⟩,⟨Z1637,(R Z5444 u106 106),Z1637,Z1637⟩,⟨(R Z2610 u122 122),Z6780,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,(R Z7690 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u90 Z910 90),Z4989,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1846 108),Z5568,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2783 62),Z6918,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4475 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1189,(R Z5133 u84 84),Z1189,Z1189⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5765 u106 106),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7266,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4803 u76 76) u106 106),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1449,Z5254,Z1449,Z1449⟩,⟨Z2463,Z6329,Z2463,Z2463⟩,⟨Z3443,Z7513,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z4909 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6828,Z2652,Z2652⟩,⟨Z3642,(R (R Z7746 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5029,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u38 Z1873 38),Z5592,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2829,Z6965,Z2829,Z2829⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4681,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u57 Z1250 57),(R Z5173 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2304,(R Z5786 u106 106),Z2304,Z2304⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7320,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z557,(R Z4823 u76 76),Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),Z5292,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6513,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R Z7576 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z783 u8 8),Z4931,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨Z2706,(R Z6861 u52 52),Z2706,Z2706⟩,⟨Z3691,Z7809,Z3691,Z3691⟩⟩,⟨⟨Z1054,Z5052,Z1054,Z1054⟩,⟨(R u38 Z1935 38),Z5630,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2902 u64 64),Z7042,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4745 u76 76),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5212 u106 106),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2342 u125 125),Z5839,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,(R Z7409 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z644,(R Z4845 u76 76),Z644,Z644⟩,⟨Z1574,(R Z5421 u106 106),Z1574,Z1574⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3531,(R Z7621 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),Z4967,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),Z5528,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2749,Z6892,Z2749,Z2749⟩,Z3741⟩,⟨⟨Z1087,(R Z5090 u84 84),Z1087,Z1087⟩,⟨(R u7 Z1997 7),(R Z5664 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2930 u128 128),(R Z7080 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43844 ok43844)
