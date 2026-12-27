import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064886702124) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 1035953265466703916) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 8855491114249139077204) (lf 50033081294923) (lf 50033081294923)) (node (lf 15504023753) (lf 6493974572352735019030) (lf 15504023753) (lf 15504023753))) (node (node (lf 9740205143287027277830) (lf 123154362794048) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 128654337392778) (lf 1144042956669141044) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843418185) (lf 7010438362724686807048) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 909828290133966874) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 1026904284635430936) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 109955995140154) (lf 105015777091735) (lf 105015777091735)) (node (lf 6375923735) (lf 6051198665889813790732) (lf 6375923735) (lf 6375923735)) (node (lf 140204243271870) (lf 999900283486847014) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715094446217) (lf 8412724187497681911832) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505150531) (lf 1144040757645852736) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 1071978769453793374) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204357) (lf 136348502523948) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 109955995090996) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 8486529217773582450784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974473) (lf 828759098526138390) (lf 1974473) (lf 1974473))) (node (node (lf 1663115) (lf 1053952273028038728) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1026920777310011446) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 7674566185375712411656) (lf 114912724066449) (lf 114912724066449)) (node (lf 974947) (lf 7674593220167616217120) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 819738699360550936) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1008922871206674490) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 828744804203675660) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 101166478983210) (lf 3293449) (lf 3293449))) (node (node (lf 981871590588432522) (lf 109955995041836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 675621313871790100) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 999906875724726340) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 139646432870411) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 981894675969933364) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 9150666049822886068324) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207784521898) (lf 891795195497594902) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647215) (lf 1144030862041055243) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 8633995060882726027318) (lf 62126769446957) (lf 62126769446957)) (node (lf 745555) (lf 7305676339897124077576) (lf 745555) (lf 745555)) (node (lf 991351) (lf 7453376406470775062560) (lf 991351) (lf 991351))) (node (node (lf 954846693886673028) (lf 1116976278525132824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 954873077803057216) (lf 69823216705591) (lf 69823216705591)) (node (lf 50033282596890) (lf 6493974566855176880140) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227925) (lf 7453376415266868084784) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 109955995090988) (lf 6375612447) (lf 6375612447)) (node (lf 6912794691) (lf 8855464086054305038408) (lf 6912794691) (lf 6912794691)) (node (lf 55531981545509) (lf 6494019607249497178132) (lf 55531981545509) (lf 55531981545509)) (lf 3244383))) (node (node (node (lf 13221666949) (lf 123154631229498) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 1035947767908483124) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 7231754255613330292744) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 7010510430214329516058) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 1117018061242564708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 8855446061760190873654) (lf 12282388627) (lf 12282388627)) (node (lf 396363501956268052) (lf 855758701897170952) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 991350) (lf 7305793448880598712356) (lf 991350) (lf 991350))) (node (node (lf 48929945346069) (lf 9371846792941266337816) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 1026940568519524416) (lf 1597507) (lf 1597507)) (node (lf 8523604047) (lf 8191120057635816423436) (lf 8523604047) (lf 8523604047)) (node (lf 3244321) (lf 936856486981271620) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 1053952271081603116) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 9150639015030982262860) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007367) (lf 7674737328758622568468) (lf 15504007367) (lf 15504007367)) (lf 83572212203544)))) (node (node (node (node (lf 548869) (lf 109955994976263) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1117019159478976556) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 9372026969911710318676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974503) (lf 720658409657204758) (lf 1974503) (lf 1974503))) (node (node (lf 110511187435657) (lf 126450682822663) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 918834384642457654) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 675614716802023432) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762097385646) (lf 7674737332057157451802) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 1143997876691894296) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 125351036977210) (lf 105015642841239) (lf 105015642841239)) (node (lf 531473140044840982) (lf 828743704692031500) (lf 531473140044840982) (lf 531473140044840982)) (node (lf 3162371) (lf 7453376409769309945894) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 9371954879332323426328) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55531042086981) (lf 1144050653250650176) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 909804096448970764) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 7674737351848366751806) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 4295393291) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 136347495383092) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 9371981940512506298464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 855785094336987158) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1117002668079775816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 1116992771199598646) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 7231862342004387381256) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 792721501253402656) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 8486322012608304431128) (lf 14161240211) (lf 14161240211)) (node (lf 34088820228122) (lf 1026943867054456890) (lf 34088820228122) (lf 34088820228122)) (node (lf 48933972287513) (lf 8781325796003048243212) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 7674737340853250474026) (lf 3244301) (lf 3244301))) (node (node (lf 10403094669) (lf 136347495333932) (lf 10403094669) (lf 10403094669)) (node (lf 125908377182341) (lf 8412697192288196706376) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024067) (lf 828750302298767380) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 999907975236354118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1053952271081603124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968211596) (lf 9150666050922397696102) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574827) (lf 999881586957287446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302673) (lf 1026943869403299936) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 8486457137089800208438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 792708307113869320) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 936836689329520672) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 954846689523925016) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 1035937872303685696) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410684874907) (lf 8781370831999322030092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 936845485422542896) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 109955995140140) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 9150639012831959007304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778552356) (lf 7453277320681902964756) (lf 6778552356) (lf 6778552356)) (lf 3285391))) (node (node (node (lf 188423) (lf 131948912001035) (lf 188423) (lf 188423)) (node (lf 1515657) (lf 1144034160575987764) (lf 1515657) (lf 1515657)) (node (lf 13893198023) (lf 630578720528236552) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 828755800259641370) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473613) (lf 1080992560946429963) (lf 3288473613) (lf 3288473613)) (node (lf 3557179412) (lf 8855464076158700388406) (lf 3557179412) (lf 3557179412)) (node (lf 14295908548) (lf 7674737322161552801800) (lf 14295908548) (lf 14295908548)) (node (lf 16712122552) (lf 936838888352776228) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143619751945) (lf 8265096191712208519192) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 1026943867054456896) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 7674638245168773726220) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 909835988728627270) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293649) (lf 1117004865827602476) (lf 53330676293649) (lf 53330676293649)) (node (lf 114912455614661) (lf 9371927890719907987540) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 909808494495481876) (lf 16577781959) (lf 16577781959)) (lf 83571943931928)))) (node (node (node (node (lf 286731) (lf 116557292929068) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 100059450884148) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8855464095949909688410) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081637) (lf 7305649325995941199894) (lf 16712081637) (lf 16712081637))) (node (node (lf 1138699) (lf 136348502523968) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1035927976698921014) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 7305604282303086018568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584202832) (lf 8191264180520473935898) (lf 7584202832) (lf 7584202832))) (node (node (lf 1543675923) (lf 954846689523826712) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1008916274136809530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 7453151215494289850380) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 936839987864404006) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 9150611964845915668504) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 436900846807679008) (lf 1071933684510818316) (lf 436900846807679008) (lf 436900846807679008)) (node (lf 3277119) (lf 936853182003937342) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 123154631229492) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 125351036977204) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 9372063005305799114848) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830449360938) (lf 101165136805910) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 918813498284261508) (lf 1008922873824018516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226795) (lf 8412616117599299239990) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 828753600028393480) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 936849888300892192) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 9371765728147973521432) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244527) (lf 1117018059967332410) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426767385) (lf 6493947545257412608012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 891813893100847152) (lf 3162383) (lf 3162383))) (node (node (lf 1319061) (lf 918834384642424876) (lf 1319061) (lf 1319061)) (node (lf 8412670170696942895236) (lf 9371927884122838220872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 8781370836397368541204) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 999910174259609674) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 1053942377691824182) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 1080976068271767604) (lf 1450151) (lf 1450151)) (node (lf 6376005711) (lf 9372063010803357253738) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 7010483408616565243930) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433739) (lf 1080987063388209163) (lf 1433739) (lf 1433739)) (node (lf 16174686353) (lf 8265123229802647207990) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 909828288926007304) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 747687704002871332) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 1116976278525181976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139650795946142) (lf 1026932871938015296) (lf 139650795946142) (lf 139650795946142)) (node (lf 120410617757850) (lf 7010510422517748121612) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 891817192172601406) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 136347495432236) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 891813891221798932) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 1237127) (lf 136348770959418) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1117015860944044084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 7674611231267590848538) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957257) (lf 1144046255204073483) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 8855473083357955145782) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295793812) (lf 909801897425715208) (lf 14295793812) (lf 14295793812)) (node (lf 69826908110910) (lf 7305703377987562766374) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 88520954929301) (lf 9150539907251877609496) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624729795) (lf 1144037459110920256) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 936849886958714892) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 1071965575314260038) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919787536) (lf 1144030862041055276) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455614601) (lf 8486529211176512684116) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 1071938082557329428) (lf 127008828350631) (lf 127008828350631)) (lf 1026904287253135384)))) (node (node (node (node (lf 548899) (lf 126453166161964) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 1080963973643681844) (lf 29140078338083) (lf 29140078338083)) (node (lf 129207314784459) (lf 9371981937213971415130) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040037) (lf 747680007421476886) (lf 2040037) (lf 2040037))) (node (node (lf 614411) (lf 1008916276754251848) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 918834384642506806) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 828750301493461000) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 7305649331493499338784) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 1080947480969248792) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1117002666804314170) (lf 16711622839) (lf 16711622839)) (node (lf 6510288921) (lf 8781316788803793485836) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 792726998811541546) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 9150638986443679940632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 8265096218100487585864) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101313184) (lf 6493929535256949604372) (lf 15101313184) (lf 15101313184)) (node (lf 3227973) (lf 7674737355146901635140) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 136347495333895) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 136347495432244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43985633050636) (lf 9371981942711529554020) (lf 43985633050636) (lf 43985633050636)) (node (lf 129207851638955) (lf 8191210135125922136086) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253963) (lf 1080980466318344203) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609772716176) (lf 7674593206973476683784) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 135255098540210) (lf 8191210140623480274976) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14295408787) (lf 981868287690752024) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 1117021358502264890) (lf 35738356211743) (lf 35738356211743)) (node (lf 50033349713947) (lf 7674539165976971395084) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7305766433879904206896) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1080963973643681836) (lf 1302559) (lf 1302559)) (node (lf 4899528771) (lf 9150593976835685220424) (lf 4899528771) (lf 4899528771)) (node (lf 15504007331) (lf 7231871355800711905300) (lf 15504007331) (lf 15504007331)) (lf 3293521))) (node (node (node (lf 10000375941) (lf 1144014369366392843) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 1117009263874179124) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 5903588682303826657288) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291535) (lf 7453223280784909303834) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 1144037459110920203) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 8855419040162426601526) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1071957875511640072) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 792723700276658212) (lf 17114783927) (lf 17114783927))) (node (node (lf 819742003734659206) (lf 8412616101106624823320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362584112) (lf 1026937269984591936) (lf 4362584112) (lf 4362584112)) (node (lf 69825498701915) (lf 7010528436916257636364) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 999903583229689918) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 981894675969933356) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 9150593979034708475980) (lf 48933703852103) (lf 48933703852103)) (node (lf 65427854647335) (lf 7305793440084505690132) (lf 65427854647335) (lf 65427854647335)) (lf 109960223064075))) (node (node (node (lf 9739988966106397196292) (lf 109960491499584) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715875) (lf 1080990361923141684) (lf 129204361715875) (lf 129204361715875)) (node (lf 53331750412361) (lf 5903633718300100444168) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 7453277323980437848090) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731940489) (lf 900803493190008856) (lf 9731940489) (lf 9731940489)) (node (lf 531458844581576726) (lf 9150639002936354357302) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 7986683975) (lf 1071931485487562760) (lf 7986683975) (lf 7986683975)) (node (lf 140204310388927) (lf 891813892429758502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349911) (lf 8486484142194890063896) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235375299) (lf 1144039658134208576) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621479582) (lf 7674701295563557027852) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162411) (lf 999913478834339920) (lf 3162411) (lf 3162411))) (node (node (lf 15100813465) (lf 1144034160575987756) (lf 15100813465) (lf 15100813465)) (node (lf 13490495625) (lf 8634112170965712289876) (lf 13490495625) (lf 13490495625)) (node (lf 135805189808295) (lf 7305604289999667413014) (lf 135805189808295) (lf 135805189808295)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 90117) (lf 9060171820) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 1080989262411497516) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 9150639019429028773972) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892581) (lf 828750302432985110) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 123151745286155) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 1117024657037197364) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 7231799291609604079624) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 101165405241370) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456905) (lf 1035911484024389656) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 112155286831162) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986536471) (lf 6124985642184786214924) (lf 7986536471) (lf 7986536471)) (node (lf 140204243140798) (lf 1071957877524906022) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715631349897) (lf 8486511163792654336024) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412161093) (lf 1117021358502264896) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 891789697939456012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 7305793463174249873470) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335429) (lf 136348770959404) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 119852807700532) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634004080183119200394) (lf 8855464099248444571744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040009) (lf 7010555464011580047382) (lf 2040009) (lf 2040009))) (node (node (lf 1155085) (lf 1080973870792310856) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1035927976698970166) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 720650713075810312) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 747685504979615776) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 7379517368183718068248) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1117009263874179130) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 7010438364923710062604) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 7305766430581369323562) (lf 3326217) (lf 3326217))) (node (node (lf 10805797013) (lf 126450682724396) (lf 10805797013) (lf 10805797013)) (node (lf 125908377247941) (lf 9150539933640156676168) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 8781325800401094754324) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 909835982286176326) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 100059450884107) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 1008916274136809524) (lf 12282355879) (lf 12282355879)) (node (lf 114362968260804) (lf 9372026978707803340900) (lf 114362968260804) (lf 114362968260804)) (node (lf 1071985919098699946) (lf 8191246163922941165590) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 1035947770123173978) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 9150503894947532996662) (lf 62125695672337) (lf 62125695672337)) (node (lf 680003) (lf 765686709349597192) (lf 680003) (lf 680003)) (node (lf 8121147447) (lf 7674737335355692335136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1143997876692008984) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 981894675969933376) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 7674737344151785357360) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 119852807700524) (lf 2080595991) (lf 2080595991)) (node (lf 6912860231) (lf 9150611991234194735176) (lf 6912860231) (lf 6912860231)) (node (lf 6778798148) (lf 7231889370199221420052) (lf 6778798148) (lf 6778798148)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 125351036928011) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 1053962166686400564) (lf 12416589961) (lf 12416589961)) (node (lf 14027448519) (lf 7305541231908302716936) (lf 14027448519) (lf 14027448519)) (node (lf 110621361574202983892762670) (lf 7674593216869081333786) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187857) (lf 1144039658134208523) (lf 1187857) (lf 1187857)) (node (lf 100067571941522) (lf 9150593966940080570422) (lf 100067571941522) (lf 100067571941522)) (node (lf 46734747664404) (lf 7305793433487435923464) (lf 46734747664404) (lf 46734747664404)) (node (lf 8121139288) (lf 882795692824231972) (lf 8121139288) (lf 8121139288))) (node (node (lf 18143619768329) (lf 8265060162915189489688) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 1035947767908483136) (lf 4765294659) (lf 4765294659)) (node (lf 8523603999) (lf 8781415867995595816972) (lf 8523603999) (lf 8523603999)) (node (lf 3277089) (lf 107764488273988) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 1080973869248479276) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 9150666036628746534988) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 891794095985967124) (lf 16577847527) (lf 16577847527)) (lf 819738704125280280)))) (node (node (node (node (lf 155655) (lf 109960223064108) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 1117021358502264876) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 9372062998708729348180) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711999689) (lf 8191075027137100775446) (lf 16711999689) (lf 16711999689))) (node (node (lf 13490069641) (lf 126452897726528) (lf 13490069641) (lf 13490069641)) (node (lf 26391299309604) (lf 954863182198292534) (lf 26391299309604) (lf 26391299309604)) (node (lf 62127843385361) (lf 8191029983444245594120) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372022478413690945710) (lf 891797394520850458) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 819738698689445912) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 126450682822714) (lf 135802505322647) (lf 135802505322647)) (node (lf 531476438579724310) (lf 7010429357724455305228) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 8486529178191163850776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412128261) (lf 7822338331533634011208) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332622901328) (lf 936825694213242892) (lf 53332622901328) (lf 53332622901328)) (node (lf 3260721) (lf 891817185730150462) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 109960223064116) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 139646432919604) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 9150639026026098540640) (lf 1679437) (lf 1679437)) (node (lf 60480320979018) (lf 882806692101259286) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 9887797121270329483274) (lf 1144024265575612488) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 1144014369366474806) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 7305649318299359805448) (lf 123709085524113) (lf 123709085524113)) (node (lf 64877763379250) (lf 882806692772347936) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7748434236364146507923) (lf 8633895965198249279512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32438948806682) (lf 1035951066443415610) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865689) (lf 5903651734897633214476) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 891806190613872682) (lf 3260685) (lf 3260685))) (node (node (lf 1269909) (lf 100059450884140) (lf 1269909) (lf 1269909)) (node (lf 8412670172896167502018) (lf 8634058121173113978952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024035) (lf 7305631310497920057364) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 1071965570348023878) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 1008906381149601846) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 1080973869248479284) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 9372026979807314968678) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 1071939182068957206) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 8855392018564662329398) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916739) (lf 855785093397463048) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 999887084515426336) (lf 974951) (lf 974951))) (node (node (lf 84022336846697872777953286) (lf 1026904284635594776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015575691422) (lf 1080973869248479296) (lf 105015575691422) (lf 105015575691422)) (node (lf 122060489244874) (lf 7305649320498383061004) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 999895880608448560) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 116553870213164) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 9150666034429723279432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369789637) (lf 792714904183635988) (lf 15369789637) (lf 15369789637)) (lf 3309935))) (node (node (node (lf 319495) (lf 136347495383047) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 1026943867054456884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972619) (lf 5534689829625983565832) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 7010528444612839030810) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 1144042956669141003) (lf 5435957261) (lf 5435957261)) (node (lf 29140413874196) (lf 9150611981338590085174) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295908500) (lf 891787498916200456) (lf 14295908500) (lf 14295908500)) (node (lf 2089087) (lf 999889283538681892) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233365) (lf 8412670144302153367576) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624713411) (lf 1035951066443415616) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 792710506137124876) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 936857586492899398) (lf 3309861) (lf 3309861))) (node (node (lf 10625612834976808763408) (lf 1008922871206674476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512069) (lf 8412724220483030745172) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 8781559987581718446100) (lf 15503777959) (lf 15503777959)) (lf 900803497418096664)))) (node (node (node (node (lf 548875) (lf 119852807585803) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 100059853537332) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 9150612001129799385178) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175112393) (lf 738672808166719510) (lf 16175112393) (lf 16175112393))) (node (node (lf 106507) (lf 139646432968715) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1080963973643714614) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 693629115311538184) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584202800) (lf 936833390794637338) (lf 7584202800) (lf 7584202800))) (node (node (lf 1812111379) (lf 1008889885857579032) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1026930672914726970) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 7674512144379207122956) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 8191291208715307974694) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 9371972893730832941080) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 9150503904843137646664) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332220182560) (lf 8781650055176219508748) (lf 53332220182560) (lf 53332220182560)) (node (lf 3350935) (lf 8191291221909447508030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 126450682724363) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 126450682822708) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 8634112179761805312100) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 999900282413105174) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139275) (lf 1008922871206674443) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 8486403093894271664182) (lf 16040452267) (lf 16040452267)) (node (lf 8855378520966094717072) (lf 7010510420318724866056) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859795) (lf 101165807894560) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122309) (lf 83567179153432) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244511) (lf 1144039658134208570) (lf 35738356244511) (lf 35738356244511)) (node (lf 103972048137830297449857048) (lf 7010456379322219577356) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535))) (node (node (lf 1319053) (lf 981884780365135916) (lf 1319053) (lf 1319053)) (node (lf 8412670172895966150788) (lf 8412724213885960978504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 6272640663966070390804) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 999913472794493008) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 1080963975187660854) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 1117004865827602484) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 9372063014101892137072) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 7453205266386399789082) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695883) (lf 1117015861950873696) (lf 1695883) (lf 1695883)) (node (lf 131953275027600) (lf 8412697182392592056374) (lf 131953275027600) (lf 131953275027600)) (node (lf 981901281160872082) (lf 936849886690279432) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 7305676355290286866468) (lf 16712130791) (lf 16712130791))) (node (node (lf 711652314142883974) (lf 1143997876692058136) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019320927797406) (lf 1117004865827602496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 999919527894007962) (lf 7305658327697637818380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 909831590682116158) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 139646432968748) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 9150539935839179931724) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 936849887495585812) (lf 61029808365607) (lf 61029808365607)) (lf 3219847))) (node (node (node (lf 1368199) (lf 139646432919563) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1117018059967332404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 8191120065332397817882) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288604689) (lf 1144050653250650119) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973368903) (lf 936823495189987336) (lf 5973368903) (lf 5973368903)) (node (lf 69826907979838) (lf 792724799788285990) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 84122774184073) (lf 9371900836136794882072) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 1035953265466703936) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 101164465717260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711))) (node (node (lf 15100813471) (lf 1035947767908483116) (lf 15100813471) (lf 15100813471)) (node (lf 13490512009) (lf 8855464092651374805076) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941383) (lf 5903651740395191353366) (lf 135805726941383) (lf 135805726941383)) (lf 1035911486239457304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128651921014828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 1116992771199516724) (lf 55528357404707) (lf 55528357404707)) (node (lf 129206509461699) (lf 9150639022727563657306) (lf 129206509461699) (lf 129206509461699)) (node (lf 1876169) (lf 6494019608349008805910) (lf 1876169) (lf 1876169))) (node (node (lf 1155211) (lf 1008916274136809483) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 954863182198341686) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 7010483398720960593928) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 738678305724858400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 1116976278525083672) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 1144024264971190330) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 6051207673089068548108) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 855785095679164458) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 9150666008041444212760) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 8412670170690432434248) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709957996704) (lf 828744804740546580) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260741) (lf 891820484265033796) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 136348502523956) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 139646432968756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 8855491123045232099428) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139978) (lf 7305793441184017317910) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647179) (lf 1117009263874179079) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 9371846809433940754486) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 747672310840082440) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7305793446681575456800) (lf 2023543) (lf 2023543))) (node (node (lf 14295441557) (lf 1026904284635545624) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956087) (lf 1117024657037197370) (lf 69823350956087) (lf 69823350956087)) (node (lf 51683154083914) (lf 693631314334793740) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326223) (lf 855780692129726512) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 1116992771199516716) (lf 2214846491) (lf 2214846491)) (node (lf 5302198343) (lf 9371954905720602493000) (lf 5302198343) (lf 5302198343)) (node (lf 15772442819) (lf 7453232284685629177876) (lf 15772442819) (lf 15772442819)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 4295442443) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1144030862041055284) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 6272640667264605274138) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 1080989263955099748) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 9150566945342316298294) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 7231979435594699227144) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 882806693040783396) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 8486403077401597247512) (lf 1253401) (lf 1253401)) (node (lf 4362584096) (lf 1035944469373550656) (lf 4362584096) (lf 4362584096)) (node (lf 8523620447) (lf 7305676342096147333132) (lf 8523620447) (lf 8523620447)) (node (lf 3326235) (lf 1071961177267748926) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 1008916274136809516) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 9150611993433217990732) (lf 44535120453641) (lf 44535120453641)) (node (lf 531485236082262086) (lf 7453367392674450538516) (lf 531485236082262086) (lf 531485236082262086)) (lf 112159246352395))) (node (node (node (lf 79791760533807327459983364) (lf 112155286831115) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668988559498) (lf 1117019159478976564) (lf 95668988559498) (lf 95668988559498)) (node (lf 62127843434569) (lf 6051207670890045292552) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485231) (lf 8191147086930162090010) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715085) (lf 954846689523761176) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 9371999931821271629878) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973270551) (lf 5534689831825006821388) (lf 5973270551) (lf 5973270551)) (node (lf 140204310257855) (lf 909828290939273254) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715094462601) (lf 8855419023669752184856) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 1053968763756265536) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 8191210129628363997196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 1071971072872398928) (lf 3195179) (lf 3195179))) (node (node (lf 15100813457) (lf 1026943867054456876) (lf 15100813457) (lf 15100813457)) (node (lf 14027399305) (lf 8855473099850629562452) (lf 14027399305) (lf 14027399305)) (node (lf 9076870067985174806694) (lf 7453178242589612261398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1143997877296545816))))) (node (node (node (node (node (lf 155653) (lf 3892674571) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1117018059967332396) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 9371999948313946046548) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081639) (lf 7010483406417541988374) (lf 16712081639) (lf 16712081639))) (node (node (lf 110511187370117) (lf 125353386082368) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 1144050653250650164) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 7305586267904576503816) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 7305766421785276301338) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 1080947480969183256) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 116553870213178) (lf 101717107859607) (lf 101717107859607)) (node (lf 531476438982475846) (lf 6272559594774731063308) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 140203706269886) (lf 7305793449980110340134) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6789122479188201341064) (lf 8855446045267516456984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55530505183301) (lf 1144042956669141056) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 8191246158425383026700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 7674728344649111994430) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 139646432804875) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 123151745237044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478226456714) (lf 9150612004428334268512) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1117024664420122824) (lf 7305703369191469744150) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9887652990688889487364) (lf 1080973871060746312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 1053942375476887606) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 6272631650169745866760) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 7305676353091263610912) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 7822239225953552613400) (lf 14161207443) (lf 14161207443)) (node (lf 34088820293674) (lf 1144030862041055290) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287332377) (lf 7305586270103599759372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 7305793452179133595690) (lf 3178765) (lf 3178765))) (node (node (lf 10805797005) (lf 128649974415404) (lf 10805797005) (lf 10805797005)) (node (lf 117111747289221) (lf 9371900862525073948744) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 6272613642368306118676) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 936857580050448454) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 100064618348598) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1026930672914726964) (lf 15503581351) (lf 15503581351)) (node (lf 114362968260748) (lf 9372063007504822370404) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 909809594007109654) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 1117012563684425818) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 9371864823832450269238) (lf 62126769446929) (lf 62126769446929)) (node (lf 679955) (lf 7231916385199915925512) (lf 679955) (lf 679955)) (node (lf 8523800679) (lf 891800693055733792) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 900803493190172696) (lf 30238650343447) (lf 30238650343447)) (node (lf 96114251522628260181950494) (lf 1008916274136809536) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 7453205258689818394636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 891809489148756016) (lf 3326229) (lf 3326229))) (node (node (lf 4228112411) (lf 136347495383084) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 9371972920119112007752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778798116) (lf 765693306419363860) (lf 6778798116) (lf 6778798116)) (lf 3342687))) (node (node (node (lf 1105927) (lf 126452897726522) (lf 1105927) (lf 1105927)) (node (lf 1515697) (lf 1080983764853276724) (lf 1515697) (lf 1515697)) (node (lf 14966989007) (lf 7453115184498247565320) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 8191102050933888303130) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1140957193) (lf 1080990363466727526) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 9371954895824997842998) (lf 29140480991253) (lf 29140480991253)) (node (lf 48384216432660) (lf 7674728314962298044424) (lf 48384216432660) (lf 48384216432660)) (node (lf 991320) (lf 7674737337554715590692) (lf 991320) (lf 991320))) (node (node (lf 48930482233367) (lf 8412634115505134338072) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 1080983764853276736) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 828759097855049740) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326241) (lf 999906881764573252) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293663) (lf 1117002666804314156) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852041) (lf 9372062994310682837068) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 8191246162823429537812) (lf 16040911047) (lf 16040911047)) (lf 83566776221707)))) (node (node (node (node (lf 548871) (lf 109960491499564) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 1117024657037197356) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040039) (lf 6272631657866327261206) (lf 2040039) (lf 2040039))) (node (node (lf 13490135177) (lf 128649974513675) (lf 13490135177) (lf 13490135177)) (node (lf 26391299309580) (lf 1008906378532044854) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553310987325458780586000) (lf 6272586614173472079880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 8191246166121964421146) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 83567179104280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 136347495432250) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 7231790286609372577804) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 891803991590617126) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 8634103130781108699160) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 55530505150469) (lf 8265060189303468556360) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332622901280) (lf 8191291194421656813580) (lf 53332622901280) (lf 53332622901280)) (node (lf 3309873) (lf 8191246185913173721150) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 109960491499572) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 109955995140148) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 9150666047623862812768) (lf 44535388921925) (lf 44535388921925)) (node (lf 60480320978986) (lf 891813891356016662) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 13758505101) (lf 1117004865827602439) (lf 13758505101) (lf 13758505101)) (node (lf 16040468655) (lf 7527172402059630149686) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 7674584199774221926408) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 891813892027105312) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 8855256894083166552088) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1117015860944044090) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 6125012663782550487052) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 855785096081817648) (lf 3293453) (lf 3293453))) (node (node (lf 1269901) (lf 100059853537324) (lf 1269901) (lf 1269901)) (node (lf 7822338331541218279556) (lf 8855419050058031251528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 7453205263087864905748) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 8781650087062056714310) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 1008906378532012043) (lf 4630683653) (lf 4630683653)) (node (lf 1368229) (lf 1117002666804314164) (lf 1368229) (lf 1368229)) (node (lf 5436465227) (lf 9372063008604333998182) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929839) (lf 8781650060673777647638) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695889) (lf 1053965465221333003) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 9150539923744552026166) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 882806691161735176) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 828753601907441700) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 1035911484024553496) (lf 100615582834835) (lf 100615582834835)) (node (lf 139650796011694) (lf 1117002666804314176) (lf 139650796011694) (lf 139650796011694)) (node (lf 122060489244826) (lf 738667310608580620) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 1071953475720118320) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 125351036977196) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 9372026963314640552008) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15369543845) (lf 8781442893991406600212) (lf 15369543845) (lf 15369543845)) (lf 3342703))) (node (node (node (lf 581639) (lf 136348502523962) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035951066443415604) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 5903624711100845686792) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 7305676349792728727578) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214731785) (lf 1117024658043895920) (lf 2214731785) (lf 2214731785)) (node (lf 3557064724) (lf 9371972910223507357750) (lf 3557064724) (lf 3557064724)) (node (lf 117112082825364) (lf 8191246156226359771144) (lf 117112082825364) (lf 117112082825364)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 8486457120597125791768) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 1080987063388209216) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 8191147079233580695564) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 108863999901766) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884619280) (lf 1080980466318344236) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 110514274869385) (lf 8855446078252865290324) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 936830092259754004) (lf 131407143526599) (lf 131407143526599)) (lf 954846692946640920)))) (node (node (node (node (lf 286739) (lf 123154362794028) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 900819985864507444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 9371972930014716657754) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974501) (lf 828753600967917590) (lf 1974501) (lf 1974501))) (node (node (lf 221195) (lf 918844280247222283) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1116992771199549494) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 6051252706886319079432) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129789599792) (lf 8191291202118238208026) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1812127763) (lf 1035911484024455192) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1035937872303685690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 666609716570521612) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 999890383050309670) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 9150620972045170425880) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 9371864833728054919240) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 5903633724897170210836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 999903577189843006) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 131950455947316) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 128649974513716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43985633099844) (lf 8855473108646722584676) (lf 43985633099844) (lf 43985633099844)) (node (lf 131407411962027) (lf 7305766419586253045782) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 1008922874092453972) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8633977046484216512566) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 7231871349203642138632) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859763) (lf 7674701306558673305632) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 918817891968040984) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956091) (lf 1117019159478976570) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303))) (node (node (lf 1220749) (lf 1026920777309929516) (lf 1220749) (lf 1220749)) (node (lf 8412670172896167501956) (lf 8634085142770878251080) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772475619) (lf 6494001592850987663380) (lf 15772475619) (lf 15772475619)) (node (lf 3244369) (lf 1071971067906162768) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 1116992771199516679) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 1008922871206674484) (lf 1515687) (lf 1515687)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574767) (lf 7674566195271317061658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302663) (lf 1117015862219309152) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 8486484158687564480566) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 101164197281800) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 765702102512386084) (lf 16712130743) (lf 16712130743))) (node (node (lf 819738705199775878) (lf 7822320290746845429784) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1144019320927797406) (lf 1144026463994478656) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 8191102043237306908684) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 936853188446388286) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 918844280247222316) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 9371900864724097204300) (lf 48933166964805) (lf 48933166964805)) (node (lf 56631493189671) (lf 101165002588180) (lf 56631493189671) (lf 56631493189671)) (lf 83571943604235))) (node (node (node (lf 1630343) (lf 109955995140103) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1144039658134208564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 8781415875692177211418) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436088337) (lf 83566373732376) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 9371981917422762115126) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376071239) (lf 8191291192222633558024) (lf 6376071239) (lf 6376071239)) (node (lf 69826371108926) (lf 855785095410728998) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 101715094462613) (lf 8265123213309972791320) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 1080989262411497536) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479630) (lf 7305766414088694906892) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309863) (lf 111063023157322) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954585) (lf 1080983764853276716) (lf 123705863954585) (lf 123705863954585)) (node (lf 14027399365) (lf 9150611997831264501844) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941351) (lf 6272586621870053474326) (lf 135805726941351) (lf 135805726941351)) (lf 1080947482513244184)))) (node (node (node (node (lf 1106053) (lf 131948911886347) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 1144014369366392884) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314800843) (lf 9150666044325327929434) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081609) (lf 7305676347593705472022) (lf 16712081609) (lf 16712081609))) (node (node (lf 1269899) (lf 1026930675263766600) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 981884780365217846) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 7305631303900850290696) (lf 123709085556937) (lf 123709085556937)) (node (lf 16174948529) (lf 828753601639006240) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013707411) (lf 1143997876691959832) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 1117004865827602490) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 6272568601973985820684) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 891813892698193962) (lf 3227913) (lf 3227913))) (node (node (lf 14698143899) (lf 9372026936926361485336) (lf 14698143899) (lf 14698143899)) (node (lf 125907840344261) (lf 8486457146985404858440) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709957996704) (lf 7305586274501646270484) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342661) (lf 8191246189211708604484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 136347495333899) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 918844280247222324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 9150639028225121796196) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139946) (lf 882787996242837526) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 7822338321638029361206) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 6494019600652427411464) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 7674728328156437577760) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 1053925882802421784) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 1144050653250650170) (lf 69823350956063) (lf 69823350956063)) (node (lf 51683154083866) (lf 8191048000041778364428) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178773) (lf 7305793455477668479024) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 1144014369366392876) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 8486529204579442917448) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772442787) (lf 747678907909849108) (lf 15772442787) (lf 15772442787)) (lf 3342681))) (node (node (node (lf 13221601413) (lf 109955995090955) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 1008926169741606964) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 6272523563778688778248) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 6494001596149522546714) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 1117018059967332359) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 9371927874227233570870) (lf 3959873587) (lf 3959873587)) (node (lf 48384216547396) (lf 7305766411889671651336) (lf 48384216547396) (lf 48384216547396)) (node (lf 2039929) (lf 936849888569327652) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 8855337958876459368472) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738289045536) (lf 1117009263874179136) (lf 35738289045536) (lf 35738289045536)) (node (lf 6510338079) (lf 7453250294686092181516) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 891820490707484740) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 1026930672914726956) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 9371972922318135263308) (lf 48933166964745) (lf 48933166964745)) (node (lf 531485236082262054) (lf 882786896731209748) (lf 531485236082262054) (lf 531485236082262054)) (lf 123154362793995))) (node (node (node (lf 9740205138888510980100) (lf 116557292929088) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 1080992560946430004) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192783) (lf 6493929528659879837704) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 882806692369694746) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 981868287690637336) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 9150666024534118629430) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376022087) (lf 5682263784414951669772) (lf 6376022087) (lf 6376022087)) (node (lf 140203773386943) (lf 936849888703545382) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954912905) (lf 9150566928849641881624) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734143692867) (lf 1080990361923141696) (lf 46734143692867) (lf 46734143692867)) (node (lf 1144037465621381278) (lf 7305793435686459179020) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244331) (lf 122058139484248) (lf 3244331) (lf 3244331))) (node (node (lf 123705863905425) (lf 1117015860944044076) (lf 123705863905425) (lf 123705863905425)) (node (lf 936859236700815496) (lf 9150621005030519259220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175128805) (lf 693636811892932630) (lf 16175128805) (lf 16175128805)) (lf 9060122668))))) (node (node (node (node (node (lf 286725) (lf 4295327755) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1080990361923141676) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 9150666041026793046100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175128777) (lf 7305631311597431685142) (lf 16175128777) (lf 16175128777))) (node (node (lf 10268844169) (lf 125351036977163) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 900819985864540214) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 7674521149379438624776) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762365821102) (lf 7453340374375221149722) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 1116976278525018136) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 123151745286202) (lf 135802102669463) (lf 135802102669463)) (node (lf 531476438982475798) (lf 6493920523659648335884) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 1148553160883421374) (lf 882796792335859750) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 720660063086346376) (lf 9150593950447406153752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042054213) (lf 1117024657037197376) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 8781541968785162420236) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 882809986475393086) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 9060220980) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 131948912001076) (lf 15369281699) (lf 15369281699)) (node (lf 8634058123378647646346) (lf 9371972933313251541088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 792716003695263766) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 1117002667811340360) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 1080963973643763766) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 6493992579054663139336) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 7305703374689027883040) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 8412535036313332006936) (lf 12013756563) (lf 12013756563)) (node (lf 34088820293658) (lf 1117012562409111610) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526426865737) (lf 675616915825278988) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 882798991359115306) (lf 3195149) (lf 3195149))) (node (node (lf 1319067) (lf 131948911951916) (lf 1319067) (lf 1319067)) (node (lf 125907840311429) (lf 8265123239698251857992) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 6493974571253223391252) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 8191291226307494019142) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 100059853537291) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 1035937872303685684) (lf 15503646887) (lf 15503646887)) (node (lf 112713499443340) (lf 9150639029324633423974) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856929895) (lf 936831191771381782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 1144034160575987723) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 8412670160794827784246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 7305703361494888349704) (lf 6107586627) (lf 6107586627)) (node (lf 1040503) (lf 8781541979780278698016) (lf 1040503) (lf 1040503))) (node (node (lf 3691192343) (lf 918817891968090136) (lf 3691192343) (lf 3691192343)) (node (lf 140200551833775) (lf 1026930672914726976) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245001371) (lf 720652912099065868) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 909823887658270768) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 139646432919596) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 9150620998433449492552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 55531914428452) (lf 7231916391796985692180) (lf 55531914428452) (lf 55531914428452)) (lf 3162479))) (node (node (node (lf 73735) (lf 126450682773515) (lf 73735) (lf 73735)) (node (lf 1450121) (lf 1117012562409111604) (lf 1450121) (lf 1450121)) (node (lf 16040730831) (lf 7674476113383164837896) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 6494019610548032061466) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731789) (lf 1117019160485757030) (lf 2214731789) (lf 2214731789)) (node (lf 3557179428) (lf 8486529194683838267446) (lf 3557179428) (lf 3557179428)) (node (lf 117112149942421) (lf 882780299661443080) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 891802892078989348) (lf 16712130745) (lf 16712130745))) (node (node (lf 48929945346057) (lf 9150503878454858579992) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033746499) (lf 1117012562409111616) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 1071964475802632260) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293657) (lf 1144024264971190316) (lf 53330676293657) (lf 53330676293657)) (node (lf 396360752573235268) (lf 9150566961834990714964) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16040911015) (lf 7674755343157132083220) (lf 16040911015) (lf 16040911015)) (lf 83572212318232)))) (node (node (node (node (lf 155659) (lf 112155286667275) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1144050653250650156) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 8486529214475047567450) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892553) (lf 6493992586751244533782) (lf 1892553) (lf 1892553))) (node (node (lf 7379382255801213173892) (lf 131948912050187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26391299260428) (lf 1026920777309962294) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901283135817486237712) (lf 828747002958528520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 909811793030365210) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 900803493190074392) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 954873077803057210) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 7305577262904345001996) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 8781541983078813581350) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635262088) (lf 8855464059666025971736) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926090784102505085681668) (lf 8412634141893413404744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332622835744) (lf 999876089399148556) (lf 53332622835744) (lf 53332622835744)) (node (lf 3162431) (lf 8781541996272953114686) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 123154362794036) (lf 1335435) (lf 1335435)) (node (lf 30239724199971) (lf 116553870213172) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388921869) (lf 9372026976508780085344) (lf 44535388921869) (lf 44535388921869)) (node (lf 60480320782378) (lf 936849887629803542) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 13758472325) (lf 1008922871206674439) (lf 13758472325) (lf 13758472325)) (node (lf 11745452199) (lf 7822320307239519846454) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966728) (lf 738665111585325064) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023635) (lf 909828290536620064) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 9150404799263056248856) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244535) (lf 1144037459110920250) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287234073) (lf 6272586616372495335436) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 882806693846089776) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 900819985864507436) (lf 10805747853) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 9150566955237920948296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772459235) (lf 720657310145576980) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 8781587038866296668234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 1053942377423388726) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 1144024264971190324) (lf 12416589991) (lf 12416589991)) (node (lf 5436465223) (lf 9150666053121420951658) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 6272613645666841002010) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302667) (lf 1080987063388209159) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 9371900852629469298742) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 7305658340891777351716) (lf 974903) (lf 974903))) (node (node (lf 100615985504407) (lf 1080947480969347096) (lf 100615985504407) (lf 100615985504407)) (node (lf 139650796011678) (lf 1144024264971190336) (lf 139650796011678) (lf 139650796011678)) (node (lf 122060489179290) (lf 828753600296828940) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 882809992917844030) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 131948912050220) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 9372062992111659581512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909249589412) (lf 882806691967041556) (lf 125909249589412) (lf 125909249589412)) (lf 3252619))) (node (node (node (lf 1122439) (lf 136347495383051) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1053965465221333044) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 6493920521460625080328) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 7453250302382673575962) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473609) (lf 1117024658312331376) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 8634112154473037873206) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 8781541966586139164680) (lf 117112082825364) (lf 117112082825364)) (node (lf 69826908110942) (lf 828759099599880230) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 48930482233353) (lf 8855392002071987912728) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 1117015860944044096) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 909828289194442764) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 999907981276201030) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516225552) (lf 1117009263874179116) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399367) (lf 9150593983432754987092) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 999880487445659668) (lf 131407143526567) (lf 131407143526567)) (lf 1008889888475185176)))) (node (node (node (node (lf 548883) (lf 123151745122315) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1008906378532012084) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 8855473103149164445786) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711983305) (lf 7305658333195195957270) (lf 16711983305) (lf 16711983305))) (node (node (lf 352267) (lf 954873077803057159) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 900819985864589366) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 6493974564656153624584) (lf 123709085573325) (lf 123709085573325)) (node (lf 7583957040) (lf 8781650062872800903194) (lf 7583957040) (lf 7583957040))) (node (node (lf 5570224147) (lf 1053925882802372632) (lf 5570224147) (lf 5570224147)) (node (lf 12416639129) (lf 1053952271081603130) (lf 12416639129) (lf 12416639129)) (node (lf 8120967257) (lf 8191020978444014092300) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 7305703380186586021930) (lf 3350935) (lf 3350935))) (node (node (lf 10404224882845061103626) (lf 9371981900930087698456) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311491) (lf 8043735289215570313288) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101313232) (lf 6272568606372032331796) (lf 15101313232) (lf 15101313232)) (node (lf 3195205) (lf 1071961172301512766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 131948911951883) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 131948912050228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43985633099788) (lf 9150621013826612281444) (lf 43985633099788) (lf 43985633099788)) (node (lf 131407411765419) (lf 855766398478565398) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 1080980467862077524) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 8855337975369133785142) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 7305658325498614562824) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1728691) (lf 855771896036704288) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 954846689523875864) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356211759) (lf 1144040757645852730) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 101166881636400) (lf 3260687) (lf 3260687))) (node (node (lf 87971266199692) (lf 1053942375476805676) (lf 87971266199692) (lf 87971266199692)) (node (lf 1630279) (lf 8855446071655795523656) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (node (lf 3260753) (lf 1071978764487606360) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221568645) (lf 1116992772206690358) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 1035944469373550644) (lf 1368201) (lf 1368201)) (node (lf 6375989323) (lf 5534653800828964536328) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 7305649328194964455450) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 1144037459110920199) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 8634058111277509328950) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 999900281473581064) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783975) (lf 7305703376888051138596) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003801809030) (lf 8265042148516679974936) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35738356162593) (lf 1008922871206674496) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338139) (lf 828755799320117260) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 104465953390654) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 954873077803057196) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 9150566957436944203852) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 855765298966937620) (lf 61029808136231) (lf 61029808136231)) (lf 9060057099))) (node (node (node (lf 1122313) (lf 109960223064128) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1053968763756265524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 666607517547266056) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407411994799) (lf 828759098794573850) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436219409) (lf 819738698689380376) (lf 5436219409) (lf 5436219409)) (node (lf 531458844581576742) (lf 8855491097756464660534) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6376071191) (lf 999873890375893000) (lf 6376071191) (lf 6376071191)) (node (lf 140204310388959) (lf 882806693175001126) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929289) (lf 8412697165899917639704) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 1117018059967332416) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 7453340366678639755276) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 114361558040656) (lf 3326247) (lf 3326247))) (node (node (lf 10805780625) (lf 1117012562409111596) (lf 10805780625) (lf 10805780625)) (node (lf 114912455598217) (lf 9371972926716181774420) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143297191) (lf 7010456384819777716246) (lf 131407143297191) (lf 131407143297191)) (lf 1116976278524854279)))) (node (node (node (node (lf 1138821) (lf 136347495268359) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 4295442484) (lf 29140078338053) (lf 29140078338053)) (node (lf 129207314768067) (lf 9372063002007264231514) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040049) (lf 765694405930991638) (lf 2040049) (lf 2040049))) (node (node (lf 1400971) (lf 1035937874518523976) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1008906378532094006) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579145) (lf 7453205256490795139080) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507124760752) (lf 7305658338692754096160) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 819738698957897752) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 1144026463994478650) (lf 136351858475160) (lf 136351858475160)) (node (lf 8120901657) (lf 6493929530858903093260) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 936849888971980842) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 9372062965723380514840) (lf 14698111123) (lf 14698111123)) (node (lf 125908377215173) (lf 8634031099575349706824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101198496) (lf 7453160227091591118868) (lf 15101198496) (lf 15101198496)) (node (lf 3162439) (lf 936856480538820676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 136348770959412) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 954873077803057204) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 9371999957110039068772) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857655943338) (lf 7674737329858134196246) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647199) (lf 1117009265149542484) (lf 647199) (lf 647199)) (node (lf 62126769446959) (lf 8412634131997808754742) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 7231889363602151653384) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 882793493800976416) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 1080947480969297944) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148527) (lf 918844280247222336) (lf 34638576148527) (lf 34638576148527)) (node (lf 51683154018330) (lf 8781343810401557757964) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195157) (lf 882802289893998640) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 4295442476) (lf 4228128799) (lf 4228128799)) (node (lf 6912811079) (lf 8634103157169387765832) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 8781397857995132813332) (lf 1876069) (lf 1876069)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 116553870163979) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 1026940568519524404) (lf 1515685) (lf 1515685)) (node (lf 7449862223) (lf 6493884492663606050824) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 828753601236353050) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 1117018060974129252) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 48384216547348) (lf 7674701293364533772296) (lf 48384216547348) (lf 48384216547348)) (node (lf 8121139288) (lf 101166076330020) (lf 8121139288) (lf 8121139288))) (node (node (lf 13745439023113) (lf 9150485864056349065240) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362469408) (lf 1144030862041055296) (lf 4362469408) (lf 4362469408)) (node (lf 8523604059) (lf 765688908372852748) (lf 8523604059) (lf 8523604059)) (node (lf 3211553) (lf 909834889216999492) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 1035937872303685676) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 9150621000632472748108) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911075) (lf 8781532965983954173972) (lf 16040911075) (lf 16040911075)) (lf 83571943768088))) (node (node (node (lf 9740205143286557491204) (lf 119852807749643) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128654538793098) (lf 1117021358502264884) (lf 128654538793098) (lf 128654538793098)) (node (lf 53331750395977) (lf 828744803935240200) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 891813891624452122) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 1008889885857513496) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 9372062982216054931510) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376022039) (lf 5903624713299868942348) (lf 6376022039) (lf 6376022039)) (node (lf 140204243271902) (lf 101166210547750) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349909) (lf 9371927857734559154200) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412128323) (lf 1117019159478976576) (lf 46734412128323) (lf 46734412128323)) (node (lf 1144036915530023070) (lf 882782498684698636) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260715) (lf 130854232637528) (lf 3260715) (lf 3260715))) (node (node (lf 1008894837821472912) (lf 1144037459110920236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 9371981933915436531796) (lf 1663051) (lf 1663051)) (node (lf 16711999717) (lf 6051252714582900473878) (lf 16711999717) (lf 16711999717)) (lf 3490021387))))))
set_option maxRecDepth 524288 in
private def p33158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40a943cb80ea0f2a1e6c07507993f061b88ffa8ef301cc7e0476d8572427a3a8c77904e5131e07981bb040e025414a806b022605a401f90930e321f4438487510eda006c88f8199210641342d484c70646449636686aa82eb05d488d512382de07b2890c07103a205e40a850c3a18601e288fc0950226065a88ec5bb0071446e08c815580e2055288cc4410965445e0779092a17b07440abc07102ad0b1e14b80f306ae0b1a7fac1c500d60bcc85e47318b2a3fd2061c0c308a2161c39887d10eba1ec40f882c109210f3e03a83cea18b07542be50b38cce1c123abd0b30ead1dd68628774a22b072482f47af8f261eba889c7d10ea1435614a80e9209a0a1486a5111812603a41448047014942ae00d90ab0ee9443e088815d0295443601a802107ee0ec2885c2d90d5544260e880e0a20f00dc1d9477b8ef609da7eac09f1fa93f7e02b8fde8a7314e43555105851203a4825423780d608da840c06f2101030e07b845101851cde39b80c2a20701ac1799076a203042c23180e0a1ff13047eb50fd821643ee23280e08e2f1c5c05450f9859e03823a1c7c90e8543de347848ea1eb0d5c0f550f38f3e1c6285ad0b503e141de83b80c2a1e30a6c82647a98fa61ea2877c09f054e0382212c0a1084943b603380c30e621f4438c807d000e4142214c0a1085143ae1f0848ca1d30bcc82f50e78d9e1aaa872c03d0151174e2e986aaa1c71c743be50df889a019c1b390dea1c3019c86fc3db07891cee39d80c2a1bb030c39887d10e3201f286dc62908193f962c38fe4a1b31c743da50d78e62030a27ec4fd0d5541468288236a1ab0294856d0ad0ee9434603390d0a1a703b4040c067010143460208078a19f058c076829520bd43361ab82cca0ff161c249505f80ce41fc3e18775046a0054003905ea0ff019c390874f20fd41de83b823a8f231f243c850638036030c831870c8f031f0c3c050cb8232431a864c0df096d431e03881df02a51e663e787988f4b1e4c3d250c58f861d6238bc71701851cce39980c2a0cb0c840619065032d3f9606184931fca1cc2861d09503d5430603380e5014a01ec85fc71d0e5142f608a814a84e30c8413850bb8982155c29e50b9812e09c285bc33506b142d63a58760a1671f243bf50b18f761e4c39750af8f0242b63e1872c8e2b1c543dd50ab8f861c4a39cc7390185402e16c82e88ef31de480582c6a153128c34f50a78d8e42962ad86f2a1470b741a083268e7f1cfc3e9871aa1430b64193509f88ce038284ec07103ba0c040a8509b85b20b9a84cc2730ef7030c831877aa12f1f443bc47718f9e1dc284ac7610e3b1f3c38e509380d6424a3c3c77b0f0e0b22802c0532009424e01f80788e4f1f4c3935049a0920b22848c09700d6081c84182730ede423e3e9877aa0ef41dc3b8508d80d6420a839c1bb0186029c38bc7310fa21c9238ac0c30e2e1cea385c76d0eea1c2c38a87190f4641ca39ac735018541ce839807ca117030c1e287350f431f3c3d0508983ba421e038830102ad42163ba87c30f45420e1038236a1030fec047507f80f200140a5507d814a0b1c83dc7270f0f1f4c3c35079814211840705075a0ea030a3a5c7cf0e9541de3e78734a0eb1cdc801814a8f1b1c543c6507380120f123a3c7d10e8d41c6034804101da058c837c079208f030c8238718a0db1f243ab506b87d20eba82dd05b0ed941a60e1814aa0cf1f443b647538fa61d4a3cfc7d10f3d41963a990638fa61cca830c75d03d91d363a687c90ee5417e0a5807920bb1d1c82dc7d10e3141663af90578fa61cfa827c09f209d3fe60508ff8a0ab1c543ba50538b4a18aa828c77501861c5439c504f856209fa0d0c09d034141361038234834304840d0504b858e41260618785208f1f4439850458d8a1bc2821c4750885410604e81a08d7b1af4370434f88de165a1a6c34f01b60d3281fc66d0e0140f61cd84e8a077121c2c55039815a112281bc6bf0dbd40d635e86f2a0670aec1ac5031897a137a817c6cb077e1412816c1e106a2037c2be502b9ffa00e2814c6c90de5409e0f3835aa04b130429e5023828e0be2810c6d10e01407e10982b304f940763678519028e141a80dc2b104f54066157827c8973106422144af895e033425c50178d920cec17b50158a1e404e25e84dc9aff35fc1448f3ea023082413d4ff388de3fca7f0c3711fc1403e050846906e210a2806c2c90eda402e3e88784a01303240668576a00f11bc0ef85768f1f1f443c743c780ea0f1a802c06f020205f404750038f921d32800c3c90bc317842f486b89fff034c06c80389ffb082c10686b89ff701d423483c69ff311ac2144ff788e603827fac4651fe707542bb4ff1889a12423dfc7d10f7d3fbe36886e89fdb16547f5c465096d3fa608382d29fcf12343cf8fe58fa21ec27f1c6d10dae18927f0c0a108d210827eec0a106d63f722bcc46300ea0fa41b483c88aeb15e406e85749fb3118c7ec4fdf80de04141fb808e9fbb10ec23084209fb7118c1f883c69fb30fc425b4fd7880614ea7eac2b304fd3f4e107827a9fa3100c3174fcf88061502255c49b095603827e6c6c10dc7147c3714fcb86361ba27e4c5170a222fb27e3c4cb099a00e27e2c2c10d2d3f0e16e832f06493f0610782af04913efe2ab8fbd898214ea7ddc2c105153ee6240848717b1) (ReplayFast.packedGroup 6 0x42407d8d128f0f18a43c3523b807a10bc05350af850a42ba91cc3e507c238f285cc05f028142be05290af217148de3148408a46b070c08a8196a46744b43945231a17e02928a6c04d229948be04f82b101c11cfe1f184db0e7e01ea916c111022a33f239fc73f026948ae386871aa453018c01c52278b6e1b6c35c522586ca0d8c7a05223852608141418272a0f741ec16452218d1e0b3290fc1d7024205621dac469076948760ec82b10695486e25e850d09bd48662d186aaa42f168c2e252158c921bc2909c39b09e140f6264903ca4231324274520f88e61a22906c0ff09690ed61b883c887570eac01283b4a4170b04904c4870d2d481e07f80b0a40b0b5c1735203899213aa433c4c909dd20ce4198866a4030cd419451ff8126025c8ef51fd8d3218ea8fdc39f09e112a6254859ea3f30b5c19d82f8a3ef0e8c2e751f58a22137a8f9c5af0c7520ce04a809706560b6441951f18832152a29fc5590a7d47be354832aa3db1d9c3d951eb83ce164a8f4c13f09dd16ce2d985b10071479e338866f01c2478c256859aa3cb19c407051e383f607cc07051e1827613aa8efc2c10519477628886dea3b70dec22151d988ea165a8ebc32d06b5475636086dea3a70b6419551d1841209f28e7c6bb0dbd10de2418436a39b169431847a380d61e8c3d090550e6a004411b51cb813211643e351c9813603ec07051c786420d12212c42508520dac22451c581e203940778d68a1e70f14879807ca38711bc0e7854503f615da87dc1d5021243ea8e0c5b50c7546fe02183d7078a43cc03d4d45993e3d141f18f3c993f0f5c1ee8f3e98cb319464f80e51a89319607680e718c945ee052917b03d9420e1ab81bf210546f618b8158a3770724179814aa1c703bc14d820721c546e60758049086602a23c3c283040a1e1a8dbc1d303fd46d60ee8152a23b16f488e51b38a6a15da2f9c4650af917b62f685f30d7146c615582d286eb0dd41b986b8a0cb025c14e90648ef7025c14e83210ef546be82d82368e9b0bcc08890690e9a052a8d6c02102a546ae23183c8a35304640b98152a34f19bc37f51a5897e14ea8d1c20321a2416c11a51a188a21f1a8cfc07103ba03828cec59503fd466e01e83e1086601ec8ccd0bf014d465e33c86fea32b199c31f51458536081c04b806b0e6a1dc48a2510980e244228c9c5a30b8d4646072803d00f10a7e14f8734a31f037c258518d83c20d2a8c5c2ab03c243f28c4c1e11fed43c6102827321e208928c3c5b50c8146162c4848ca30719a40705181823205623b6c1dd00e21db28bfc5d1079145f60f680a722f71c9c3af516788e6459a8bcc46f079d3fde15c8ff6a2ef11bc1e651758b5e19028b9c7410e5145c60ee90e0a2df0f942c4808122db42540f6516b86d245a623783c6a2cf1bf48a75165a2260662893c287224d443e38e8741221e01ea88fc0f3008a447a8b1c2d9064945862319152a2bf10cc053511f850a447a8aec17902ad456e23183c6a2b316240f6515788c612c28aac2dd064d454e1b483c6a2a300dc1d750618f8e41828a7c2b90d11453626d8134a27344e41a5514b86d20f3a8a4c207228f419c8a2c23522870bbc1a550e3850a00f4871514183ba055a89fc5d1079d44f638e807ca2770da41e4510181de0f94880513985721bfa89bc363078944d606f834a8f0f0a4c3c38272a2670da41f583b0a2631bf415c8352a25f17341d8512d8e3a01e2895c0ff088202c2894c3690761438e13990e300f1449e0238205223f029485782728ea3025c14182050ea1443e287813486df0dbc1b686b8a20b071c3e351018d1e114c24750f18ed21df2875c29520fb03a4023828920f9439608484b0a1c304640a950db8ee241a2189c16320990c3618686b10625435e21580b0a10b42141e240c381ee030a3a8c2930ea141f6049907ca1ab024c86a50cf8126441238bc0930e2d41460359050a0ef01ac83b507381ce41ca800c07520011c2e036870aa0e306f48384271812e09c2866c0f121d541fe228907ea1870a5c86650c18132436a849c093218142460de910e8fa701d488047d1837a433a3e7c44f21c11f3604990e48f970a6c848407d80ce01f203cc06700f101fe033807e80f7019c03d4197812a065a11ac06b046902a604980a884e7025c1394199812a06620cdc09503350f1603683c4814b024c05244098132102211cc06b047108f6035823c847701ac11d414b80d2052a203c099080d102e04c840a814f024c05340ab812602aa3e4c483086909de04b8276881b02642064275812e09d2387c7cf0e1d1da63e787688e831f3c3a047c78fa2435a384c7d10e111f163e887c68f4f1f443d347938f261f323e1c7930f891ef63c987bc8f771e4c3dd479d8f261e723cbc7c30f951dae3e1876a8ec71f243b1470d8fa61c323b3c7d30f2d1c4e3e9876680371c4c00d47118e22006a387c70f00351c36386801a8e131c2400d508381da019c861506980d643c2826c11500d241a280fc1bb223d406e04f901ea033027c80c5011813e406a7fdc09f20213f6e03a8fda9fb304147ec4fed82123fb2210c0a1084102c604d80b08847028421144278142109a124c073049109ee04f827a84fb027c13e427f813e09fa7e9c09f1fa50a0604f8280879301d41e4415180e205420acc07102b1023e037808e82a7)) (q (ReplayFast.packedGroup 6 0x11e43acc5150b15005606c80c7096212dc948875900e636e46ef85d705461174215868d01ae00a440d8ddb06ce0054313862904fa370a40dc0731b721a746e380ef1bbe0a8c21580d7005210f4686827b1b860a1484690ad0f991d66215869d0d1a10ec220881b1bd2035c014827b0eb24bdc0ad8dcb1a2a37c48718dc4903701cc6da8d0300e636fc6dd80d7005209ec31f8db3050a18a440d475980e201943ac8da31b9a36c46f58d1901de0a540b181bd0132115401e906e8eb301c4037806508ba365c6328dad1b3e37246888163037a024c01e87589b2f175c151845d01ae01c4032802901320d9c00a86270c5209f46cb8d051b82369401e80e502c606f43acc0790e3a1d62897ce3102c63aca244c02b003a44ba23cd30d091211fc23c93172636056c1f083e507a2036406a807500e201bc015801d25e63e6c6f181870aee00fc90183b10b9a3b9c868871b0e4e06cc0538d82a6374c5c98683e508f21fac03a80711c82378c0af86e50ff14c5e98683e508f21fac98b53198c2a0eba98bc12d0dca20ec17493158d521a8c2824dab80ea01c4703815f1b554c4e20c863aa61b145423c806f00ea33aa981c07300ea01bc65b82a3054233bc37e8cdc88f3121c3f583d908f21b944765301899215da432c20325d111e61e983db07b201bc23c8ce68cdb0354013904088f300ac00e83d108f218541d8447987b60f6423c8489090e036406b80d500e201bc01492f319124c343758577240606ac6498095038649ec333866d0dfa09f46708cc306420efc432527b80e601bc65d806519f24c44151927aa2e708842e450f3814e45cc09a4fad8032001c8794e4d87221d9c38d48458d8e1bca3f5d3031c9a3eb43f592f326020c6442252f380ea01bc67b83db1f51211606a80c703fe01c4037861f25e64bfc6448ca3028e211297fc07500e20f6c72081631d894bce3f784870fe91fae31193031c9a035406380710fd64bfc18c81ff25e621240a38e08a607393418e93029c9b3eb4989831d26021ba431180d901ae1b4c368861f0d123edc72683e51146227c32788aaa627188c98451bf86c646fa987c07500e601bc1ec83e5196d3eb67d6831d261d4c4603a806f19f2175c6754fb581aa01d40388e471f4a0bcc2eb8f9122623ed2987cfad01b20354063807500e601c403781ff0c46099412f860d0c3e12dc9848cf31c8e3c447d28ee91d923d240b192f3052a1f543f983bd20e14c3606c80d50af94c2e039807100de32ec70c81631d454c2698485190a3a2262984c7ef0a2a1faa982c767071d3ede03a807100de33dc64584fb19d93eb698093049c9b01d40388fb71f5a13ec72653078d8a193c377530580e201d47be8f6f09f638ca980c0d901aa4c0297fc0d901aa01c497f930302ce4c04719530381b203547be93018dd21b442be52ff81b2035403786e90da215f466b52fd99aa059463f52fb82ba31fa97cc027003a05026d4cda902c605a46cd4da99b52057c70152f781aa031c0ff4f819ede175c7c052f5867640a2422c84b03ce2112979c8990fd6079c43b47e385e61f8a978c07500e201bc7168ccf02c63ab2977c7f3077e1faa976c6cb24314bae25e902ea52303640639290a5d30a54828470b8e1608da973c6b30d6e0852972c20325c70a8c11b52e1891a44f689e87b4a5bf014407c808e89db00940158031006e3f1c27652dd889a10b4203838f0f321eaa96dcfff07914b6623883c8a5af033406586fd0d154b561b58420a15f044c0cc47ad8db21c023acc29901d21cd2138c54520810056204865d0f2e1eb2002c321050a09c40cb8005002a42ba138c75920da1e043958271000e0292969c537033542be14990aea5a301a40e58738a59f0de435c52cd818e03141b5806100714b2e0b88152a593151c7f0423d853608f2963c12502b10b0e04c8629040e414411b87cb0eee0b0c3c9865ca58b0ea402f85cea58711b4319837908454b068f1859aa57f109422244a9805600742cf84a909460eba95ec6d70dfd4aee27584f109960eba95cc6d506321ba295bc387256b16942e152b3870a170a958c5c50d421b82957c1d3245d4ab695286a50c554aae35284d90b8d4aa620c8446a54f168c2e152a58ab214ea951c6470b4e18aa950c4a5015a111294fceed1df618a478151afa35e01f294ec5550b1d4a6e050809b08894a6636692978b4e1aaa81fc6d7207d4a561968700a527120434852918d3212da947c4830b154a3635786e8a3bb1b048ee528b893a167a944c3890b854a1e3228642a50b15dc38252838c8a1bc2940c13105d149fe36186e0a4fb0b5c174527b8cc21e5c39c52798442426a93bc0a1013a15a42a75275880618aa937c0a1013a49ba811c6cf204549ce25e851309bd49c62d2826f0c63100c318526f89921542936c5550a79177e2ef86b8a4d711d434852698142027c8ca52678b4a1712932c6c305f1498e25b8444a17f00f403d90bf0f994986197835aa4bf199c34f525d80ba02c292dc26f0649496610882130d71495e2be80c90969495603582030e11316607480f318b1494e083925183a60382927c10703aa0382926cf6307c23dda925c4710799492608a81c300d21ccc39a870d0ee20f0411e52478b4a171a922c2c106b1490e36286f29be337143148df0a48334540b38cfaa47f057c0b68e26a47b) (ReplayFast.packedGroup 6 0x13d403a807100de20d246dc07500e201bc67588b78a023222442c06f110a22dc1328c70916f221445b83dd04ca375245bc07504ca3742458c075116236cc6d648b180ea01bc63a8c72910b00144428265104d22162aa83d101b2031c34e8dc9096d21f62808e30906b13dc642482780ea33c43fec7fd07ba206e1ed8f768ffb3db4254c3e51ed500163fe84a907b60f74002881b04ca3dda40dc0d7018e1a7416947e384ca3d8a002c7e3116233e43f187fd09520f741eb80d701aa01cc03881b1000a3afc71e8f07193e03b40b181bd0fa20a5487482ef06963e1a3ebc20720a100163f187fd09520f740d880710fae38247188e2701da097c709804100e206d469380731c320a5406b80d500ca00a40d5827b1bfa387c0dd90d5000a0bbc1a58e368faf1f8c3fe84a907ba06c440d87d71e6e3aa412f80ed02c606f44138ed88faf1f8c3fe84a907ba06c440d807301de1f5c77f8ea32616097c0de8ed1104f01043fdd16d00f11f5e3fe84a91b8610ec45884a30fc606d43eb87fb09520efc41a82c1104e222c442860d04424ac46eb4835906a236c429c22105d91fee3fe84a907ba1f8c06c80d701aa01c403780290b960e8c97c818d04f619043018619062e1a146eb834b0ff6214c47282f30bae3e5a3fdc2c1206e222a3ebc3d101b2031c015801d0fae1fa414a83dd085610ec3fd8d731a8e362412f845520e235323fdc29501de0f740388065007a02a4394871d0ee201e4897816304be3a6c10183bd028a08d2254c7e3116212a467c47f385364232254c7fd00e201d42548e4111621f8c6e485951d8a058c076881b0fe63e6c021807900e201d472085951d8a06f40b180ed22d91fd63b181ec8fe712a423a837b07cd12a645887e30ffa37242ca83d101b2035c03a807100de0f8c2548f5d031a4bc46de84a30fea146c3fc86e90da61b4434487f30ff6193c7b847e9a63212ca254c7fd07c622c43f18dc90b2a1fa443e84a90b2a035c06a807500e601c475d8e3b1e0a1f4417982ef06963e0a43ec69d00ea3514254c61509511fa63fe83e311621f8c6e4859500ea1fa475d887d04ca351243ec07500e238ec0398f050fa20bbc1798f831023035c06a834a8fd3031c1e880d9096610ac45887e30ffa37242ca825f08823734408851d0fea1fa416087de90230f44015801d02760ec443e8811063a149c410487d90fa149c30c8dd690fb21f416088b69baf23b416088909aa703bc03a80731d9e354c020828924661f326e6c07500e209947128ea71ace3b5c0b380ed007a46648684dcb8e4e029a6e4c1b10b31371e7be82651e95370612f8ee68ffb22c43f187fd19f306c42cf4cf180ea01bc6678cd507b2334a3fec07500e201bc3fe8ccf18fe200e27d8cd48ffb22c47db881b0ffa33c41e8807500de33e46de880318c60f546304cf999e2031c1e880d90966370c67c4dbd818e370267cc59500ea01bc34e8cf9198a331e1ea8cc699f301d4038806f19f236f46714cf980de028c62c807500e20f540248c85193a05940de917b0512097c6554cf1818e0f4406c84b30d1a165406a807500e601c40378065005633ac6448cbb194606f44018c690126039c6e18ce706c61a7434c8cc9262233e414a845d0e661cec93d87a90f261bac32e86270afe108c29a8cf10862101a6e1c0c707a2370606c84b30056007498c4803803a481a3fec8b10fc63edc2ca807500e601c4037806508561ff412f880319d6322465d8ca3195e339c0de804f04ca332407983bd036a31a21dec29504060a2438b80a9077a1ca43b882369007206c3f188b11f6e1ff412f859500ea01c40378dc1190a32746558ce302ca013c037807504ca331c0798071190a06f40da8c63100645ea6e0c07100de0f546dec4fb1905200e06b806f005209ec6e08c5b050631723fec44101ae0994014825f00de36f413d87fd1b82370a3fec80320161ff26e1c07500e201bc6348c6309f6315a6e0c285051232926dec07500e201bc6638cc909f631f26ddceb107b63ab2464cebb07b63af2458c8b110361fac46988c907ba4752464c8b110361fac469807100de36e464485038a061b7a458c81b0fd6234c1e880d9018e01d40378dbb1b8222c42938ceb1f360f841c38fa51b7a23226e0cdbb01b2035403a8db91f524c042744dbb90361f743f180d500ea01c40378dbb08ea36d46dc8ceb1eda3ea4720825f01e2232c1328f45052a36fc76292ff037a1f4483890e905de114c7c591311f5536fe06a80c702fe07fa6dec615096d36ee1bd83e71b73206c3f5851b11a536d603a80731e1a4c3c78548cb9dce0f9477247e38fc601d40378c73119636b66f083e51bc5232e03780750fc631cc6f280711b3a007446585951bc6061c0b383e31bb2143c3f692030cda44ac0db48cb90360f4406c80c70fd6234c25b86091196146c3f5903711a51f8e6d683dd07ae0f443f180151b670f741ed8dec8fc70f446d683d707ba0f6c6f78ded01b2035403a807300e201bc2ca8ddd1b7a36846d7818702c64bbc6d9920309d615fc35786b30d6e17ec37e8dd7062a1f8a6d9c02b003a36c630183b098eb31dc1ec8c749b5b01bc0388c6b09f631da40dc5811035369604a90729b4701cc0388ef31e7e3d347138ed9087611741518f47013241c26cfc2a121d1365e1328f4898cb08dc1778fb49037))) (q (q (ReplayFast.packedGroup 6 0x1940c287d5045e3acc7188eff119242440de81111eea11541b38196845f01bc002812d00e206143ea87190e8e1c6c00e83db007e01cc0328eb11c5e3bf484881bd02220ee41dd81978e1a08bc3e3402b803a0f5c1ee8f62803b1d24002807100ea0074716819700de04b43fe8f6d03164bdc2ca84f71edd00763a4800507a20364063807500e200ac00e826509121c4c91f8f4507ca3d0c3f48075105e359c072803f0856232c38d80789197039401f8dca8e2712240cb80050e9206cc38948c980560074440c43b1fba212e90183ac8e27212c0af80ef007e0f4403a88811b6a445c38d87270e26097c46588c91b020f946c148c9840600ac00e80a7051210ac11285bf075d220606c80c7005600743f4842b0222057c077803f00ea035c06a80790e321c6c3a3872704be354c14a91bb014e35d46a591432345212e077803f00ea0f440388e4107ca05b471f80790e361c84393878d105e3494425842b01520a2412f8e10909701c403a80731c2e0a5406c80c70056007425983af0d1a173416482891c2120be00e912a8cdb080c14a866d0e521dc411a82ef063d19b614480a489131d2403a8005032e19b4244481585820d7a3edc3870a1e3e6a336c26500ea035c06a807300e235143368e411e1a057c08891170e321d1c8dd8f8b034e3a2c8a1904c8cdb03bc01f807507a20364063807302da0f8c78291170e361c9c33684b10856029c0d98d7c8cdb01d40388e3b0b2a13dc7ce448989120f941f18f9889133e6c1f08fa4832f01d40cb8ead091209947534489800a01d40cb8ead0e9201d40388e07022204b46d580731d3e445c38c871b0e26415c39380ef007e0f4409a84d509123b0c3368ebb07060df40538d4304be3a6492a80990fb610f4760466d80ea00ac00e83ad085611040538d42891301cc03a8e9f07a2035c015801d005211d41f088c909120ec474c85bf04060894141827b1d4911e62c08478898f445c14a9046832f131c2cf819684b3028c0db4197898e19b412c8749000a05a4076803f01ae035403a807300e2019403c87190e8e065c7858e3f1d1242447fa8814832f1d24002816901da00fc03c8719222601d403884790fde0c5c18e8881105e212c46982d70ff637e493281bb02260cbc0cb47fb81da00fc0de87fa8cdb131c3a4800502d204b403a807100de3dac0c284790fdd096600281ad04b21d2401f866d08f201cc03a8f0b037a05a407680d701aa00a413d8f29053643a482f8815a2863e22336c1bd01da1fea12cc07500e238b471f8d2508f2035c03a8071005209ec40a8e1d050a0a1c71282591c21131e3a4800507a2036406b80d5018e01d403884c7037a06ec0df81c11bf238d4721866d06a215a40d684b1096e10ac64244c787a203640638c75096210ac25b8749000a131c642c69d0d1a05a4076803f01ae035403a807100ca01e438c871b0e421d1c393878d0fda34946b3909121860bbc1a58d74898f036406383d118ea12dc2588749000a05a4076803f003a00a4220843d00f21c6438f87210ec61e340f584c70c2a08aa263c69d0d1a03b401f807500e6019434c8c85098e3c2478782992395131e06b8029035a09ec2634c8580ea3d0404c8c84898f05a4076807506ae0a541648c911cae131c7694c91852a035c06a80750506468c8a18f22990b01d403980711de2389479e8ed70222489492a4c758e9200140b480ed007e31d4896876098eb16043a4800502d203b40f644798b0e11e23f6c0e7014d1d26002806f00ea01c4642811100e632dc63a87ed19d233ac0b084f70a1e33b42cf8c9119ba46ec3a4905700de01d40388c85022206cc09a804518c53246678806f00ea01c4642811101ae035403281a7192202541a5835105de4c0c37e8cef08a606cc83a80eb18c533e63a0875499e301bc03a8071190a070c0d38c908fdb0014037807500e2321463a8cf1193a0574088812d07a203640638cf9096610ac67581870a1e1fb4278844118c6362602280e721e533e6002806f00ea01c46428c7519e232740ae812d094633c4037807500e20f4400e8ceb030e146c28787f90fda184495d4cf180de01d40388c850b2a33b427b8cea98eb01bc03a8071190a33ac27b8db891cb0bcc3e847fb82c61fea46dc71900f122de14480a891630bbc83b4885840608d241ac26f1f851f7632785da877b193c19d9044802b005466783e31eb900561ee83d519990016002807100de221400a88b1077a1f7447288b68fbb01d40378071106a33aa1dec82700ea01c41de87dd07ca13dc71f47dd80ea36d42aa80711f4a3d147208451052a097c46585971b7e3b142c387dd20e10ef603883dd07b614047234015910a00142aa807111b631d400a83bd07ba33c46e48da099e3001428083bd800a221446d8c75002a155403a8071077a37246ce43bd91b600144428c75002a155427b80751b92378a00ac0d701aa01d4039807119e200546f18f451c823c340778295039606c476281630fa243a4177834b1f1500561e8929119e2036406384b107ae00540d88cf9077a01cc03885011c310ef607783d7085601c403285011c1238f40e0825f0882384c6938041077933e61eb8ea904be368a678c3d12612145428d831d11a531d646d8075000a01c463a887d1ed931d603a800500e20f74639c4f71c59236e00288db11cb) (ReplayFast.packedGroup 6 0x3d361c490129e970dc423484229e8f13043554899800a22627a1c43b08c213a426584c908513d0636985fa9e7b402c17482d7151d3ca623085969e471b1c2af86f29e2b10a423084489e1f03741a948ab800a22aa784c005114d21de00288769de700cc01a827d01be10a274cc0db01ba3a62778c2b11dd707641a84ed1806a00940a04ecf80664102760c12d05d13af625080e09d77078c1ad4ea78946165a752c6c906761bc2751c37b25693a7e36b85fa8fd719143f54e9984fa00dc21444df8d52137a744c21706f6173a72bc109096d392e2d180289c8b157c29d4e438b46300616b912497f330043278bf89c7f192432b8bfa9c7b12fc9524e3ba49a3352712c7d50319387606d81fe9c33191c5ff4e178a2e4752708c3bf0bb537f619a8b309bf30e1c80a4df18bf6182c1e34deb87de0f1a6f4c49d0b2d37961ce85ce9bc3018c2244ddf8c9e41126edc1cf01c120ae002882a9bb314842918bc29baf1b443814dcd8c421da26e3c6a905d1370e15986869b7f14842918a4c9b7b12f494c4dbb81e24b826dcc0e722f536d60e290649b6703c48b7477b838a1dea6d6c06b21a9019607380648fbb1b143ee4dab86ca4b726d1c385254d367607b92209b2f03b48914d8f88ca495a6c0c29d238d1d360e4874c9aa70a4c88f468381361a0a45bc047116d350e32492ac9a4b071c9694cf183f21662677c0eb22bd327e1559252992701140524c9181d6466a645c0f520fd321e07990c2990b11648604c83807a424a2bdc44d0af50eee0ed83ba8fdb01143f64c7583a24b2a62cc0ef18b131960f091308f9b03943e6427183b609c262bc2b11ff5232e31a901a91930abc7e948c380b608aa417c6090c420f22413c5d70e15204604a809723a5200e23987fd856603823fdc13124e51fbe36386ee8fd70cb43d647e982c6367a3f1c6b706211f7e82e807a8fab055c8c0818e8ed70a0c163476988da0acc31b86848e173eb4385423d840e08f23a4c6cb0d821b1c6264489807a1222138c12904e11a0e03780f91fed1a0610182a1046919b6264854c8b2316e401c457b86ca10b420345038bca4b62263c1052101083e107901889130394918807888f304a42a49040877711ac2a3857a877316ec20b863a845f07741a942258d02037c34140d9889e0d8c1ef8433009203ac2898519071e47b424640d78a26146428f8bee818f015c1fc808e80571afc370402985ae1aaa00ec5d725c5001606c80c700e601c41e88005003a00ac014822507ba00fc1eb83db1c3238f4723882f04ca349c71380e501ae12c4948842b1c96175c12f8e13116e42b497240d780e201cc014801d000a00ac11283dd1c3201bc1ed8e4707ae38f41328e27105e349c072803f025a035c7248595030e382412f81692106384c71b866d0632204206bc5550b320f4411283dd00e20f6c72383d71c7a15540398e1904ca389c4178d2701ca04b44648e45007e097c70980d7034e19b46fe854f0c1a0efc29b88c281af01c4039822507ba386412f8e1304060994713829502b6445c06b8718844b01c40378c8907b20f546438c83105e099462b8c7d044a08bc27a8c8a845f01c40378c89025a16540c38c7904be05ac63d82890fbd089627a8db882931ca43b4822481af419c1df823681ab12fc26e4065808a45f2014c01d00520f6c1ee8065000a00ac2808fb31b2e01cc788815f01de445c14a871920ce097c77491a304063192032c0050052057c00e806f025a01c406b81870faa0f5c1ee807300ca0eec06a8f070fc63afc64f80ed037a131a06ac01d07760efc06a80050052057c037812d00e2035c0c387d507ba00ac0398065105e08bc6a38ea301ca09947549117052a1c6483387c7029208ea117c5810ff5035e06a83d1003a00a4002815f022204b42ca80d701aa1654014801d07ae0f742808fa081af23244178501003a001401f83dd005601cc78a8d8f1f62371c0498367222e1c6492a825f1dd5035600e8501003a035406b802907ba00140af83db025a01c403787eb0ff2061c0f1859081af234c28087ea81ab007401483dd0a0500a600e84fb003a0eec117806f000a04b40388029030e1f54651802b003a0f4406a806f000a04b40388187194633cc23c859f0fdd03560de807300de32ec06c80d5018e01941328cc9052a03cc39b87630a023edc06b84b7252215f434686eb24f5035e2c081ec80530014037802919e6122400e402980de007400281b318d2024c02280731976044406b806500521d2467b87310a6a069c649827b038642bc661906d040e0ee438847498a020072389c6af0d6e0c52117c01d00de00140ad815d194608bc6798489889e01cc0378cbb0222035c06a8065005206cc0d38c69192609ec049804501d6070c661829b040e4194924914319c108be03792f70b2a140467b402b800a01bc015822f02be058466a422f803a01c40378c7f07ba38c2015c06f00e200ac63f8803003900ae01580ef01ca00741ed83d7045e3cd4797882f1ac908be01580e5003a0f5c1ee83d101b2031c117869d096635cc2208f62845f00ac07680e5003a0f6c03a8d71036636ea0cbc76b044900ae002803f00f2209c0158197003a0f740388e31003a0f74037801d000a04b4038818b25ee16542808f7c832f1c643a3871b000a00fc00e83dd025a0f44039807100de)) (q (ReplayFast.packedGroup 6 0x2d329f3c66b27ba1a7a97dc26f05152d062888b409f273e4c4fe4da99b52326497d8c70a7cb0a0c1ac52bb83c64aea78cc39909d93b66332863c9dab0a0c8b14ecf83a64ecc0ff4da19d9e09ea6b5cf4f1eca1bb47b34d5f814236826a6cd4d1e3235ac1438ed89a9b353414182891abd35366a682851da94f8e19d833513554f8619a8326943b0cbc50e53df854e09fa9eec2a7055a18f29edc2a704f54c5e0649316a7b3075c0a94cef809233ba9ebc209050138260eb812102a136be0ec90409b430dac01c4c779c1236bc63b81631b4138269ea8c8902d238229eac15d02be328a9e9d3af13514f461bb8420a36b0c448da830ea79f157c2ad8c0ca73b1bcc814939ca79b0ae434553cb88de0f228fcc6c923f14f2659e832f15fd4f1e19a835aa78b3d5c7be86ed1efd4f0e26084bd17cd4f060ce854ca77f38c466a8f371dfe1f4475953a58db64ea435c5395a72a4e929dec335150d4eee16c925a9d73145c75c53b996ba0cd459153b786224ed609286b8a767032c0648350a7634ea418753af945209bc53f53ad8c8219ac13d53a985be4ea2895c05d22554eae4f289fd0a4227ba0c6c1df03194ea61708038a74f119425842c385460b0a6d9c16f1b654e9658683411551252619a86f2884b252421253a39f8e00e409c84eaa7431adc1875291a5222d345ae852116dd4a4694885270a462d129cfc1f90b394e763628af2a7373d5c79b83571d654e6619a8324a72f0cbc4a149758ab6157c4ba531b8a1a4c6a582c55712fd2a6e582834115354e5619d833515294e4e08e811f0d714e4606680dd03fd4e3e18d830ea71b0b6416b8a8c8ef7081c3bd538b866a377a9c4c4810d2d287e5098341143d2946528847f14954e1e4ec851d11f925ce4b9850f270d25ce4b9851d174910962128b5c929314444a453878a2625829c2c6490ddd4e0e28f896e9293147c4a4537f88ea4bfa9bed37f0a264df2298cc070a26266a212c51312a1103e2228425081e3fe2295c5310a4e14ac47c453193ae14c447d4b418a362d025cbc5110a362e5a9c0c99f0a522f3a9bfc9710a3a2e8a9bec50f12bd4dee1448488a6f3032c0648352a6ef28241108a7aa6eb090418853738b2e167c2b691e2a6e30da41e5536f83f24d929b1c38926c5439e2d290e69c23191c708536d941a08845414d7f9afe3b8a9b5c55523b14da63d487b2a6cf183456a53658aaa166a9b1c3871725479e8f386fea6a7191c9a95361894a125c070535f8b4e18b29aec2d70b6d4d6e096927c8b6f3b0427545918b6e16429acc39509dd4d5e0969356a67b088499e52d38aaa4b4a99ec2ed05ce04b4353933d09dd4d5e1bd84f0a6ab3f5c5ed5353a4ce1a4c1419332a6a303dc347829920914d3e1c4838717194d362328576a6970b5c87353498aaa1bca9a3c50d1e992f561c38bd4a68b120c2c953438262137e26f82e8a6830cb4922533f85824b2a99ec37b0b8d4cee11082e70d4e171299cc2c1248a0cb499bd1d720414cd62438690a66716943165331a04211cc6eb532f88d615da996c46d1fa610a275ec4951d794cae01b84d2a65308841734435880610d2993c13124f94c960f38900a6470dd41e75321890210d298fc05902814c7609884e4a637145428c8954a633143c2898956a4af495c2a8531781ba12c2988c52914854c3e322855520bd4c362398576a61704940aa530185824c02984c6d70e014c0e06e84b4a6034bfc1ac8645065a4082821c3ff20854bfe1608694a5f3079c2c6501d8982155c80e52f788064a8a979c647238d4bc6066857ca5df11ac21152e387064052970c47525bb15542c552d38c8a1bfa3cac7090f2a0e42967c5550e054b2e0f3835ea57706440db52b78262257a7e7c4bf1f9d4ab6011803707594a9693d91d4a5234a445ab4dbf9b7e2934538852114b136fe9528dbf0a5a28fa952ca430a4e2952948c52d1681498e04d80a1018a034c931527ba522143428b927aa5234a942889290a54b2fbc28d8b98a22b38c477f8cd51e6e37547ab82a105e6057c0779114a523143c5dc527b8a2a2e8a51ec483090e28f2939c46b08da417a932c5a70c8e18b292bc46b0af9495628a8519121d3e4e28c89069d73147c28d89569d6b3ad47c985891d713ad62c285831d69494e75b8f910b0e3e5278acf15088d4936223924981fe12da91fc0df0aed416609a905903d948ce30c8c1e8fdf156c3f7523184ba173a912c55f0fdd488632786909c8b130472251ed81460a328ebc6450d25471e1608692a337120c34b5193877e1f72860c6c50c9e43028bec4c11c8545ee09d84f0a2df0ffc7df45b98db616e435c515f815e0e94224511f8d821b82175c2eb223e171a898c4c909d2480c1b5912f80c20eba891c37b248d3a8e75184e8a23f0dec09684eea22f04b427550f98992018c02f84eea1e70cec1ac50e3a4fe2a6a86ac38909b9430e1c384dca183156c37750ad8d5e1c0a852c1e323ad424e3108a48a1234adc846c6211499420e28b8beaa1031b2419d90a4a0ff1b6c1885073842e0bb2838c4a30b3540de2889036a0cb0b4487c505f8da21bfa80dc6bb0dc1406611091929fef08849334ff5844248127e9c377259d3ede11083890b913ed623680e08c27184c1d64849800a21227d8c21705cd3eb623084229b8f1b6438144e39b8e138a7cec50d1849) (q (ReplayFast.packedGroup 6 0xd0458449bf86760cd454749bd96160cec19a8a90935b26f44d689bf0682274a4ded3e3137a0cbc4e3493192622482707c16b02ca366a498d39712a52486490893099333acc64c81671c0536569ca93c8960f2a7c1a08b069a3f059c0b6816f1b29346e68d82870506347a68dcd1b050a383a6f3d4c11bce10c468954c1886610b4688513d81e244f4a2254bf83a2054aa5ec44f0b120f6424954bb822241d262fc09718bd52e62b691a6a17f039485f54b7885a511431487b30f521022a22c42d288952d607883e50926436403d448fa162123a9fbc1f50b3124869fb89209e8316d47a054b3866a0cec54653bd820a2ad25afc33b27792c965678b25065e2d7aa58c023006e0ec293ac5a724e949b6260926ca37b063c8de8186a95f09bc8ef48b58a22145c45a52638746501a653c5570b15317e14e907498bb498c1ce940698b731746538c5b0506317a653c285050e329a65ec0d1019e0d2a652c0a1013e190262ecc5d194a0a2465e54ad876a46ac22242e3806e00d417154ab813e02848ba54a98c1e3f02a53c2b90c7952964c3848312cd08e61018238a9471a9c1735497a92e260aa50c43d01fe1184259549f852a08daa4ed44f08852b5e0788ad6960b10bc6dd4995923608844c84989932a04c453d4363809a0d8a4bac975160a262218ac6db0629526e2da863ca93316d4339863ca92f183488f8986a92b0cbc1ac549384de3eea1bbc3770a8610a29dbc5430aed0c46187831103ba4edc0a952958c8a4a52772c221256132b665683dd1dc945460119150a92303bc868548f874613a2a46c47308d64702a45c58703dd41f61ab829720f9416608881bd20b150060289400a913016c903548780c213a2a42c34105ba0c9276cc5b51db1047e08d811f0a99520e25184428ccb19948e0509f813e0acc84f5481854208ea9d0c6af27412c2e5c08b0b06822a8a413c45d104d3936021836508623934a3fc0e500f951f60df80f50e7551ee112868508e61c0aa3cc2b304f951de23183cc8a130be43548508a8eb165c0848598a5fb23844118221107d05260238289029222da713c1ef0ec61e2a709d2fd02de058c7184c7d98fa05bc0b18e2698fb51d463e4c7b98f605bc709547582ca332263dccaf02ca31eaa39c03d014951c60ad8152a8df496413d546d88d6151c96a546b88d64b52a34c1df09d613340a95467a4b240426fbc1bf1bed51961f49160a8c70d9c22a83c4a8c300f403d545f81920374259545b83c6167a9ffc02128b536660ef815698df36649ff8c6ea8bb025c04a8d2ea8b700d41d75459806e00d4171836ea16b06f485a814aa097025c14982832095515e77c82f31ea151563ce872ea4a704040e881fea2b303d48ac4eb59d6a494a9ecc12127b1514e0298140a8a304040ff544f88d20dc41e747a38f460f14009801920a146161ec9184a89b0dac977544b88be198aa24c4c30e1d511e20c85509e5315a42a645678ace3ca42a5510780c6441c1155445889a123aa21c06304555106359854d0aa20de4977543f84da18faa1ec46b084150ee7e384e8a873087c84d543780c6357a906c43d24193ebe22b845108be3eba87bc0f721ed437603390dca7fb00fc08980ed03324ff403d5435813e0abc070543387d245aaa18c11303760662a17c27f04f6084c31d542d8b0a07046cb473f807e1cfa1b1c36307aa50ae26d838e9b8718dc6e14d9982d2058c6cc54298b5e18f2a13c4830b1d5096333863c9c27058c70954239dfe0bcc7ab52cf865a4b3aa10c0ef00f921b6805886ca83f0cc41ac541d82221314283541b9eb6175c7a84aef88ba080c577541987fe18eaa0bc63708454796110921691a703b40f5909500f5226644c88d30d82226437088d2a29332c42eb8cce9133188c44c50ab840642ac3404d9d853236726c0c1c51b011a0e0f08682916f03a445b4c9381ce324a63ac11918e93f2e36a8fcaa21f058488740c38382030a83ac06920e9421614d914895df175c842801c95af0f84021807a95831dcc38f8079000e08da552c055205526de056840e8dc71b8c56b484f8da21bfc15c8dd68dc72a943718ac109462bdc23a8fc5136d1b8e42786990dc52ad6029808e909f213c23a8af71257191434846e3909e187c371484f8dc6188c495815b20be15bc0ab91e50856213c55a851d15de174455a84b3079a0efc0828ec519d6058c7204aef8c1a2bbaa09c7930cc51b8e57c86c10dc624aa8f2c92b0ada119c24d86ff20be2ad435d8af90a3a1b7a495d1e51256447ca0954158dae19fc3805413863a2be28f2cfef28252b5e427859e90a315bc2cd484f90a2213c8f28ad70dfe1c0c0e982b9282a427e084909ea82b165c56bcad72827447c57c4ad783f224ac2b48ad7098215543118ab50c1a14748178aeea3cb1b4480d8af88cdf19bc8f244118822152aa08c5690b35503e6ea8cd502be38c2a06c05d00c206daa05c0cb019a1a1aa04c63d119217ea875cf371dbe35cc8758efea80f026c0508446a80b0274050855086070c0c35c5403829a0c42a00c0f901614fa69f48b5ca7ff05a40ae8c7ca7fb1d4c38d53fb83f206dc90f81848beb17d435c53f98aaa16629fbc335123d4fd60f08350a7e713242669040a7e3032c70e53ef85c241029e4d3c917114fb60e981b6a7d704ec0fc8599036e09c427553e98a1e) (ReplayFast.packedGroup 6 0x1ae42da85ef84fa341410383210bde09dc3148d110fae00d4013802d001e112c229845d0846344c6878ebd22b517be04a85f5021e1dfc847906d0e66066c22e84590a6a343c8078d10849753440928123006609241258d0f04a717c42fc86b8849704940918033049217bc68c812119fa17d4843825318aa53cc12581c71a2e1194689825127c54176a72840c849717bc1298c551a321174036809520ba092a843d503005a009c00780e101c604940918033049217bc68c845d00da048467e80950bea4174843824b849641ba843c02d004e003c07081c70376345c67f923d249e4f8a82ec00f02b6055a2fac2910bea3464019905d210e179c1245087a0ba53fc6838297299917de01a85f68beb540482e45ef8bde17d282ecd030542342c14d8d05006640427f2c6ff0d5a18ea560c15b001e49048438d088fd3072c0e381c119f633f467f8121001e02240a9468183823f92131c45308ba11646898d0f1a2202843e9423381da07760b7807a801f543400786811a260f9468a400f8d02344c189800f08a2345c0ee87e918a9077668a93971a061a04689800f08a2345c0f08d0b03be33ec17981d519fe076c91683130b12059413190b4801f003c68581dd03c24172007c6811a260c4c119800f18aa46ec5608cff272e340c03581b905421cdc3b1910319f6077c68b858704c6542c0f85513804a023a131c35704c5542ea858d14a2074e5c68186811a260c4c8dd81b90542440a8ddc09519fa075c0ed905d99f61f7e68b84f71a29003e5608cff0d02344c18993971a06417404a8003001e33f40eb81d919f6342c0b187df237541765608cff0d02344c1898233272e340c0dc87e921da345c15082950b0e342ca8c80810e3e1d8c1ac81f095831a04689831304664e5c68181b91666073c0e98c5519fa342c04a82a121d90c4e078950c846717445608d0f046631541f98ac11a1e03741e64233aa264e5c68182a10466342ca8c905d0625544e2e88ac11a1e0374a89914b1a19544e0219514aa1301ec00483c49583537467d81df29b11a06a8693971a0601ac0dc86811a16074c0ee81d903c2546467f8cfb19fa345c07680952a12544c6878ac11a1209948b08d071a1a0a54021906e9583117c22b8d1915823442a89c6811a16078468b81dd0a0233eaa84c3ef0a02343a340c68129e12b061b885028d0354243408cfb03a233fc07681df1a2e06e41ab8ac103e2161468a4ac1aa121a0467d81d119fe03b40eb8cfd012a077c68b93971a060a8403581b90eba1d8c3e38ac108b61744a898d0eaa1f1a446434681aa124e5c68182f305421a04a878cff01da23948d1951a9b3f097468046818e9e41549cb8d0305e606e46cf868101de546e680825d1a0d417682e8080aa33074c0ee8cff02c633eaa8ad509272e340c03581b920de025467e81d703b25452a8bd25904f91fa69cb8d030372077c0f081d519f61fa46855515a1d2342a3f4c7e919fd544e22b944f1a214c5e21d9316aa2303bca86550f83a2073c67d904d19f90c4e0e981dd03b233fc1898cfaa99b5334685550d96663152a85c1d119fe34240b7826918a9542668a924102de074467f550784aa340aa82c37309dd540e1298c54a9e703bca795501853253ca189c31319f953fe1278d08a9fb03c486e43778c7a0dda2fbc5f729f711c41e754f983ba0562125c041049553de0839108a9eb11341b28408a9e70944683425384a63422a78cd0729df099468454ed8642066a161c45905854ed609193b4a9d73444a278d0e9fcb11447f254e987a2038c689923d020a33fc62a8d1502de0202a73c68f0591092e684824b1a015396313827ca76301bc08180e0961706fc14b87c68183025c14e8734810b0214585808982f23422042c177010a0304689408582f601c4227844d08a6343c6888d1901420dc4a278fc101121b6c2fb808527612c2e0c783051616340a8dec44f089a114c6878d111a32416e2f2944e961731540ad82ef016e112c68a818f060e0bf41808d0b0182344c22783e51a1e020499187190ba2416a060c14d029e030408291bc8183053c038815b05de34545858c55031e0c1418382fd1a060304687837529030fbc8ad505ba0ce5202060c0b70182112c1ee845508ba344468c80a101c20acc6828207046a416c04054e386e23f6a044c44b0142113c22884531a1e345c68c8371078e02248c454e19a120c14681522986de48a2a6fc12102a5537627d8d14a9b711cca6ccd1709ea3452a6bc0f100f9098e68382631a1153561ec8d14a9a70a0c16454d1860a3422a67c46b06ed533617f8d08803301ac39d90510f5e006420647d7812e1f5aa65d21d19f9236e11d907720ce000c46d54c98bae11743d08771078a531e00c801ca98b03dc15183db104d1f2e14187caa35f0a548288865040e340462b8d048023000c00891aea1d333ec92090e8a9871bac2be54c199ce34229f1cd07053203dc1ed88272793340c9cbc2551a1145760ee90d782ae3e7e6848e2782f631546fec3dd1a29339e0dc8ce722ba33fa673c1bb243e33f259bc01d1a1d2cce1348d08961705ec68442c7858e0d5c0df8e268bc703dc229868f21ae12422efc5e30bbd2c261f5850295db2bb467383db1f3d2bb61e983d719e52a466fe8b7693a72c2c59b832f15e9271e5768b79065e2cca4dfc9bf1542))))) (q (q (q (ReplayFast.packedGroup 6 0x341419082a91a06081c17880df0bea043c01a908f0ea609dc0cd86270c520abe29a84291a2109161578d0f0956340c00c80df006a09141e742af8956340c5998c5500ce048467e8019056a342c1578d052a22043c22e8db489fb02041e883c6895700d4255845308ba344ca408d0e89575444a8682f100d6048467e80950bea1cd400c80df006a003c2558d0f0bae532483b82ef21ad12ae1e783c70ba20f4487642f18032037c065812119fa049409185f5006a009c01680b5038e071468b8d0b23122ccc15a8d1918aa340c1788d0f02f737f44134019824a048c01a817b0032343c178c5e1079d092e68885d1289d00661788d19005a009c007817b01c2038c00c8d0b0496340c0908cfd0bea175c22e84ab19fe06ec2ec44ab81c62ccc91e94d5104e3152178c02d004e003c0bd80e101c60064685824b1a0601ac0908cfd012a049409185f5006a13f42f886270d1634442f782f10bf21ae431a83551a0a0bbc10390690ede1dc484787a90e6a09dc0c984aa85e3003c00c82f11a1517be0078123024a006468585f10d1634442e885ed0bde343a345c63305e21ae22f8c4fd02f6006468581250246177c9e645ef805a009c007817b01c2038c00c8d0b0496340c0908cfd0bea11542ec81bb19fe2ccc91e94d50e1631522ecc09520ee1e8c177915c89fb00b4013800f02f6038407180191a16092c681806b024233f404a8125024617d401a80330df21bf435c8d17038e0c8c68884570a6e1ce439d90550f5e12ac13e8d05228641a2255c6270b6a3af2191c6330f150bd61808d0885e31be4185835482f7092c68182f102f6341422580191a16048467e800f05ea343c2378d17038e451217ac4ab1a26092c68182f102f63414103844b00d6048467e80950bea043c17a8d1908e611b468b8d11038e1cdc828906d0baa1764692832309f90bd6103844b024233f42fa801d0bae1ddc3eb87a5038e0bd468b836708d63442255c2f102f6341422580cd0032342c1258d03024233f42fa802d08c61db42328d0f1a32345c2eb81c70fad0bc65998c5501de53c20bdc0191a1605ec684830119cd05ee225824b1a0601ac0908cfd012a17d439c87350e7641543d087af02f63464178846908c2343c68985d7298e0bd622594d507890bc60908cfd012a17d4225824b1a0601ac39d87af02f60064685803304fa344468c844b012a17d4035873b0f5e1cd438e87a10e721e5c31391f305e214dc68b846f08ca343c68985d706ce19741e2848108110bc6225803500421034205836706ca10ac6878d0d075e0f441f68c55158202020bdc44b006611c4239846d1a1e345c688853706ce417200cc24b1a0601ac0908cfd012a17d40878033038a05ec2f785f120da0064225847108e611b439d8d0f1a2e34443d785371a4a0d9c19084ab081900662f8906d02f617bc0908cfd038a092c6818095024a048c2fa8033001e0bc42e885ed1a1e14e4682827d05ea189c31b8d171a22116c29b80188a7307142fa810f006a081c19087d70fe6066c22a876f0a6a344484784290c4e09da17ac27d0c6a18dc35c8551210d0bc60168027001e03842f8906d02f617bc0908cfd038a092c68181250246043c01a80330bf222c41788d110efe09f47fc8d050a6a53b2178c03502f622c4a7d8d0f0bde048467e80950bea07141258d0300d6048c092802d004e003c07085f90e761ebc2f8879120da043c01983670ef609f43458d050dd61bdc1908d810d72066c17a82f10b4214e23bdc06b001e189c2068535210e1ae431a877aa10f1bdc2bf48b182f617bc0908cfd012a17d40e2824b1a0601ac01a8123024a00b4013800f01c217e439d87af0be241b408780331a2e22c468885371a4a0c84682827d0c4e3af620683670ee522c667e877f0f171534214477f80d6189c31b877b8ef634122fcc5f91a2e116c3b9d4fb1a1d17e600794fb1a1e113c68985f908aa34422fcc77f094e12b497786670af917c60bd85ef024233f40e2824b1a0601ac04a8125024617d439b85f1089e11346878d110bda513a2f8c035024604940bd871f024233f40e280950bea092c681806b0bde1cdc0168027001e112c07085f91a2e1e2c3b980331a2648f487e8cff1a0e0d5c166868d0be2343c22a8d110efe17443f98d050c6e09f23bfc6850d1218cc37b86b88bf3114422d8d0f0be317b4a7492d88bdf009c016800f01c60c4c07084671a2505ee013802d001e05ec071831301c2344c231846529b2343a255c62704fa34120bdcd190956048467e80950bea07141258d0300d617c439d87af0e721e5c01a817b1a2e17bc2eb8d0f289e0f2ca408d1107d6344c29b857b1a1917be37685f52896189c2f7417b8be200d48bc8d0f1a12092c68185d700d6048467e80950bea071439a871d0f4217e46cc815b02f6389ca848c548bf3092c68185d7024233f404a85f5038a22c22f8c45d08b253aa255cd190496340c0358121006a009c016800f0ba217c436b86db02ae17bc2fc844b08be114c22e8d171a26343c2be84ab22b517e631385d11a3233f40e280950bea1ce439b879720da1d8c33186ed1a2e52340ad81c5021e009c016800f01c215fc2be85350b0207f40cd8cff066a07c22f7c12119fa07141258d0300d617d401985ee8be3174468c812119fa07141258d0300d6049409185f50066) (ReplayFast.packedGroup 6 0x17640bd8d0f0bda094c6888d1902f6343c231800f00ea176409385eb245e341431493971a06081c01394f1052a00643f9876f0eee423c3d4879304ee197434684b30856102c29a81930289049e1298d11013205ec6878463004e01d4a7893971a060a54a88800f0bde1f5c15781268bdf05ec68785d90bdb1744a3b42af804e53c49cb8d03052a2ccc62a951100ce0064007905120ee001c17782f320de0abc67d45eb9a16118c00781cd037e345c67f91771fda165481f857c8bb305ec1f78d0e84a705ec29c8d0e804f094c0138d1289fb0fbc1da425389fa345ca7893971a060a54a888b3318aa094c1228d0b02f6343c03a8453089a346468880a12311009e0bd8d0f004e346422c8d110a730fbc7e0402789fa345ca7893971a060a54a888b3318aa094c1228d0b02f6343c03a8027231113f6a7893971a060a54a888b3318aa094c1228d0b02f6343c03a800f08a2117c22b8d131a32344415c90788957179492542538032003c0a9808502b108de2eb825282f708dc689817b04a704a468c417b96663154a7893971a060a54a88817a846f0edca7893971a060a545998c552a22003ca62825307b6113c68c870b0ba208dc682809f056603840388cfb09fa12ac04c87d91b9a3442255c0670f8e1cd486e87190ee2001c0408147046908de9cb8d0316663154a788295089e54441ed870b0ba2531468c83b704a6081c2558d0b057208dc27e8cfb233e02740508cfd1a22071c1b38d170dfa4f340cd86270efa1eac13b8193081913f60e181bd19fa069c67f4237a72e340c1038097089e2ccc62a83db29e20a54a8880670032003c3e387350e321dc4040823502b6051c11b44aba72e340c1038097089e2ccc62a83db29e20a54a8880670032003c25587c70e6a1c643b88081046a056c179823689572ccc62a83db29e24e5c68182952a22006400781c919f612ac11a90670e3251c404044ab839233ec17794c086870a4ca694313887612ca178c3db29ad0b3623a83e11bce44f41b294d70c8e1c643d38408855f056c0a842a985321cd2131c44f07a644da129cd0f1a06536c68c94c52a19066e14a95110032003c38e87710102066c0ad924105de0542122ccfb039243a211ec5af0b9d08de0a98cfa82533424a8394ef1a0e34240948cff2a22191423a800f052a09a412f8c551a0234540b791a321a20bbc390878d046e543c1a58d0a846f191415c950f1a1502de0df80b68253345408495110d32119c11e81291a0a1c6484b82451a060adc11b4129966631542338019001e094c094808084a70f8c1ee8d0d1a1e17948a542458032003c833906905de448467d82f31a160ae4842423d8212119c007809f0566427c884807519f653746874237801e01cc2f39435049a1a146828d010c4e488a0f8c369161105168208cfc8253056c0a99240816f0d5c0f84027803200bc00f80310142344422a8d0f0bca0fbc96d4019804e343c00c94dd19f5009e05b80270bd6340a013cb3318aa02dc2e8802705de006467d803505e604a468580b50396070c0a28d1719fa11bc90e8d050fe6419c38c84fc825300b400c8cfb004e0bcc68585f5016e1744094823705de003c11e8d070fa6344c18987d71a0a487467e809520a2080c62b8d00847b17d4a888129016e17443eb8d05003233ec01382f31a160bbc8d78095299508de15582b11a0e3414a8887d6825304a48de8d12825300d42258dea824f342c9178d04816f00d41e78019016e33ea013c01919f6009c05bc46f0fbd009e01a83c700320f4409390030e3e2ccc62a80b71a06009c68392412a220202013c00f004e0aa41318236816f2ccc62a812720061c7c3a7905507a217d40cd81291a0e02dc013412987a217d4094807c83375084094c0070469049e1e8801919f60914685823d016a02fc0e581c31a2e33f409381290336340c12983ef1a25094e0138d070bea00d400783cf0ba217b411d8d190eee1a3c3dd8793092619842c094c283370ad40cd423d803233ec087823c848b006467d810f039208f60a58b33248231520bcc01120ed009e00c8cfb00d217d401a802705520aac1538d031a1634140e4809702f21cd41898deb1a25009e00c8cfb0bea043c01a8027005a003c07093b101c6041c62a8cff02c606f40a5907520060254001871f19fa01ec093812907a240020cdc02d004e003c070801919f600d40e581bd0386345c67f8cfd2386049c0cd42378bee34620cdc253079d05e63b8913f0479006601a82451a3208dc3b98019048a34641568d07056e340c035812119fa0ae468582b31a0a0c84103951105e202542fa810f1a1209a462a82af02b6389c0bc808119fe1c6438f872106ae425c3c791130f8e1d8c3c682cd068607c413b819b08aa350a157c019048a346415b8d03055e0acc682906905de003c0ab42af8032091468c82b71a0601ac0908cfd0572342c1598d050642081c1568d072a220bc406f80950bea043c01a876f0ee2423c3a9873504ee066c22a8627055d08de00c82451a320adc68182b31a0a081c1568d072a220ae468580df024233f409281230bea17442f68d0f0a721dd411b42458032091468382a70552341468184ab0ede17642e887f28bb312ac3b78019048a341c1548d03054e34141038b370032037c01a83ce8957048467e8019048a341c1558d0b054e)) (q (ReplayFast.packedGroup 6 0xf1400482f107f233520f2c203003a419c38c804705e2335467e82671e6d004e101801d0eee1e942eb82631ec6085c11680131eea10fc53e940104d5004e101801d0eee1e942eb82631ec6017400987710f121eec3b782a308ba01b41b390df0f9e335479b80f925be03dc6ce85e315da41440f28eb28027080c00e87770f4a175c0498099002620cc6b98f7515de180c30483d129423ddc1318f6319c701741b5843f075d2bb680281771baa38c402581110e1929f62eb92e520ce1c643e7800905e229f23e7c5d725ca1ddc3d287cf14fb099c66a431388c20c4a537c2b30c6e4742524c0e920f602923f1c6af0fc50bd617a8aed07ba0f641ea8ce485eb0bd452483e307be33a2524cf9907ca338a17ac2f51f35198635686b50cc1164609f81390b210e7624e839d088528d61b4906a934b162c821853a92570afc3298692922f24ac3118a49122e29bc51a861f14fa121c7e289a49a0b0cbc68a4a81890e1dea53fc4870d224b4c2c54a778ae2469a531cfeb08ca03242be492b922e29bc70b8a7e922f345c524911f14fe24ac2aa8d05150215a453184c11a3229dc68d89170a3a40ba68dc31d1fdd346688f860d14fd341688f8a7f0c1a24ac2aa8d0514fa4c1c53b4d17a23e188c53f4d1585ba408a689c1531f960562688cd0f1f96054c08c812509d5343e963918109d5343612182470d09342619a8f22925724ac5408d090d7a29fa684c60d23b224ac53b8d0514fa4884540492b946a165c23a8d051a1224aa685c46703ed34268528598925729f449587049a0f0d1c3d64d059a0a187c3728a7e9a0b187c53f851b2125340e2d185da85eb0bd47d24d01a8ea12cc2cb4c47988e312432b8c4e988f19243278c4699ff3134629864718a133f63b78727222133ee320863b19cf0acc3444c998a36147c288895492d34c6c98c8b990a3a25a263fc09721311db63b68d1b1a3931c608381fe86eb0b8c1ba4c55a57226bc9ad89a0969f3a7470a816319612cde77683211de92cce0a38e289613168c9444ac1865a1c1a498c50d12612486322868f124124c628a89d70c46145c4f74921a53a1c1a46dc049071e515405348b18b421a84941863c904f08dc35994468fe7478418e928c8fd30cd485347dfa7e606da3ecd39b21d51f5e0b1816518d11f4e0de81ec8f571bf40f087a385720d423d0c16b22b11e460b5914c8eff05a49fe477b8a2a329a3bac6d70ada19f437f402788b2009a3b9c0611da20ec23b6c0a31a3638341448e1a8e9f0dd41e3473f856a463239dc101255d1c8636b87028e1744e438146f9865e0d045a7469b87c650b484a82328d17044c39f466b84de4992330c375079517e69ca8afe8bef4f3c61843b9806e09ec14082b3077117d620c91948be3120c34845ef8cce1c022f6c66b230517ae1d284ee8bb31a44829842d25690ade0508073056e3ed217ec2fd130e14344b8440b83b64cba183c1db20810c16a0783051b3605b463f430582ce058463842fd8a2e14444b442f595da0f8467542cd81260a4c1429048855f1c9438c87850f9a51fc24082c88553384c64c42778c8e1a42127c6452851092e3a08134848b14447a6423b83c215f211bc4190c8108d622881cd0f8d07de15c9250833703cc154417b924224c419d8341126505e608882f3215505160ec93ec824f0ab434d82d2811310f490380251f59021607a91a0804f0d9491b4019844a1a2423686408023104c8e0400f887e4972003d3c91a12001c14a82651a0d001e9e4800f004e340410180070196006400891470e3100460138d01166631540208011000e038c9208078804f097c68440198022342c00380e3166631549cb82451a05004600c800f02b2538401380111a1e00640078153000e2ccc042823703ee0432042c0271a0e0a545998c550022343c00c800f02b2054c042800701c63e7c38540278032003c0ac802705ea342a013c0070032003c0ac815302b60bbc0718b3318aa009c68182a12346367a013c019001e53440ac40118032003c0ac8153010a056c177800701c603345998c550022344c91e810b19fe063c683830506020c1c17e8d031a164c8c14a81bf0ba2236a008cd150032003c0ac8153010a0bbc00380e3019a2ccc62a83e50022341c0838cff031e093c180830705fa340c6859323054206fc2e8817880232ccc23a8019001e054c00382bb01120432003c17b1a1e0044003846f0fd2345a003cb3318aa001c920817b1a1e53c49cb8d030022001c67d81c91a16003c0e18cfd013a01d40e58d17231234640938d130d1e48bc68282952a220514390878d29a6342412f8d00800f049c689802702f6343c03a94f1272e340c14a8b3318aa0064007815902a60bbc0ad81450e32419c83482350476341400385d1013e513c8a580e11a22343415982cd1a3105160938d1302f6343c5998c5529e2544409480811a1a0f448a94011824e344c013817b1a1e53c49cb8d03052a2ccc62a9511028a343402183e121ba004404c824a828b009c0bd8d0f29e24e5c681829516663154a88806706d2051439a80991a22066c2e8801104a70f447e0419b82f6343c04c8d1108d2452a0a2c17b1a1e05141e38145004e05ec68794f1272e340ca8884691a2202641e585d1055e46bc685414596663154a7893971a060f440cd412980860f84a6b41278252) (q (ReplayFast.packedGroup 6 0x3e56158942f1f2a519a473d19511ce5092884c3ff0a7544162888bc2832b18345ce41938326065483148df8aaa237a87ed011206700cc9954f958d5e4f4486891969eff471c987853a9d3f52642da867311923a7a321c5b50ce6190a7a0c4bd25d93c261d492c509dd3aa69ee80fd05a5271e4e38e398da21ba418e89689c232e8c9b18bc2938f15a466286af23e2271a6fdc201245536f63688cc4998f001488e4cc5800a15a493b8d0b11db15a437f48e78b7650f2127c26d049d237e33992bc917b15a42cc48ab8a222c3a453c6d70e421bfc1968645064a1a9c316489f872a13a244ed3b502a521de2d38e1090570fd427848219eda3bfc2eb8f7e90170dec95347f98ab63df203acc971c02059c754407398b635340b3876c80e314d40cc406f813202546fd4005800a01bc039889f223e01c2039c06f0c46183c88f88e680e3183430788a680df00ac03a807300e2202c3fc862104ca23b403788209017188c038c071000a227441592170442202a038c02b0c361864784406f90ee01c403782c118fa2052451c32f27ca3f0a450d207036d01d6039831700e92266323891680eb01cc002807511320c7445348578c8a471a41dcf951c7101d642b807500e60c74038806f030e04b493f927d1075215e03a807302fe215c8fd84f106f601cc18e860f24fe239c95388de90af215c03a8073063a49fc45e4899a4fe01d2436c2d71b79215e03a8857113201cc18e84bd0d9e385c41d82d70c1e239c30d921911bd215e0fc806f00e2061c0968073063a12f493e91f5107501d603a911f10ad01d618e807380e601d4436911f0ff121b688f807321fa20ec096886c912307040f6407580e201bc03a82a89093508c718407580e201bc0d8830480e721dc03a807100e60014186832d00de1864311860d113a227c90b8217206609aa03ac61f1092188c43b8891000a228c752807500e619143278649113e3d0445048919fde188c45548498c462122445ccc5198e332243bc8771116188c448488b90ee00ac44551039f2a38da445c60f111543f60378071031543de28d89daa1db2efc92d89dca1d718ec32082b328dd37361588dcc942f0b7416c8a16a1d34e4c27383c48f9b10bc3e64ddb813a376a6b2d0e91ae203dc6b250e981d203ac79a4425884a4eaa1aac6ff06a9437e1b483ed019a0f1a86bcb410a1e2d7269bc093013234da868c54308d64f4262fc11118bd42d63248be4a1631134217848d216202a279cc38908710bf679d84fb1e71035e06b82fc9f2b3e5428084f71f153e567c684fb1f2942ae8528e02a11701b422e908aa14b38a41ab8e20a13f13d471644d189a2133c01c50998e0215fa849c4530d1e124a62fc1c918bd3f262cf81d50b2d19de33b8cfa9a171c0c2cc8d0b0b2d394636a86e89bef3f24616850d180d37ce6f981c3037a07247284df39be606ec0e28e049be737dc6f950878a224e0a842c46d282d200e04f88029a330254882473b8192037425b452789724b848f84523a75624c4212c5270a46276a1d9c057076504ae1f98fc081a7040403781910e76034c84280a103ee04ac15ac54d0d6618f2095c1910e7601bc08080d3210a028420f8543210e1ad435685bd0b6a01bc0e98191056a15a4a288d19036204ac0418038856b09a40e9806f0202038415a81f703c60cb4849859503f24c8c0d884eb0dd20984004835b0849424e0e9857ca10f064403781010e76421406980a103ee18f2181d3a9060542160e9854f0aa21acc32182b90dfa0d42069c0d3083a153c2a891890d66190a39dc10100de027c39d841d0a9e15448c486b30c7541ee0e88158a0ef00fc076816900f141be04b82930e6941ae08584b6a0d33ae45dc851912bd00267bf8edf1eee3db40048efe926324c44f54cff988e33fa71ac4f509ee38d2833c3870b85417610b909aa0a315544225035899237c4275502b88324702813d00b025a13c2800c34728293ed63a785fa9f5b523c35991f69f3f14542608557205d3dd632293129d7b14548174e27890e09da297ce270a5e4c4452a4e27921e244c29089108a5f14bc2928a3e96372d7c58d4e1b87fe384e33991c09c1b079c81392cf0b1937f623684209beb074c3854c6b82ca31aa1a7c463069d37c6096900a945709b4a4d46778cee4702508c33b066a284250eca1d1455323619791548fa3399c7278e5b1bea1f446464deb85420a7477649c78ace34024dfc9bf138d379e19a90a09b9b1ac435b95169b87048ca7c45058982157c2824db58d8e1b3c57f413da79e307a09bc137027a00e2178c1bb05e1342e0848d0a9b3f079c9e3477f83761dfa34dc0430d35367607a94bc810303bc0404d9b83aa46726c0c45321ed350e21694f48e7701bc39d41278216049a692c0e528c1347601e947e9a3305dc9294d1788c2483268ac46d1b851d26375874899d3024ca2e41a183ae0682552c06f15493396088910e993340d49ce4ba788a64d42577c6d31be12bb60b093d494fb32649be47fd8a1a4c622dcc2df0b711f3e1b495048f4b2ec42ad8ba68eef3f048b084448bc718ec32084710ff90fa61f491568817151c20543c580be40aa178c0e703d908b622b842d0b0e15ec9b490cc830306049de41e5850a51ca009c06903921ce2004c203003a419c38c87770f4a175c22e82631ec607946b9801307a2) (ReplayFast.packedGroup 6 0x179e28b8a428b23015c081808e878b0b8c3a741458e4225741e28145175a16443d68195175615bc09c81530ada18942f394150ce60c3418a887504fe0994134825f0d6e13a42cf837b225620b46a6876d18b621e40b3890e8b2306545d5831f0e4225741e281450ade04e40a9813f0ada2eb43128fe3282a1644380887501c2179c339827f13c21adc2128215042e098415492b112bd27863398569032a177c1718ff925420ebc274495da23e22a21e2c1450ada0f1437e86fb0e42065409f8625048e16444068b8f0bf60da427443c5828a1bf437d81950e4204fc2b7856d17560c7c39f834b01960aac04781390c4a1644406826b0d720b8c1e2487984423fdc84d8b16905b4ad44f04721905a05145d68625282a1c840ca856f0ada21d407088790fbe03fc122487989d60652416c1450ada21e43128247105921e60a2856d0e7e20b637e86fb032a1894275880d8d661adc7da4721915220b4772880c828b05143908624828b37241968879028a1b64452cba10dfd05160ca8bab063e45045d98cbd01b603740e98145173a4b7c23a8da9128a25747e288f890f321e4452924510192ece7f1870a975b06545d58bc31f9a25625d5d3eb23c204ec0fc84f10b3e166402e844104e22282002c00521d1200e0028802975300146ed44d1800a13425d0c0051a150f1600283c4826f001409b4303800a0c0a2f1c0050bc516460028590973f00148324b9d800a4b022f6c0050bd92e6e0029078973300149144b91800a50da0fbc00503ed2e3e00293a48b6700142d94b45800a50ea337c0050cdd2d0e0028d5e967f00149d14aaf800a4d82556c005275128fe00292ae93c7001487749db800a493a4ebc005245d27560028c9e938f00148e44875800a478a3fec00521f51b0e00291888acf00148c540e1800a038201cc005007110960028fc685cb097434f4245800a4dca0cac5670c3e159c0ca824505ca1b0c3fe42e5832a0b9412285670d8610922fac667083217d4989942f0d5a209e15885ee8ffb2e6470b8ba28dbf3f042fd46a98cce42cc37f86af0d5a1b642a6921d2849163600286d90e060d248f345678b1a2e6c2b3819513ae1aa45cf8ff7147d1aa64eb84191c262e748f28a3e8b1b278c36f85670d520b940ca87fd21da1aa436f8fef10ea1554413832d204219148e3869313b60d5c286858c90eb375c1968827a48a276c1ad81e7063a23e23fecb4717662774160930108ea2774286901306f612e42248bbf014609bc14646a98dbe36f40ca45f184de18b22b3c195104e17c45d08b910ace4d1c5db45f18dbe06542f885550ad21aa45c58b991c724a3a354c1950be215a441386a9167e4d1c5a246a98dbe209c0ca85f10ad215543548d1b0ff91aa67a68b8d0b1a27541968357266d17c636f819520be19142b386a9171617c45cc46a9904e065436f856720be19146eb832d0d52271c3488875090616241ad8b3e90eb4d3c95a8bb48d53065417286df104e159c6eb832d155a2cfc43a8b450712466c947934509ba13943e480f303821aa4955845720960c92556c6df104e375c19689d5a48a3d344ea48278dbe06545cd8bc1171e209c2aa8569176614349474827971e2f0482f86450ace17c45d946df85ca065436f8245155a2f2c5d18b4d16862ee4413855524f6162c809847506f6112425c80a3179252bc4f2482797522ae436c86ff0e0619141968a4d22c642841368191104e153c5578bc897530b746468fc3032209b42a688270976439c5e44b4396861aec6624b43800a15a45a688a916862ae436c88ed0e060cb415c834926c23aeca084b4385ba32347e1819104da3ca441384bb17922d062d286aa955b2ab49524ac18c8a2b02556c19523ba2ab2557c3ff20a5159e2b48566848b06541228ba3155e4a922b3ccc51a021abc2b34aaf97462ab693f88ab155d091636f8245254a2e4c9a38bb8848b065436f8245032a38449538bc70dae3312122c8ab24fe09145564b0f9766385c5e148ab8db2331236fc6df17350b9658988ab161e06546de8b111442183458a84bd2436485c36582e524311b0e2b48ea6832b1b0c30f8194942b341450a4a4583f2167a212ca451b7e109493c8dd91765291652291d5149a292e93c89e4948b47545e1427d84fa51e415887009483167c0fc8a7c93b316d4a0448df81aa0dec4d241958d86237c5cd8a3f13ae088490b819491bf1b0c46f8a4517522eb45a18a4113b208848e38ff70c8a2d045d54a45948a278e5e089e32676292a522c4bf148a3dfc876c9c9267628b27bfd339097e268416c860d25da277a522cb4713ba29147bf91c705b20ffc3229021065a43b4a1f916293830cbc92248df962628844e0860d0442237a81bc3191fdd237e90b8b148d871b0c46f4b419f76171413685a10c79237e88f8ba28d871b0c36f911f17922ef493346df978644148ea46c38d862ebc3608b970dbd1b0e25f88df11561b0c36c903723ba2f1c2da8e130ce618f41ff826d0a761554383832d16820c9281bc8ab097e00ac5a092ec977b293411089e496830b6452646c3897e2ef481b910f169a1b0c5a086dea21f3f0c136927f29322f1a81bcab31c2619cc1ff853b0aaa4af25dec4bf0b462ef416e9124977b40dc55c48ab963222ac8ea48df9752443c5de8e1307fe12fc46f853aa21f2f0c35f91050dbd)))) (q (q (ReplayFast.packedGroup 6 0x18fc2dd84209b4f15cc9e0441b883619e431d4c97a31a1bfa637cc6f1b4e325c0af8e0091ab1084a3588d49dd723e43374eb99dd64fd42a64e3987f213a2702c47319f5326e32791c68c8738e422145fb8dae19cc2da92bd2612326c2b785fb0696183c7e082b10c85326e4649498965f3ae48ea49d98dae19cc4ec91c091cf199c47349d9a9522762583cb2f29662c1a640cc9b02de05946404c9b9936059c702508782162c0a298d0870a6142d685a8be08dbf16d436f5139a38e26ea406c0df101944de4cd924512a141664c8838712e1206e40d8c689fff17b474d4e19876a44e401b8e189e1f015c04745bd83a2343a068c5bd01a12c0e9ee82d2869f0d3c1e64a99831a3892544ca8906820cec5814a8995120cd454c4f0b966209bc50240d1998e034404f8f0a9c7f0d3489e4bf981be3c3a592cc0320b22c8a20bcb251c7e2fe21dcc5bb0772105a597cb2f16e20cbc57246358196033434440d1844a331c31a80d11ffd38662dd9136980b0ab41694b25981238646024a9ba27e45045fa4a8b964a2a6c19a833b1515450e3208f110c7545061c1838717b544fe1c2838717a544167dc91049b2b447c6ca513d9b2a33fc7ad513987924b641da80df176944de9d6863aa24b036c06482d291ab19e438248b5916a22fc28688d4a23b15d488e4fff8b763c2c7ff8688882f105c3204cc58c8e3312890d2570a99447609e8f7c8bef0e24603413d8bee155c09e4d8b9c5e3d541798efc9037206c6c54f498b5e178a5c6c42d171914ae29589ef0a52241a6a3c0350761349e7239239191133266648f4907b63d123ebcd270fae351a887c0ad096d44165e58b9309062ee240dc3e507b6360a254c4a9103543de7e0924b23e541a687b8cb0930f41a475c89869eb315d47ac4cb79dfe059c70a4015802a409a65accb707aa32d287dd4fd21ba03946b8481b9eda206c66a50f79df20f6c77e4019803218f2835d11f12bd3d663d28f7c9e230acc13d4f0b8c7a18fc0508cc69dd332bc77483db1dcd32ee7668d4f050e3bb265cccbb19720f6465b4cbb87ba0f947854bbb977632ea783ccbb1e1a0f6c7884e339eb238cc1798f0097773c1c1eb8f0c9577118c83547a595761e942ab8bbaa1df00fc01e8006a1db11942cc49878a2a14744c350e99ef63dcc3148f1e895312a466983d9199d12a61ee84a8a1cf080c67e949ea16712bc17a5093a2ee492c82f5083a28236643815027a04e3d8a83cc619028941960a38ae2a0b309bc4f7502988fe2f8a813ccd507ae3db27e6c3870d4b137435285c29f6b023424e8fb49d4f183ca27440f8946103c7534fc7894a167a7dac3fd0c1e52727cac37b0871248619689209eff120c7e24ebb8b42173a75bcf770d3a3cda5e8c51717a13a6e5cf869e9c73513c1fe49a58aae26922d9c13f027216ca5d2c14517491f3e3e783ca9c6f0f2c1b984e89beb03dc8494db58d8236d2282c6c70a09079607281e486ef11ac1bb43238d660c8a6edc0f51be9370e07a8dda9b3704246cd4bc5828a2f1269bc0951a6d0c261848dc29c2f132c9ac4117822e5122157c0eb055d05e603581789bff1134a5b42cd81d20b32284c6cf0a11339601f8ce48d1705b43454b0b81e62c2a042c1c101090b1e07982c686f34fcc8f0432386f20c8a6fac44f2309376e0e0948a9bb31b2c43b4ac18aaa2b026e4c15f02f536f62758a7c9b5f0b0485b4d5f9bea1c0a6a6c155223613342754d0b8a2e144452a435588ca119c1aa4cc58c9230e265ec2d715251a1e233868693a70e6c22449bd937a274a5aac51121052c7e5aa832f163d07f60fe80e0993f017c01c4c95a3c241a263dc0db247d3156a1491750cf21082338c3470ce21eb21d4c39907512d7e266822689a313442a542278452089c01c45ad8196037c25a43a98b5a0ea45af414f829e0c323d1c1d90f452f1e1d485b2978333546ea81691d65129e253849901c123e636c834911f12efe32287ac87270e4c59f4bb5a85e18fa5d9c0c925e12eb626486b89743014c2774b5f884a2e3a5a4c34701c10e561b48502826f2d2427584e9072a04da5a4c4cb084a04dc1d284f0963715f40ed8550962f521c275430f955a0c3a3a7c4630e9d0196032828e87430e848f4467f85c2500a33ec67f0cfa0382587c15d20b12ace1ad81e315652c06251859e9577157c3d24ab3a692166254bc55f20511be65598a9715661be45804ab396360cbc5af8aba956338dc67081631d6d1b7e36f91c0950f49641404145828a187c54342eb89920baa543d11f178621e45264a4ba1362c62510c56f27ed239e2f786ff1f2a239a50ad47b0e01278688f8bc28fd71fac8e349af96322d341978ab892bb31ec4ae8e9b02ce37fa4aecc7b192925666d7904111f315bc38147f3955e0912390c5570b1d06562ab928e828b06540a287f30e411db6a2c83ae8e431c840a281950eda2c04516860d1692168c2e1837b204d1db60a2872125721db430684bb12b226bc47c8221240a485c55948f992ba23e24d7ca871c862c524acc9591441257668289ae92b32854487476d832a13a41bd84eb025a183462a8853254e291a390c14512b22d1c95c8b131a0a2ac22f3c6d11742417a0a2c1450eda1c842f3887994962c62390c1450e424752416c4191c251db60a28b0e8bcf29342f391d48e43179c772851721ed) (ReplayFast.packedGroup 6 0x4da42bd426388663f9c1314bd1819603241a54bc381d241ba5e0c44d085a43325dec42b28012e961f59370972b1e9c2bd4b51808601ec56b80ed1d412afe5ee8abf06762d42597c1d303aa375a57dd3910c6a38743444aed98ee347c57d8aed02d631e257dcd1f18d631b217ec2fd1c452ac66408ab0907738d441d415f9b8a330c0af8e1e9493330c79583d71e4d26269c890e4918705145e28ba5172922960108d468b23057c72044d18196463a170d0091fd50b366cd88a484fb0f341e580cd2a25090e18281d102a6008401a812509d60ec211ccb2f0075083e8138f588077090c01d86d9028a2d1410786730c1218344c38e83236a08e417087731da2514c813915b1c7508e677f81450db20bbc6ea823925be35cc13e80451e423c2c5928dad070e3cdc2c88f62847308e47b190271c7641642318e57178108e6a218bbc841f00ec36c8b450486083c7f789870c4a3bfc346806b235e3db411c92df277a014c802808f020635cc7bb8eb31e6e497c2278c7f04fa0b3479042398c4a19c4524420f80761b641218fef130e375418891af1eda13ac4c4403b84860bbc57d85d10db618345a289871dfe4474188820f05c213443b9814121724c7c7b1803b1dbe35cc54d842b0472514c66a4239847203946e5876e89a32c5c26884e8841f18344c3911d1baa480c46186090c1a261c88e86db168a3a0c5e1910f1ec6083c7908f0b164a0e1c91e4bc380ae510c7ef83b12252023c00483b92815230e3068987223a1b6c5a286091baa335401f860d1dfe0bbc741842b177a230ca218d7325520394053820f0e52436c7904bbd84d63b7c892899518e22f0257dc243177a04b472889870c4a4474188929317861dcc7b18a9b17a2409c0298afa97a329348058b1897870bbc58b8bd1061a3ae49d980db059e023c0ff93be89a32f44268902d06192ef67288987223a2f0c9498f6c8487447c9578bbd0c3e091c121824104ae29264c386d9235e3db40a2868d19aa09ec790902707b6510c75b8f771dbe0a0c149912b008229246b951afa2ee492c37f4bbd84ae4abc30f8987223a091c1208bbd25263db45e192391dbe265495883ab235d4ac6264913117a215440d182a89787480c6ea898993122ff25dec98725263db41d28bfd1312375491c87731dbe409c5de8bc2931348f41df8988a55f091c7288624a33f119c34449cd939a4c944fd4e83a052467a4cac995120d0c46357831098ff06f40dd8e3127b23a0a103c06b040d2e8604780c717410a6e2aa88a4840f081c14d8c7ea55752944cd52a58aae4baa94ec2610b9d4a4e8bb944f07960dcc2a5528da89e51dc9b88442a4cf0dec933527fa1c213c2933c2170479495e28692538aae237a928c4af1f49237e25f88de9f5b227c7d68b5f96be523a78bc2871e2d493e2d79312978f2f1c2d9524186d2089a253c4a708910e9e1cb83a7155930fe3278c3e85bf1adc16f8393962e0e4a91ed2b7149946d636d8b45048e227c8da842500720b8427542378826110a068c237288e067c06851dd8442524a188c6b30d6e0c425e8d3d923ba48f21d2c89f167e0e9409f84f085c30b8408c8bd0a36b008458b86b723691dde7e08777088d4416538850d14b12f565d28bd4a05344146169029179508de8f89313046e511c5d981db100548fe36c88e697bf0efc5ef523d8992448283fc22122e64d5c1764bd1848e41fa288c51117a148e602f822aa46f104c5da49b7895a26da917c2830649443e36f84b9255248a4887522d8692129a7ffc01f00620ec4a03414f8692053a5a2c03305be09048da439387262d12413c6af0d66209a6f0c1f303f606cc22280a108263ffa057c0af1bc13816702863a8943128481c522b81be104c9148bb4882315c420852298826119c2214afb811e041481c4827904e5092371c6e315f5483632291c0997b0b6465e492192421a428fdc3bf1f352d2647c86d923461bfc3d6856d169119ce36c8673048e183c36f4b8f8b6a2e3a8fac5351fc147a61369398a32718840a250d78b46464a7a4c08d020a12ca5d2c5bf174916eea558f48883716ec20d43778d660dda191c46d0645227e265889e832702540c9411780d2045a64acc9524f50abe01e82ae82f3012c0bc468181ea1a026ffc3651bfd3b661e890d68c0f181c4648ed8974b0e241c28ba49fa70b8c7e944d196861342858c0eb216143b6876859ea3cf4a4c99086452831203625e910a8b671acc2d984ee841f1b6c107827f1faa203454351e38afa17cc239869ea3bb077c33646f98df20efc4de507b831e41ec0c551d98512360a8e4c20319fa00728e1c3ff0c8a47ca8ded42923e609ec06f92d4a37703249814f938706404a28fc51f1f2546c61a48b48a35f2a6c7b146078cce1b5c30386dea34f18fc8d1c67b0cf203828d0c26f24b64a54316519f895e3dda8cec9ef0a1a27f28cbc50d17b13e767ce8bf491ff1b3c3658af28a3f145c28f88fea317199c8ca863b0d5a209a8c4c0cb096d3a6e3339269094e3a6a413d141104e325a8c2c51916dd460e15c8eb89c231d243794bfd97fa0efc5d14a9b95363842548ca911889325e3338c970bdd45d65fa921b184917de2fb8be29e173c2c61e516198aa0dac8ba515da36240828a3c32f1389451650592b5140945067ea904f0e0144fe1a58a14a27b074c3814e018c7a)) (q (ReplayFast.packedGroup 6 0x437c65840818bbe03e407d8cb11d3a020483b815b169e45c46db4d2782523bda0eec5df000a3bf4071848d085e10b46a78ef701fa3bbc14c81dc960b001477e8f010bbe00346a780f901fa03ec6588eef160a37d42048f031df607c45e08ef6960b32c40338e9d000a3bf422885df01c61ec45828d1902b62d3c9ec8e5e960b019c3da87b10e3a0214001807a8813177c0028efd1bea416c781400d9e02003470a807d89ee3bfa006c0051dfa3c0422885df01c6033406580c5001a3a7408094f719623bbc01e807d1b761c8c21987bb1dee37d40eec1f11e05022e658803d000a3bf422885df1609003604980051dfa3c0422885df019607743d3808500ce00040068cb102063bbc0458efb085e42c42048289050a189c76691d11dd9022e0338cb101163f020eec5df000a3bf407187190f621234219842f1dee3bec7e08eff07da32c401e81dc8bbf001477e80cd07a23bfc1ef83d91dee454c77c436f80d23852085c6371b9a533c2ef92d6800b03fc0828d4f19620dbc8c880051e060414658810b095a3bfa690c22b1dd929be1e884aa895b0f8c1ee8ef703e23be2085c71b0e4e00147818105196203fc6a7810b1dde12b488881e51d9a29bc77644ad9df612b477c83ef1df612b46908ef8895b3bfc38c879f000a3c0c0828cb100ce03fc6a7809302123a740858eef01921154a318b0b09ea174477a8f0122ce1bf425691e29a433bec0028f03020a32c407f8d4f03e21a642f28ef70c6a39342df814486df041465881091d3a03241b74005800a3bfa5ccccb11d3a1516692836f82b62d3c106c16919ad0016085810501fe353c0848e9d000a3bdc658803d07c608cc106871b0e4e3bbc06581e51ff63bb2185c5470341083638d8727041a3bba002c10b1dde0a640828cb100ce03fc6a7803d0126042474e80e328ca3be422e8eff07ba08cc38c871b16161f1c3938ef5038206ec0de8f011cbe3854002820da2223b32002c105021200140c793d8800b04840828109019203143ea830906162e641b7820d1ffa00142a290329a3f056c5a78cd7a1c236da668c6d120be46343804cb98c3649ea602cc0522b9313636a938e98932cbc0ff4c3783be17ca5bfc6cb0bb52cd64eb880321312bce1f28dba94f7447c5c18af9065e2ce2504c26504a2002234aca091669163e19687030e021554322858f06ae1a52504ca7b141230dc9bb909a9413185465c8c4d14122dfc6249245065a0cbc57988570f5932e653d909b16fe0cd48b18cb90506282265cd0b716fd1d263a486f0995b10ec7ee831322a20eac9ff92cd240520ee41d9102991f151ca1e4c8185de056c0a38bcd1c8209a485e817519d63b140b48de2979b0f4413e9371079651dc01a81551a4d2f2e519891503ce29b214fc097053d2ede65c8f069697099c66c85d704a232c255bc75f0ea604540cc8ab38a6a15d2461c039155a4dd2438d11f10e24bf484d883e884b04fc21248b19162447c5e548b1a0f22f3445888c3214e2eda461cb4b11864ae455b48c3a0f22f343648ab3116341e45e692b9156e0cec5a5482f8a4a383226bc3db09ad1fbe7748cad07ca0f6465545f98eea23e480080e08bdb12742cf81b12425135e877807a893334841798d4e8893465c5e942eb8bae1174974420f80da026422a8734815f0a54442405b99a2335c29b8c8e802b188400a82b31ff5005612e869f00b600542688ffa80b700549eb861f04121854115802500c6015402f805b015e126434c825f105e315c24c92a904f6036c94284f124f6083a00ac015094602bc17540158c2a187c104822b0042015402f805b18ae00540db93db049a097c13d80db208243e40c78a7d031e054c88a401598ae027c0fd81f3002a0acc2f691d0802b00542ca82e4802b07e4115805f00aa018c012861f0c12097c17291ab09e229f49e2801511863d8a175c61504570824115415d82ba2bf42fa841902ba2bf43328af30c2a2bac2d18a9514360b644dd892f08920bac566444988922b8c54a82d90832057457e866515e6185457585a315fe1b1449792190b8e12ec1bd84d70a4d112620c815d15fa1994579948313760dec50d861520322baa0aec5f90fde05741bd8aeb0832384c9538af282bb1fbc5758419137624bc0ae8e13242e2bca0aec15d15c6112457f415d8fde2bac4dd892f0972057424e8acd15720e1c2e445f98bf22aa23f7caa9249e191489c444988921fba353c6a723d222c22fcca9515fe17e48288a1b1bce458c0c8826d0a9a1b1c35986f1242a191431e8af898ef0e7c11e4c6d8c362ae2497c221143518ae34890430c550f161e283c688931914324864f15f240ac57942438442491a0aecc6d1756090c49785810892457c4dd8a1b074605744298aea848712744978c771fbe090c0d8892f18ee3f7c18f8d4d0551090e1d1831f048635346d44c77893a2ae4636877718ee0c7c00a4c77893a4ef42784c6d98ee31b45d5892e98db056c4dd8c6d25be186c9098a1b15d631fe096885298db056c18f8c6c98ef06d463b415d82b60c7c571812d02ba02b4909808f18da31de22084f098db056c0d98c6d1b32166a0aec15b063e2b8c096815d036e07ec85e8c71011e0c12638c49d13a505760ad831f025a38240d38c711c1e05747184c719c0605847594c6d836a06cc6d44c6b920e09bc4a04bdd9782) (q (ReplayFast.packedGroup 6 0x3bbca3792c91dda3bec226906e8217047477b800303ba3a7432a86b50d62177c0028efd01c6032408180f91dde353c024843319de042c395872d0e5e1d8c3c687bb1b023c0c3d58ef506ae0a5c0f781eb0596056c23e889d06de1c5a08eceff084609d465880f91a9e000c0ee8e9d0caa001477e91590eca1eec32f811d06d20dac77c8efb085e376a32fc0051dfa108c0ee8e9d000619542c48275196203e46a781031dde042c6dc4655837e06f477a83091c29047607c8d4f00061ac435b80c5008e01147668db7023a2a92211c1dd1d3a000c35a86b10192056c0b2889d1c2909d606684231c2a3bfc27d82751df115163bf8e5e8847000c1848ef503ba3a7477f81bf000a36cc77e42af83ba000c35a86b10192056c44e8b4e83bb000c35a86b10192040465881dd018a033406589db1dde03244e38d4f020232c42ef810b190509ce14482851d9a3bb4105827a83bb056c44e8cb68217000c35886b701960a14a378eec816f32c42ef90d2810332c401e80930bbe038c86e40039dfe09cc658810b1a9e03ec74e816f000a3bf42c480fd1dde019c2ef80e303ba3be422780811e060a643478df5296a1ec4001803f0f8e36dc0dd81a91cbd02060858d4f1dfe09cc65880fb1d3a05bc2ef90d3000a3bf40858d4f1dfe09cc65880fb1d3a05bc2c480fd1dde0204071871f0ec60abc05b8ef4855f033437e859f047507760ee8ef7019a09d61b483eb078d077677f82731962042c6a780fb1d3a05bc0028efd0b1203f477780810bbe03045a887230f7637d45e08f031df60dc42f29178821709cc6588eff0192108c0ee8ef704ea031406680810196042c74e89db1dde09cc6588eff0bbe001477e8d25217e1c643918289050a1e9c3dd8ecd1dda44048e88f030c4e18dc6a18efa83bb09d406280cd0102032c0858e9d13b63bbc1398cb10bbe0abc0ee90be8927113477d442382b632dc0b68cd684eb031406680810196042c74e89db1dde09cc658809300ce15542ef80051dfa038c215842f08663bec77b836b289a323c3138e5f04ea3c0c22982990d1e0abc69287190f8a1f1c32f865d038a490a157c27319623bfc0ad8cb702da124c6db4275885602040028efd085e3bec2198ef706d6323c72f944d0c4e51ac86880c5019a032c0858e9d13b63bbc1398cb104c64b0c77686b905260a1437b842304ea425c157449381924382211c32123063bd2085c273196200f477f80810bbe001477e8589046605bc38d871f0e4e1d8c1788e5f08463bdc249842b085e042a249c0e3014d108e1398cb11dfe00f42ef82330e361c9c0028cef1df909ce07c8d4f000a3bf42118ef7086609cc77c81031dde177c677872f0f76360478183f30955108e13990df1df109ce07c8d4f0126040474e81031dde3bfc04080051dfa038c1398ef7084610ac2178efb06d651ac64785351cbe06ec2499431033236dc08781151c2a05cc8634493889e01b42c4875b20da444c3dd87370eba367415f81ee8847001477e81011d3a03e46a78eff0192376c3d987270fda36dc27d91a91c2909ce0808e9d01f2353c0028efd01c610cc0248ddb1b961eca0cdce5f021751b477d40c181f63a7407e8eef01f232c40028efd1df2113c03685df01c603340658043237e01ec2e887190e461c743d387bb02161a343478f0322ce1a1477a8627037e03046a18eed0c6e3bea085c0051dfa03ec74e80fd1dde113c03685df01c651142498efb0b02102c72f809503762c2c0cd906f1dea3c0c0858eec8103001477e8f01010208362c18efe83bb0a241428ecd1dda018c0ee41cb820232c401e820d000a3bf422885df1b76041c77781011962024c03680051dfa11442ef80e3019a0324215843304c63bdc776836b0526108c31381cb0efa423c3c0871d0e664b4469281c71c2a056ca6f8e5e83970a14149806d04e6488c1008ecd1722351c5e181c70396397c0908e1484c710ac219908506d63bda106c0051dfa11442ef80e31e061a04777810702063a7465882631df610bc246820d0f69098e78186811dde040c65881071d3a01b42ef80051dfa0324582826319161ed438e854484c71a0477781071d3a07040818cb1000a3bf422885df01c60334329865504c63bdc10687b50f8212342b2842b173314d496a420d8bbe032438e85011a4a38540ad820c960b3a7404980051dfa177c06480850e322e62340c09300da001477e84510bbe038c14c868f1bea1a043da87b11d3a1c743e38d190202072c72f8cb11c2a34940ad93d881030204204cef91e0208ae27a8efe83bb17341154081800a3bf47808b0501023bec1b881dd1a9e03e407e8cb11dde0a6414984091e063bb43da90850e3a10fc69341dd9e022c140408efb0bbe327c394872f0e3a1eec2048eef020e040c74e8cb11a4a07740b48db6993f3c0458280811df60dc40628d1f1962040c0808eef1d3a0a641498f031dda421431b842b201e22dc3f68ecd1b6e047c1048c9e9a3f020477d80bd0bbe038c6b98eef020e3a7468f8db702d245b46924d738bbe10243da8d478e3a347268fce9d03ba1c7c3b1942d1dfd077603b85df0192351c6924081800a3bf422885df019207743da87b30e3a1c9c0408eef01fa041c0818d4f1d3a32c421787ed1a3e34926a3c15b21c22d3a040c5df000a3bf414b8ef50102353c6778ef71a3a) (ReplayFast.packedGroup 6 0x3bdc02a80011fde05944b481231dfa05ac0b68ef90c1a45da0b5c5750a6a000c6588ad70e321e9c2bd8efb08d643140c6857c82cb3c047f78eff02d6059474e416b98ea022a0b2c0411dee000c00084f51df23f0477d836508ae0594658804307c603b403d87a50e3214d43d3822d080e3bf4215915682cb01544b48173011501060208ef91dfe030402a8eff24f625a40208ef902da13ec70a81711ca22a62091c61f1fd5030e93d8efe808301540308369075a44a4020802f005a31742fe92da8083010402a80612252172c1b493930bd20f2a020c05500c244a41b483ad0246397c04a842b000600e40a08eff03e23c0c020900502e6099c74e86190c2a45a470a8eef0a463f6478080690532030c77e4041a48207c47818ecd1dfe08041b4842b0b7e32c402081650c2a180c8b48abb076a3c0477e8faf0b062bca0b2ccb11d9a10ac0018eef292205243918d4f0f7611048808efc82470154030912906d20eb40d486032959015677f816502463be40b58e1500aa072e1b4812989ee45a47804055839632c402a8efd1dfe05940918ef91dee484409480fb80062b5c39187bb178203ea0e5c0551dfa3bfc0b281231df205ac70a81cb00d2401474e80f50b1206f444d81eb1dee07741b8889f171a3bea0f5c0551dfa3bfc0b281231df205ac70a81cb200a3a742c4889b037a03d4034836903bb099c2818eef1e0637d422982990e29072e00083df07ca3bdc65884e702762e820b5c1651dfe015477e800102d60f7c1f28ef71962139c0b98ba082d73bfc02a8efd02ca048c77c816b1e02160c001813b12ad05ae8b59211200d048e77f813b0245059677f80551dfa059477b921102d63be41fe816d89f6048c0b98e1482d7000c1f98cb115ae1c8c3dd812917823beca278fe10bca10ac78184532199059677f84e707d63be48f08122825316242c18e9d1fe63c0207dcfc11df5038e56b842d06ca4c1438d40d984563be202ac13b01b2038c77d92111dfe3bdc02a800301f63fbc0948d4f0862258c28b89668253015402c9206824713d478090cb015103ee001857512ea3c02071c05508c2036490893d109d103661fa805500020fa477c8eff274e030627a8f0080ab015477c889f2901015644f8eff0182484427a80551e0212542bb81df0151030677f839b074602ac05b8cb107ba051427a8c371e0102de0b98fde81573bfc054c4fb1c29022e27b8e1480ab456c77c84fb09ea385478081df269900361fd8cb08007000c74e8055001a3bf41fd8eff001a3bf40018e9d02b600049de808f1b6e00840b094bf1c2902068d6808e801b003400181b31d3900360068ef702b600040638080810b03ac24780a68103000c74e805599623bfc65b816d18ea36da006cd4f01d6056c0008433001a0f441e983e11df232c4130808f04ce3b340128eef051222dc281872d1e061e3414c94e6801b353c0068cb102521c6c3938cee801b353c042802500aa3b34219808104ce3bbc45b872f0f7636047818503001902166a7815b0002023c040c3f3001b3bfc06c8ef88007000c0b28e14800b10cc46d4003800636dc0b58efe800704640ad80031962014c0009453011e45c40aa93a11c71000e0b78efe8003000405b8d4e8003030478080031d3a001477e858708a2177c0718093001a12343d987b10f6e1c9c3b18dc3014e0004023803d010a3b34658825b1dde0af4055400d800a3bf42198ef7001a001477e80cd085610bc96a8efa8007000c06680c90196271c0838d4f1dde09cc04087290192032c06689c71a9e0404658803d001a001477e80e323721f340548ef71df610ac96a4081810236dc06480cb019a271c6a781011962177c38e8d2502da3bfa040c0c11e02068c72f81c70006020410580c9019603344e38d4f01260404658803d020e3bbc0028efd01823c0422885df21f60a4c13d8eec8103032406580cd138e353c0498101196200f40838eef000a3bf40608f0108a2177c0718ecd1a3a43ec144871b05320a4c3938f031dda1f3405482631df5003629a80051dfa0304780820d01f63a7408080b71a9e03047808081017a00340458ef903963bea040c0051dfa03047808451016e353c07d8e9d0202041c7778003024638541848ef5052e020207dc00301f63bd418481231c2905960b28efe8247030408ec07d1e0103ee0608f010382001477e858703c602dc6a7800301c6032407d81ed1b86056c1ab8eef02062d3c091815281f7030478081c1000a3bf42c3809308a2177c071875d0eca1efc3dd85651916123437586ed0d1a10bc781940b1df618dc6f5800d0f8e01b477c40b7800a3bf40608f010006038c07c80fd01f632c47778e9d00ce161c05b83091dea0d5c14b8dc30eba08d42ce8882822b1d940f640b7800a3bf40608f0101f63a742c380f901c638545a787d30ec21c7405b410b8a6a15ea060c11d1dee000c0ee8e9d0caa177c0028efd01c6030408180f91dde353c2198cef0e561cbc3b187bb1b023c0c3d58ef506ae07bc2c48efe8183030472f811d1dee000c0ee8e9d0caa177c0028efd01c632c41578b510086324438c871f11a6353c889876301fa07b4777858106ae402477a85350612066408a8e148183047477b800303ba3a7432a86b10d6e177c0028efd01c6032c0858cb1055e019c5a88c910e3a353c07e80c1015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc77d842f014e1ca439787410f7604d40428cb102e60f642908ef91fe2099c0f88eef03371a3c7814173801a36dc0228efd1dfe3bec21780eb014e1cbc3dd844d02db1434246408587ca0462002cefd1dee001400bc3df1dfd001677e8ef7000600346db8eff19de1ca43a080eb09b6453400b8004807b3bf4075800d1b6e01140018eff007a3bdc1ef84db19de00143948017049500f677f868d1dfa03ac0068db7008a05b41b4803d1df610bc22680a7010a1cbc1e887bb092218242c193cb1e0100f60b683691dfe1a3477e800d1b6e01140018253007a3c042c18451010a52d42158cb11fc2015c1f6884a807b05b41298eff1dfa05cc74e8589007a32c40c6c3ed1f8105ce0b6825306d205c465883ed0c120ed20b8c0a1001a36dc02280031a4a04642158fe1191e14d400a8e5e82db3bfc3468efd01d600346db80450146000c77c83d9089e0214215842f1df602841b5816d1d3a102464790d128d6397c275853502e232c400a84d682e30dac02b8613076505b6227800d1b6e01141ec8085085e3bec21580eb000616246ce87b70ec607b417881c11cbe323c780412999623b34001937b1ddd00560068db702261c6438d91130e4e066400081c7038a3c0477a846b147e275400a411d801a36dc08980031dfe04748a68cb102523bda0b5c001173611840068db70eaa407c0b58eef13c60aac59b416b801a36dc08981bb0eaa066429a800301e607b477f858108c216142bb8f0082cb000c15682b91dde01f477a412986d6015c1fb8880823b00346db81bb0f423bf4076942d0d163c0477b94331fba3be429a83dd0efd042e0dd800d1b6e044c70a810b196203b4672868b0eaa3bdc0cc811b8a6a3f72085ce1509f603eea718ef880fb03cc87a405380a60da403e805707da0ec4061c60326e101f677e805306d20fac7e08efb00fa32c4078800d1b6e00fc2c0800301863fc489687b48187014c77e836907d63f0477d807d0a063c0c9b883c70eea037400080c30eee0eac2dd911f0bfe42d2061c36900ba36c203ec42b085e0eb402e8d4e80b3000c0ef81d51c2a1f4c74e405595ae43645e040539dee3bf42c0800300a60fcc77b8efd1dfe0f7c0068db709b63f0477d842d08862e2a029ccb115ae03ec39187bb17823a9c77d4043808608ca024c1291c2900360068164808310ac21f8493091900f607280031a4a042c38f8f010ec62242006c00d0081005677681e51ddd00360298e9d009232c401e80e5002a3bdc030800d0b02000c00082f10ec21d7c38e87271a4a029c1e8842b0b3e3bfc2cc83dd08ca3be425985790bfa28d2029c049002a3bdc00681a303e6397c06180530b2a0472029ccb101ca019c0498efd00aa014c227844d1df23bec1f58fc080ab3bf465880e500061c9438c923b1a4a3bec1e88fc120d1014e0e180030e8e444c3e3904d246a0a4419f82ef06963bd2024c0151dee003400080491d3a07e406340498092516c0064049802a3bdc77f83f7016e385402481cb1df1012600a8ef7016e02aa020c1ab1cbd0056006801501d603940738efd19623a7402981f9098d005677f837b002a38540d58041196205ac0b98d4d062213a2020ce5f001a160400183e31a4a1c7c3b182f118ea3a7200ac049001a160400184fb09ee3be4780801503463a743e9875f0e4e029c215843125923bea00ac049001a160400180150856029c39587630fa606c474e40159cbe003402485810006005405387290e4a1cac3a591130ec6413491a87d31d3a07e49308946802b10cc2188efd0a723bea006c00300820f4402c807d1dee015400a842b087a353c024800d023334940729198802b016402a846100820f440018001096a06d46a783fb0d3a32c47778c8305120a1476680151dd9022e685910480ab3bfc02a808b02d632c403e8ef71df60d9402c804107a2000c1f78ef908aa04646a78d2508621c6427a87a71e02101c23281df2365046677d804100b20fbc77c845500fa3bdc0008055011605ac658804300ce02641e8809b035e06a474e8e5f01da08cc34d81bb0e323c043e3846503be0a44070408b80b2010470a83ef02363bfa03ec05907ea010202cc0551dfa3bfc02c8ef700c201f42c48e9d011604640b88140823713ec77c408d87d63bda03ec07d18ea022e70a80591dee3bfc02084fb07d63be203ec07d1e02010402a8e9d011605ac0468e14811732c477e8e9d00fa3c0402c8ef700820f44085808b1a9d042e07a8003007a349438d871f0e4e1d8c053923b05e210ac0cd408b99623bfc77e81a91cbe06ec6d9407d9dfe3bf402a807d1c2a05ac658810b01163a72085c07d018731d470a408b838236ca02cceff00aa0164780808b1d3a13dc70a816b0d3632c2045cefd00b23c0477f808b00aa05ac06140598002016474e81d5021605f40ff410b80b23a7477e80c3818632c202cc37b1dfe3bf402080550006162408d8e1503be05ac65883fd15ae401c23787190e3e14d42be87a723021d8c5ee8fef02163bec45a8e5f06e2513c2a182f10bc2353c02c8aac82d7046402981730281046e020816b1962023604681bd1dfe3bf402a800328a6046c8ac8e5f156e3fbc06b416b9dfa3bfc2c480f500062b5c38f87630fa5042e237840b03b63bec085857682cb06d46a740c3800606bc6488d4e808301540618eff0082) (ReplayFast.packedGroup 6 0x36dc07380431dee009c77a82a5037e3c0400a8efb013250cc77c806d0e661c9c130803d1925034e0218ef71e02034c06080e481a7009c77a82a5037e3bfc00a8efb013200346db80d31962019c01f80ed01f7411c11940d380863bdc0138ef5054a3bfc78080a51df201b406980e5a2563bf2069c1bf002a3bec04c800301ea162483040a587da45aa021c0271dea0a940df8eff002a3bec04c800d1b6e0dec26d80411962010c005806d1df20294063842d1dfa13c41f88896818f005477d8365001a36dc0268003071e1e6c3a18134814b0dec05240b588623622021c0151df6026477f80271dea06fc152804119620dec02183d51df202961e88ef51dfe3c04006826709e23bbc8bb83570c1a3b62021c0151df6026477f80271dea06fc15280411962010c040c0f300a1010e00a8efb013206fc152804119620d940068db709b6013439a8799071e10ac21894011a9d010603383e301da411c02140279dfe3c0400a8efb001a36dc00081e1008211944eb8eed01023bdc02684db06ca009c658806707c603b402187190e361c743d38767071e10c46a7809b0d863c0c14f8c85037606f429a8e5f03423852013c00d1b6e3bfc0408ef709b63c0400a8efb000600040138f030d061b0c6a7809d086236240898e5e804f00340408f0103c20004020846513ae078c0138567013a026c0db4027802a3bec77686291dee00346db8eef04c23b3410292231aa61e0c6a787af177a009a040cf010082020465883f703c2000423289d71dda005413082671d9a3bbc0528f030d320ae437e8687230e459a052c0f3040a005477d800d1b6e000431487871aa61a3488c8d4e8103010477f808107ba018a040c0ed001a36dc01f8f0103c20004020846513ae3bb477f82330e361c9c8958d4f014a079465d825d1ddd010677f80151df600346db800300023bf400280f50b12353c0408cb1007e01541f282331dee1c8c02e87bb008202c2040c0051a9e3bfc77e858901ea3c0400a8efb001a36dc06080b51df2031c77b842d0102034a063c3f9018d034e2168362818f099c0f180051a9e3c0477e80c10002026c3618f031dde1a3c4588615028a167c81640b58002026c3618f0303c2005477d846f016a03844eb829105563bb47778df50d1e1ee46ff87971dee19741b483ed22fd030677f83d107be0f6477b80bda2d63be205ac01500021a0c0f089d7253d02a66438b0b0f0902163b387a9085a15ec1c885350b7e05142ba4079963615d2038c6371fa9014e29a842880a3099c7774015801a00546a7805300a202140388ef7087e0fb40694071810a0dc423480711cbe02a478081c7001a36dc08980151a9e3bfc00184db229a1cf43a291130f7a066429a8421087a3bf41ef858300f10216054840880a702a47808eff07fe014c0428efc8153003400a8d4f015210fc77b8db700e2397c089842b087a3bf40018eff229a1d0c38f8ad719621d143ce836302563be2054c46b001a36dc0388e5f022600546a78eff000600040548ef7016250040128cb1229a1a2c210873d016a14d48b240a9802a353c000925c81031e643da8dda80f3447c2994053996203c40294071802a06b46a740159dfe00346db8045002a3a7407380bd000a3c040388e5f0a8e3f7477b84db061638545878581081501c600a8e9d017a3c040068db7000a3bfc08981bb0216077c03c87410f22047477b875f1fba1d4c03840798ec205aa00aceff014200346db8003010232c407280a91df20f7469280791cbe1a2c00a800502363bda03cc08107fe01e40608f0081530ffc04080791e0202a465840c1800a165420540a986e2094c0b8408181020dc47ed800481033be477f80c1015200040e88177010103061fd8004817b0ffc03c8eff000a13d407d407999620394029ceff1df602840068db7196200fc0338003000202f477e83e50b06114403d87190e461f143dd84f7091a38542158079018e3bdc26d84f51df23d2c7f0944f0c4e14d490185d10bca030478180e10522512c2b1805311661f1a03ccefb08d201e2063ceff018e3f0403c40c79dfe0fac03c40c1801a36dc0e881d70a8a3a7205eceff010b13d429c8ef880f313d477c4063a8ca3be201ececd05123bbc0518cbb000a000434e818c800b021477780791962001401e80630006173405e8c83050a348205eccb11dfa0f9477f408584ba00f203cc261007b01e4766800d1b6e00f40898e5f013a044470a80051dfa03ac02280030002099c0638eef02ee0a248888eff1d3a1cb42c48db920fa1e3405e81c11dea0b2478086c3033501e603c8cb10006122203cc129196200346db803d022238540898e5f03ae3bf407580450146000c0008cbb13c601e438d872724763bec234846b081100f6002803d1dfa00346db80450146000c0008eff010a05cc0608cb102323494641842b0e36415c09a84d502da04a465d818d854e0b4a0b6c5cd220d03060028085031a0302069c36b10963f82060c0051dfe02140068db7008a000c77c816d0856070c09a873d222603041b5800d1b6e323ca3592ef1cbe14d4a1890af1d3a07140698ef4838705b4215800500ae02141b584d507f20eb20b6cefd1df2113c77f808502e603ac0068db7008a000c05387290e5e1d043dd816d026905ce1ec82531df1021677f80051dfa03ac0068db7008a)) (q (ReplayFast.packedGroup 6 0xe4420385bf0a6a157c0a287a503f22582012c0311dfa005c01383c7004a000477b80151df610ac21892071a9d00c600a8efb00023bdc1b2800d1b6e007c658803f00060f8456b80550e321c6c2c087a7010a15ec2ab8f00804f000477b801f1962005c00a8efb0006118c2378efd1e022b5c02a87190aae2e52000c00d1b6e007c658803f002e000c000836928ca0f1c2818efd01be112c2378f031e023bfc2c194b50d1a1a3c1698eee803f3bfc00b801f07da0da40058e9d0002015c04781770091007e00b83f3001a36dc77b804d002a3bec1b2801f1dfa10b477f84db07be0e3c3cd874300163a74001802712aa05dc70a81112299009e00684f0803f005ca328015002e0fc40058e9d0002007c0fc91570366111a00fc00d09e236dc77f8ef709b6005c1f880030002023c4aa802523562444306860312e225ac772852a802f00f4658800b1d3a009c77c800d1dfe0f7427a8f0100620084863907b03f2005c9d08042802f007c0058e9d004e074477c804500a2353c77e805d002e3bda018cef91dfe13d4780803d1962002c74e802703a20034018803903f2055c1888e511b7900e677c8eff07ba002c74e802703a200149638027024a00346db803f00163a740e880151df63be41b3806d0132000c9d080451a9e026c0d280511cbe3bf408980f1002e01ec77b871906da1c241008038800b3bfc0058e9d000232547f781230aea001489081a51a9d00c601e8ef91dfe13d4780803100163a7401381d1002a003402c92c702b2487c275810f0aa23bfc27a8f0109e613e465883dd001a36dc01f80151df60d9c036800b1d3a0264001804080b3002c74e802703a2000401e8ef91dfe13d4780803103fe32c41ee800d1b6e00fc00a8efb06ce01b404c8003029a010c9d080451a9e026c0d28e5f0226014477e83fd01e20db403d8dfb007101462f983470ff901160058e9d004e074400a8efb1df20d9c22a80030002001469284650e6217cc38c8a3f0a6a1bf43d3929f0819010e77c8eff09ea3c0401e8cb107ba00346db803f00163a7401381d1000600040218d4f000a046423287310be610aca0284b50ce21ff2021c00d09d6002c74e8ef91dfe13d478084f309f200f465883dd1b6e00fc00a8efb06ce01b404c8003034a397c2a88113008315d43988fef1dfa022c078807b0e321e7c38494630b560b6c355403180163a742ca8030807b002c74e80271df205dc77f84f51e02366c018c0050366353a013c0ab1df1005e0058e9d03aa005477d845500062b5c07887190e4646fc3d387bb1a8615eca2286470a6a4c34781400b8086009c0028d4f002e3bdc005842b00ba00c41b480c3075d002e01380171dee00c40058efd0b0e15540f1803d00ce01b46588ef90b3a099c0f88eef1e061a3c467860926e100f600580271dfa161c07a80151df6115c0e080990006418401380171dee00c40058efd0b0e03d400a8efb08ae07040018043072a3c0c14c8eef00821a3401e84908087016477c4041852200041694017804e002c77e8587002a3bec22b81c1000610b400b80f5091a00f63fa87b68063002c0138efd0b0e03d400a8efb08ae00346db83d100623bdc0268365085a12343da879928563bfa018c0591df20f44013800b1dfa161c0e0800d1b6e0fb477f803d1961009e00a8efb0132010c77b800b08ae07040188eff008232c40288eff001a36dc00a8efb0016010c77b80451cbe026422b81c100620104658802703ae155400a84f5243e3be4231915b079a0dcc913854b27dd011608985370f2233e4a18403180863bdc0058555002a3bec0068db700020a440228cb100a2016477c846322b60f34018837301c23bfc01384ed0c1a136c0eb8e5f0aa614dc5cb8be680b308ac005405187e20362022c00b008a0fbc06c4045808601dc6588ef703c600346db80031dfe063c26d83e309e22552021c00b1dfe13d4031403d807e08cc84a8d968017005477d8f01001611542268ef91dfa00f4a198ef6807b3c0400a8efb0016115477c84591e0629bc77f800d1b6e00f4658803f04661c7c3b1871b0ece02fc225800109b60d941c784310802353c3bf809b1cbe076c0b280e0807b005477d800b08aa3be42268efd08b23c0c1f884aa804f00346db8eff09b6078c00a8efb000638540c4811125be02d46a7400b9e02002c01380c11df9009e01e8f031dfe002c2568cb101020f440138ef5037e3c040f180151df60264006800100863bdc7ef818903be45ac4018ef91dda37ac03687390f1a09841338ecd0ed63bba021c03d1e063bfc00583d107aa12ac77c400b807a3c0c0138ef5037e3bfc78080151df602640068db70002002c658803f01da08cc05e871f1bd61d8c401804300b2076c6a785891cbe3bf4345912b1ded002e0138ef50102002c022829700a1002e77f8f01002a3bec0068db7001601b477c80d31dfa029477b84db085a031a069c06d1df23bfc0068db728660fc48ad8ef709da136c44b4045804e3bd40df80151df602643e3875d000601f40284043837e000c002807d024e3bba01ec0271dea06fc77f8f01002a3bec04c800d1b6e000c32282a500863bdc0698d4f008a039c002803d017a50cc77c806d06ce422c8e58b4b0eba01f477740bd80ce03ea01ec0431dee3bfc78083d1007a32c41ee80bc807b034c6a78005001a) (q (ReplayFast.packedGroup 6 0x25c15ec8e3239a23aa14fc8f1066a21a213ac095012e223c478920110d109ce04a8099012e14fc2a091ef10e5096e43991d3108104866aa8d930bae3612010ce991de64102003c00704e6182c30e8275053e166401081ab03b604841fd825a8243048468940218b32182c15781b52802481c010825b03be344a12dc18715da096c01342af9066025404980971a5e34dc46487691a5a34fc2eb83ef1a690a7e24d80910c3a025404980970b2a06cc0d388750bce34f46978d3705620a9c68a8d331a6234fc149c6ed104a23c4160889284eb20cc04a8093012e167c2cb8fc903f606cc0d38d2f1a6e200c4648d3f1a5a175ca278d34800f09cc30e827504e64a2c0fd849d1f9229146f4860b1066025404980970366069c0d8825b18e21114697800708d6200c4eb8131204234fc460864f117109d613988290ffe47fc30e883684e709cc41487ff23fe187c41b427384ea2eac149881110be217428782730bfe218c1c3917284eb096c40882750a3a2172149c811100909d6408860d04e7217404a809310660d3c1df8d83035a3a2a131c619110d096e40887e484a71834419424f907a2044437424b81be48da11cc2ed213625040988b22846b35345e68e4084670aa4254812a845b18f46fe864081df03bc14a900d015d08ae84d8026841b3cc47a883571d59082e27884e925ce10920f7c1ef22d108161f591688403426c07241f1a17a36642cc41ef8c1645e20f6c0cb219107ae013900b01c90796805927d135507767d494771f65075e0ad8147077e14745e68e412236378a0ead30726d64882016c02d27fd072e5dd8cb507c60f7478241c78db61b7a0e1c25f047906a60518f94834b22842cf419b8ade44f4428418f8cde038438082ab0d3d063609884e282e7156c243875882db120c2c78358826f351444540e9a38a03dc0748c66805b00cc016813711490396499816d02d61f9c072891f00771b7401d40e582da030c0729081128505b60b5862302e605b449d4173804e04ac0b9822110a61724096837b070e13c449b4173829a05aa072c16b01ca187c49f40e582e604ac072893702d637e40c740e582e604ac0c680c3000624e40b587e70bce1304013855501ca24d4093893b20fe0532072c9391fae120429d893d0d220ffc32291f301ca24ea0c7c619127506360b58623031a24fc0b586d10256145453f418d8c3e05aa0b9c62302d505c67fb802682db18640b5d11f128105963239299254e414c34884bd098237646d5414d8256187c482860d2572240c47b82d70d96168c86b890900063d1c47e412b829a04ac458414d829a41aa0aec61901e105364a2814d20f2258430683bd12b5053695c8922826b156437a412b8c3e41aa076c33b21e60d6c16280ec80fb06fc03e411981ba0462094c00312b1049e9318fac824b1b0447f4123a23e2a0a008c6750021047646a84268233037c1aa410f866a1a9a085d35f0d2903ee0788619223e18545e78b191162180c34a938b169903c64f0861f168e2f144588b13066a49144ee40ed85ae3a9497a9205202e117c0e0886481cb4acc1c285a123cd036606c80ed14d9036606c80e514d503662d180c301f6290c953837b070e002c07886cb2422297426080d9142e1aaa072d11f01c903ee31180f1805629c2076d11f0c1a29c2072c61914e1038e7dd824f238d036636e88311f9600ee30c83190c4600ea069c97101aa25f2061d11f165a188c0618b2d0dca034c59680c38c32030a069c51b1621030e58880c3165a146c06191d51659030e061831910c23f2c11c40c38c1a030a063c3bf0a3a3202061c6191652188c5888b2b144a2a34953837b070e002c060d35b09e102fe6298335170d02f64dd914713a1000e45e88ab000502d648389a9026227ba001c5690006153c2a581cf0d5e1c2a001c003016a23b2001c46d000602f42b49474817b49dc2b48ba903ee42b47944003800602d635781a71e5102ae4a081471529029644c8a82811b485c3078694807f00fc4dd4085a8b244ba03fc7f110a61f8203bcf112379009e03b891b00fe009a040c80b09d1007e00f80810c1a4ae44858915123224741de890c810301dc30f891a80ff01fc4868081058223d2040c69708ea516c1af407f80ee246c489890d0c46243c2438fc511e901ee95484c910ce06a4a2340778dba007a033c5951abd018e1df8bc880b32444902892480ab0efc640405192fa2f9c2948bae80933b1c1ab8f8e808b245c32b8a84808716c42e74041938a283c19a89d0807f24bc575403da2364c2c277403982ba2b6a018c4a52071009e30f8918804b19c434f922d0f59007e88f891a802f163c9224015a2923362005c00b13d5003625d854080172d5c590800d115e22cc00a8bed0582002c5f786e10d7a0d648e386970d7e20541988453282651f2005ca552136088400540158c3e2fbc52a8ee50c2a2faa006c00d223e2fba006ca551fee002e30c8bea800b056c4b440038ad223b415c87028003000400b808d001a36dc77f84db0006007c65880151df6005c000803f07a2038c1f78efc8003005c0058e9d004e0f1c1b980311dfa00040128f0103aa1654002400180023bdc00f8cb107c63bfa012c00d1b6e007c658803f000601fc00a8efb08ae00940008ef706ca00346db801f196200fc0058e9d00061c6438d87a70ece) (ReplayFast.packedGroup 6 0x1c6301869480df18544c8400f882648a431d4007a23e093c003800e80433d4c75783571e65003e010800f0632025404c80931ade06b47404021801e01bc04a809901260d34010807110e6210c19d808880e301bc0078021069a025404c809300e2216419780899d0e06b46bb407180de0224010c09510b60244449400f812a01c4010800f10b602468518846801f003c2aa80710042022497a88428113025404b9200804301bc007855501220084044409190b62044414402180de02440388021119201bc00783bb012a187c3f4886905820d64965832d0fca0c6c6268e7704224f6a038c06f1126209404980970c3e477c478402180de003c1dd8095012e0084449887306160d3442c832f1cd50086037800f0776025404b802105f6216c04a8097069a211c1a08e6a804301bc00783bb012a025c010830b069a210c19d8e6a8043155407e400f8126025c007802100e206b46b04089900e201407e882480e301bc03880890166156c06140b380e2025404b83288113025404b832910e501c6010800f00de02cc0d68071011202e2059c55b01210226049809704c501c643988930126025c6b187a31ab20cbc13188588043003c0378093119201c4778808904fe008406d819f0a922a1c36a86d302b2513c41981ad024202cc05c8d510bae35d205cc6ed112621cc19788588167361c2808d288113003c0d6806f00e20224059861f0122003c77880931af6364c6c6829f090e120c3478d6d27b60a9c89280230c46183423c8da101a22252059c0890c7201c4464800f012611840fb80b30c0a20cc27e81208167024c6c988c9033a02e425780b3096d02e6049860b07de048441940898c72003c03780890172045430f819d210e02ea0cec06f0122067439d82750c1620cc32782728177118423c80bb0da6182c8c4946e817718e4778807101764c4c0d082d3289e0bc205dc83308f2024477888c9012616b413d946f00661b5405d8159289e193c449882510b21b9c160849905f9045630f80b9011218e4007806f012a025c048811527b6449410884790d721b4c05d88330c9e096a08ac06f01223bc404981150b0e094c34781a71a81094e05d8090822b024c6b482931af102e60d6800e8113022400740b381964c4c6d04089812601bc0488071035a069c6a485851b21003e0598071016623240378095012602e413f93d70502032c06f803704262bbc419944f022a003c12982ab0bae0224696400f8502084c04a80931a7e024400785cf0ab60b22155d04f27be232404a82530bae398c72e8e610d1e1bb434f88f084a70a04109904f012a026404980971a6a3a1400786ed0b9e0af208ace971cca175c74640b9816601bc04a80930c7202e469e8e9703ee3a5430f8ea91cf61a3c478888f10d203f63638948817302cc46480b9012a024c08a81f71a5634ec2c280fc83ef118468b843d01fe18742584115812a024c08a86050c3a06cc41983b51a5a34fc2eb8d34822b118468b8e570c160aba05cc095012602e469c80fd022a06cc72a4115812a161474940fd80de024205cc0b30c7201bc04880b90c3e02ee2ad88f08173120c05c91ff112621ec2ac931310fd02e640788252626156440940b3812a025c6748e73017202ec07e8e7100de02cc04840fd887a118415a8e00816733a404a8097016502ee04b80951cea01bc05d88d9119a195c12940bb812a025c6748089016639c205cc095012e39cc674806f012a025c0d98e4f0122161c73886991a2d02ce2c381b31c9d024604a80971106236490080c280df02cc05d80b90122025404b86eb0da201bc93982cb0556375c82f884f06460ab46748e7301fa2f447e981f71c9e0adc3c58089085239c429a84c90b0e159400580d9109a1f0c9938114856f33a404a80970cce345c7548e711cce161c44188170582234207ec34901f90ab631b914081fb024407082ef012a025c6748e69138e03e407e830105fe1f42155c2cb00de49cc3688095012e0c2415590211cd60adc17d82ac856f025c04a8e6b19d217bc31981b31d52393c733835710b6474c41442ad9fa6191404a809719d20244171857325de06cc0568e4f01c219f415b82ad1066513c72d8e671cda0d5c2ea862d11190b8e99682e31ff10c2e04b809505f70c6473442ab812a025c165806f061233a418580891ce21bf473a81e1065a49cc36880910aee0beca2080ad01c2063c15583471cce1a3c40e88e9106e32f492d886885f70ddc04a80970d720c4417d8e688623025c04a8e7505c61cfc72d8aef1066513c2eb8e6c861701bc16583090dfa025c04a8e750c7a025404b85b51066513c73685d71cb609547344309a4e61b448a08637204207849db9466859701bc36882cb228218dc82f902104e2519a165c06f035a102c04980971bae213c0ec834b04c70c646ab406f859606b413186d1012a026404b8e6f22820ac45da8099012a025c7378263202200cc37e8e911d023a3c27b806f063a4272131c2cb0da2025404c809720420c247378e8722823c4446585ef041206cc7548e591ca639e41ab8807105208841314309835a0b2e36880990126025c6ae8d3722820b2c6eb902104e2232c87542cb8126026404b8d5d1a6e0b2c90e427384e6231a178c0931af635d42808d2285a71bb446c8557118d0b2e18c8d6e853f0a7c44742c98132)))) (q (q (ReplayFast.packedGroup 6 0x169c5f08f93179102ce0c581430c3618542ab86d10dae1a5404490f701662e4c94788b08317050c36893c30112002c5ec84dd07120e0c612861b1771050e36882b50db2050c0c58ae3056e30920c5c6d10dae1a5412e81430592022436c818b15b6155c46f8acc8593168c2d38c3c83170ad436893c305ae1aec35541438da209749e180890db21aec35686eb0b7e186c1648ba300560b2c5dc8557203a1374037837b2436141c2e7812d0286098412f818a85931b4436b869501121aec170861505910b86170887718550b867138c03254a306a164cc2d1f3e307212ec6d10dae1a54044825d0592186c87b8615183a22c461680b3877e1ab42ab8fbf07fe02cc7d442c984ba1b449e182b50dae1a5436c82c915fa390c62042c985921b449e180890d5a188433381450c760ffc17090c318490b867df90c318250b2612e86d10dae1a540058c0717ce18847cf814484bb1b449e182b50dae1a5404486d90d76097456682d7059248645fa42c980162f9c2ab868d0c362e8c5fe90f7090e3ea41708fa484bb1b4415a80890db20b2412e8c1324a6309212ec6d104ba1bac92b82d3805627dc9058b6684bb1b5c30d90f70da21a5404489fd17720efc5b782c101c609747a242cb98da2baa164c6eb1bf200ac92b8ae3056f3fd44fe42b58da21b5c34a80d914b20ad409182b714e64d1c52989a926a6245c15e925714cd0af635686af26261bdc8f842b78da20ad409189a914720b0430d80d92412293215ac6d1056a185453942b58da229640448fcd21190abe8488916855b426c74484dc807300e457c40898da2447c8ce86d1223e0ab47ce808b0dae0222156c6d119710aae2888448854f31049b69216833b2cc41108a28823b1c0c239870080e308f4160868d00e2471c34b864523e6180c34a864f0c360dac5e7819d20520cb4001811c80e3038c15391c70c9e01c2071c23d06f60b042d782ab085647dc8e386970c8a114ca14931301c609b4146804705821914a14826d051a47cc1ff93c3202a22ec5f39245102a15041528da4855708f41bd82c105564e2480a8bd2855708f416080ed238e1a5c3228fb923e6000c922832d02390a9e16082a727122f92153c23d06f60b041e885af23ee302c8e386970c8a11d424391f3262630c41ff8c1f234a03542aa939f2701019603282ec853f1b2c40640258d3a1a6401242938a5a14845f342359d4a4bd422f833b05ae0d641ad9205202e03cc0e0823484eb09d495c8292852f1b1432785a3242e02bc2ee4293852e2d641498b5b145e47944e54297a1c618645ae42938c1a09d688f8b5c80fb06fc14b807d0ec607da076c3990085001e00380ec8153001c0544273800e52ea131c0070f29096e00382ea84a7001c8304013800e004a0bcc00702f1093e003947c822f001c08b423b800e418a11cc007174d08d600388648457001c83a4219800e1c42108c0070e1907de003873683b7001c39941d9800e1ce200dc007003506b600390488343447c81441859b520614037419d86b22d320ccc635044a467c23383130ced01d663e807482e328f4528416b8ada2cd2095cbf9047504860ec81db1bad034e375861f01a5045630c897681a7045406980d111fa0884306921712f1045606980bb1a36009a07ec60d14c1034e05d8fef063202ec07e80d300560f4430682652126045454e80c716c504560ad83d1022a0f947e29386822b045416089b300aa27ca08acf4507b61a5a07ec31904d2056c05d86d100560f443069083212614746448ceb028e0efc56a40d381763fbc01580d112f6147418c860d15b2015460b40d19a3602ea046c2d9234100ae05d80d301a200ac88f8bae8057186c0468c130c1e00ac607408da23e27dc110808c81a7034453386c101a21b8453340d18c4641e205dc0d1183e02ec3118bb081a302ec5d8860f00563062060c3b523e502ee07e8c1f01a603f460f860d017603f460f80d11f962b7205dcc1901a203f460f831d14d2030416b80bb17d20f441df8f6d1d821f3a068c0d1183e03f606091d481a303445f480bb01a7186460a40d18c1a4ae460c83bf12fe030456e8147046903060608c150a3648ca060c0c10a3a25fa060c0d101822b72068c51b1f96307a060c0d114d2183405d8c1917d24a9c1bd80c081a3447c60f40bb8176307c5348ee513f102ee3118a6917620e1c2e4822113f102e614282891da502ce37b863a8133188c18f4097988a000c61240958cd601c2048c2d91f62120c11e837b0f92470c348406f80de2542044d1e50d2901be048899b00de02244cc8171120d024604489990122241c4ca82c125f605aa048c9070112266430192f30d2902260b58027012202244b385af0456085c11e837b0c2a266c8f3861b12bd022607280270122039404480270b5e025484d8217047a37941bd8a7d01a502562d7802720ba47da049c21701c502260b58027206a009c805800701262644044899f0a6a009c3fb8971025e04cc04a8907012e026419980b3133231ac8e9909b033208643aa861b0e1e04ac1be90128167241c92785f50c8a471c4cd4099920e009c16c8089133e496c89b85f51331025e00180d6812b02244cf800301262644483861513364aac7e24093804e024c81a80e4812716fc0138995047102260b580270112266c30a8091932a426a044cdaf120d) (ReplayFast.packedGroup 6 0xab20c5c185116227949228b4c81f71bac4f2909b044203ea0c2c9e5149a18540788221149505962d3829e82871914683411fa23e2fd468d860d223e2fd431192b9158e05144b58bf100c646bc84183bf0a3a051c02a8e2c81c7188426840b18cf248da052d4ab1692032c252824481272abc5ce859b08da06cc22240898ce223e40018e9b136d01de33384a32152066c168818e803716ac2d481970035018e0318089009e000c368901b27861b4436b869500ee29cc2d186d914361aec35582dd145101de36886151472048c30d89a9149a024c0714063a036047c04480a5009e000c031823d22c2186c956807680c7029430d804f014a185408f86d10452018c36c825f04c2050c7fd80cb01be12cc0588165148240c20b2c12d02624fec0374143811202940278615023e000c62a942908361bdc680411f814a186c02780a501121b4400193c300c6047c0378a7d026241cc11e837b09c1047e0278089014a52ac08f86f70cf219ec0b281430b350596044811f009e19ec05294ab14422aba08fc04f014a022400186d90d5a18f48f9811f1fba173c94e825f18ae1c142ca8a98823f029404491f307fe1ab431e826d009e1b4403180030db2047c15887050aaa469456d8b671f862c9a08fc089014a47cc20994ab009e047c0a1c1f503f9047e2cf804e814b022402786ad023e199c31d80a50946104c9f38fc91d35029608f86210149047e7f186d10dae1a54031804f0db2047c57592a70ff62c241bd806f1f6a2b0a08fc063009e000c37583d100561b449e186d70d2a1aec08f849d264e2914037411f85ae047c5848c4111ba2ddc3fd802905d201bc2d485ab026604bc10c920503f241b42cc8a050aaa2054451901f2049047e7258bda8167447c3fd806e814b0514368811f00c5022636c911f0112013c00186d127861b5c34a86bb01661a340a18a39014a471c4d44143a23e1a54164814300522baa0a1d11f0d2a0b247258003223e1bac3718adb0c8e4bdc9538ac306f618aa059c6d10dae1b6402780630006447c9e180890286059434a82c90166128c0c2814520ce2bac16b850f250240bc9b7806e830b018c36886d9223e02240b286210165059688f8a73055e048a0a1d11f0da202240a18c4f188217dc95a41438da2447c04480630c42051408fca9b202902ce6208afd1fea2832044c6150da21b5c34a8089189e169c368804f0c2a000c09186d70d2a4f0c36c8c0115f9022604480b3023e013c36886d70d2a4a8c1ff839d1bb2279208fc6d1141502ce04486d114161b44027800327861b5c34a86d90d76000c059811f15b64bdc561411f8b4e00a2059c6470006047c53340898da21b5c34a861501120294059411fa4ea294a059d1c71471022602786d10dae1a5436c86eb01121b8c32391c71551022602780030da24f0c36b86950db20b5c94c8b8314f64912031c0630c2a1b4480d8c0713de1b645668275058252545914063809e000c36886d90dae1aec80d8695278629645668e4b17e9013e0278089239d013e04486d10db21b5c35686af056a02cc0278411057a050c10e81650476062c34694050d2a30ac61e861b17924a4c031848725d640547d2855506f612dc72b854b0a9a173c0828415243e089c12f811f030908ee0b28143056a1b4436b86950d7612f47254165843a0ad40a182d70166013c15e86d10dae1a540058c031c4e2e8c30d8bf5242e088c0b2421d856a1b4410e8c070c2a2fd4591927913dd0876059804f057a0224368821d189e404c30a8c3d070e464a10ec2b50286062e36886d710da1a520a1c0b3009e14d415a86d10db22b3401c86d10dae1a542d386d9097a1aec8858a94809f1b4404486d9009e2b345618f4d15d6186c9718ab8809f1b44044804f00162f640a18f4d1849050e368804f17b2002c30d92e31771013e368804f02861b5c5e986950c422e8c6d1861517e9050e02786150286087436886d70d2a12f415a82d703160e2494c8be0843b050c02786d70d5a199c31d944f0c421b4436b869501120eac0a28a9b1f36368c5ef41438da20ad402782d70dae1a5404486ad0286199c31d944f0c420eac0a28a9b23f5050e25e8695253230f2027c2b505ae02cc0448143009e12f436882d70dae1a5435d821d04763d34620423b897a0b5c29a934711ba2cc426e9031268a1aac1c5837f025e16ac10c906d286232345bb421da4322f6a027c6d117ea2f4c36880890dae1a5415a8c070906168c45d86bb0d22194c3289219268a4a3c2e292a723361314261855d009e0874079823a82871b4436b86950286301c15b8c031c4e186c5d142b78dae1b44044814317a6301c241861b17fa43dc92841438286062e0449012828712f415a82d70da21b5c34a86ad06f6050c94c8be10c364a745c990f72165050e1bd82b501121b441c18143047a186c257902904be3dda0a1c6d1097a0b5c36b86952532186c5e440b382861b449e180890db202cc5668ac31f262ae426e83890c362baa059c6bb0da21b5c34a82b52786392c0c581430da202240598be717ea2f4c2ab928f0c2a301a059c1430da21bac059802b25c62f5a059c18b056a0b5c0a186d127861b5c34a80890d761ab42ab80b317b6097415b866722de18ea15bd28f1881097616486aa81671b4415a82d702864f0c36b869501121aec059861b0d56)) (q (ReplayFast.packedGroup 6 0xc740398fef013218349b886d100ce2cbc385856d0aaa097c13480710fde09545db945904ca18641bd8003005607ec59a807f07561db404284eb00ba1acc11680e90a3a0152074c027035e08844b290ff131901fe0398fef013218349b886d100ce000c597870b0ada07ec59a8d9900e209a412f826506f64a6c0d992bf03620384313829100fe1fbc28e8cc91036057c074912680ab332440d90e719fa0154057407f9fde097c134809900e21fbc12a8bb704ca183430f8619004e01fc0d78c5b04420f944a58fc5131d053650080c7136905260a6890080ff10ac10180711992206c144814d029101ce7f780990c32167c114844104ca097c00186d1094a125c2cc856f166a36647ee84750c1a4dc4134861f00fe059c09681eb00e6079448b89a704ee268a0b3c1b7060e09c427588a480ff3fbc132825f0b3236642b7809900e209a430686190b0218fc3208c6523461acc7ff84eb025a01fc0398167077e206203fc07f004d08a67f780990c32167c30f83ab28be43b425980ff04521f7c27542298c321b447f78099010906be48092a71205059e558807500e60b1c7628e0702ce327209fc003005502ae85080c2801f188c007403d950a0b6459e400f8bda0e6c2788621001e0e6c8bd8245094206bc017813f0272331c096803d207a00ac581911f00de0c7c0558e311c4208a428f82c1230902ae03780ab20ca402c80e8a1a835f0e6ca0383a4827b4cf406c40a5844a447c18f8e3e801f447c1cd940722f60294909849d18e213a41d282df035e1abc0078241168a167415690cb03c20c52052c297073645ec03d8623280e0294250861b09d2484c1d284bb0d5e1acc0078241055e11d424f860f0d2a04f48d8871303be1c1c32282a6827b00ac09e910919f50abe90981b513a50ab61cd82690c850a9e34882a6852f0e6c2788245836a0e6c4e98f43088d003e265800f099a1abc1cd927f027e501c461825f04aa0914389400f873612841cd927f0d663294007842501c2090413c94a70e2509161cd904f280e082a11dc77708c6492208acbd500e1034e14193988177199c37f40319ff60062015c0310c3200ac05d829716c902ee0158b61006202ec3068b62817700c406980bb05a603f686b8070805700ac07e82af14bd03f6015803101fa00ac018861f14ca034c05d8ddf00560cd451140d18c92245a015c02b006203440698235017500ae018802b1f9603440158031022a187c56c411580624d9c08a8ad10062034c15e41158062034c05d8cf10c3e18342aa8ad9260e2b52068c2af01a20454018861f000e3042068c02b01a200c208ac0310c320ad2015c23b005600c417182ad022a0ad42ff8244822b00ac08a82d70676408a122c03105ba0912171c297047600c47fa82ad0c1a08ec0158ad905bb326c56a42b5855a2b4a11dc02b056a27cc14b89f51bbe0cd44e1402b806202ec06982ad04760abc08a80bb0056147401880d31fde183402a8c0e822b00c408a933b11f90b4e3118030856b183401842af8c3200c2156d2b900610a5e30f8030852719cc2fd4031a23e00c20edc72703b508dea5185c68063299c0188297182501461c281fc80632c9c02880bb16ce185460e803117ae08dc24080710c024e2c34a423793ee185460e8fc516cd01464fb8615183a2d9c160803117ae1bac9c4802a8063014411b8031183627dc593864916ce0cd492d86a30de108de1568c130c362c9c1568c130b5e08dc2e782172136299a11bc2ad18260e8c5f3837b202a01c2052c495046d00c60188051856a3072018c03105a63032018cb2700a202ec46289f7055e307405283a30b66173c0188b67042e27041608adb25f62d2460d40a5817627dc5338c1323ca3fdc34a89d91835014653380a500de2f9c098802b07a2014426f40a5814a00ac60682b5183a121c14980bb00c627dc5b3924525fe2b042c540a58176018c46281f9014a30740c7c4a3297241c40cd818f019626dc0448c96814b02ec59389f714ce0b7456d92791826029404a8c1a85c319ac34a42dd964e27dc4e08b6685a3120403842cb870e01c2122cad30c222b620d6c0f3035908d61228234858b1a5c490835a857b430405d42b7a41601c215acb27055f0abc30a8c12855f27dc93c8a66855b299c14bd33b13ed08ee30c8ad284531464616421d87be01c20fec62100e1076626d900a832f07841a9418b96aa3e720b8cb3d1676192459c40f181e2195c3238c4282bb30cc6628c3481e330fc61d4071831603c458a89df00e2057493c80f10316291a078c17101e207f4114819723ca279a0cbc0f104762024114821d00e2091430f88b1032e193c3498ddf12560b1414b833d20aa0762122c6c50b4600a48fc84ff25e908ee07891e5045308740fe8a4f134201c430f8c9b116108764e4817101e2479451641fda0f201c20cbc5a30c9e1b142ed845b260d062e3068070830b12f49a541718c3201c20a2c17101b103ee7e085e30b6a1982038d11f00e22932003c3bd000d01c6038887901e101c64f281851162292c10b80fb169a01c45e48095163103ee58c80fb179e051430189e5030a22c45a68695032e2f2484d8217031620520facb5f23ed065e4f281850cd622c20c5c0fb179e062c4d786d9028a27940c288b1169a22a42d7823d23ee0e9c5d180a50d723f145dc84bb0b12) (q (ReplayFast.packedGroup 6 0x33fa1bed11f188d0dde88f93b886e7447c9d74371a23e20fa1b7d11f10710db688f885486d7447c40f4363a23e22fa1aad11f11dd0d3e88f88f28693447c5864347a23e2dba1a0d11f170d0cfe88f8bd28653447c5614327a23e27a2192d11f14a50c8e88f8b528643447c5f1431ba23e22b218ad11f14710c4e88f8a288623447c50d430ba23e2962184d11f17050c1e88f8aa88603447c56642ffa23e27ba17ed11f14190bee88f89fc85eb447c4e842f1a23e282a175d11f141d0b8e88f882285c3447c61642dfa23e2b8a16ed11f17110b4e88f8c52859b447c5f242c9a23e2cf2163d11f18610afe88f8afe857b447c60542b7a23e2ce215ad11f16390abe88f89c4855b447c59d42a7a23e2a5214cd11f16450a5e88f886a8523447c5424263a23e26ea12ed11f15f9091688f89a8845b447c6284229a23e301a105d11f05ae4ca403b414fa23e2e0c88f820b0c2a313c5058b390582053ca4a8af88417447c59c8917141649e403b414f829e447c0018c2b14161854627861b056d053e88f8b390db208a4105832d1856282c30a8c4f05824b2c03783170db21eb4381811d1a1a053c2bb4229a23e245c00186150056282c62782c1248a402c196812d102a08a40f18191064247b40db4229a4da1c0a105c20b223e245c84d8a0b0c2a088403b420ba23e313c9228a0a83ef447c5068a0b0c92283a068d11f150a0344091415d874e48c2021c397008503c6078815c83cb10ec8fe41d7894637820e5c4c9005506d60ed80a680fb03cc03e418f87963f04332418b87fe05ae2a5802a82cf19b4015414986660d6c0dd8326826f0afca0f40e98eea400447c80030bf22abc0a440c7899249bc4338e170bd60dec55680e90b85027e26488671b4e06d4253409785de2a2458f408d870601c2044c50f00e101de03b8097005631140638b3080ef2cc4502809f16ee1bac03b808918820b040468293029a04dc36c949515d505360078624811b0224620809f140a025c046806f16ee238461e8d0515d61b6409b82e10eea17e42528149815a4afa09bcb77140a0b040a683588113025c015809f098202340378b7711c204dc61e8d0515d61b642c688f90ce252e42aa80e11fae02245ed4137813e034c04b8b7714e648fc575832f02d5034e33384a321523784167885101623a6a04fc08d00de025c01581371849023604680d316610236470808d000607e45d58063031e018c5028b771882491494a8166811b025c04f808d005630940a4800f0c0e01c47cf8694829300ac5fa8063097e02ec2aa8149221246520a4c0630bde43f4a33408d966229cc61e814900c6281404f808d0c120b2434a4149801e00ac612855702921a54038877b0c12121c620416d9f7e00aa0a4cc3d098205249aa8c251d7a01c40b683c1262a003c0c5416d88561b2c61288dd1d7a01c40078bf5031645d4809941d009a098c16d8a7282931b2c260825c812f025c0e58149188a2cc45bb816d065e371c57540978292311404f8149166229cc04b85550c12188434a80710a2a40bc25e903517e9072e196816d94e62cc45bb816b85b20d6484d8325050628120a4cb310d8e2ddc19a86f30ac615845bb83350d8e29cc46e835b06b21bc4079829903ee41b48508a730a6a50c4805407796ee311453982d917ea160404b806311c201dc196832f0e061c045758645250205240b385ef136e3baa0b3ca05238e310203bca7316ee238450292452776310461e94b900ee239a085ced52135034e5028b7702ce034c5398c4505b2426c085922f06b1042e36c832d029a31045df810a82cf2ddc5758a7302bf228c84d40d38dd6281453982d921362ddc54880d306b105361968bdb140a2ddc40a81e30e02191497f84750906167c6124149940a2f6c5bb832f15d61b641998331065a237438086450216310440a92ff0292121423b8252821717bc81f8c3d1e16042a0a4c2c102d9027e5028c41013e2cc209bc5570a324be45bb40e98b422eb2063cd0916ed027e5bb82c1248a52541968aeb23ae1eb2039c58f214101767b28f5f0a6e39f202ac0551a36057c0748fef00ba188c038861f0c1a0c6413281e5013201cc0b380ff029901ce50389b9018e241202ec15f04520794346805d094a301424e80711a36057c7f786d1026e40dc30c860d210609540a6809f00e62004063881880e7057c24e807103960a5425280731a3603a400186d1059a2bb40da8c5912ba2bb4105851d1da229243eb8f150c4e449a04fc149004d01ce368809f00e505360af813701d21b440b3816b013601ce03f85e680bb18643468d1b02be03a47f78003005608b4322902120be42242b686230c1a0c64132825503ca0174038809901fe042409b81cb02ce01cc0138901120645f447b4073829a2bb44ae812d00e6368c0eb89b0845b49ac0af822981320796311806682d705ac0f2822905063b841ee8ee284533c941ee8a4883cb05ac1f183d714920a0c773416b83ca05ac1418cc307aa33020f2cca9050632fa0b3c13702ce0794654828918c107960b5828918d20f54631416b99560f54657416782ce0f8c1eb91d91dcd059e6bf83dd1dc20a246be415f84d23fba074c25f1fdd026617a83fd00e101fe001856f02d501ce873851d0fad019e306909280bb3fbc36886230c1a09a403884b3235e0bd202acfef0632) (ReplayFast.packedGroup 6 0x86c3288485027e13a40c9800c8163011c1928123048a0b04058919b01b102c609f829324e2042a023c3150b7e0ea40fa80b102160914023813f0982048c335819b029b1b5c1ce40b1801e0ee405883c71d3e05321d4c123065709141488daf062907d6122804700c604fc260831503370914023813f0336155429d83ff03ea1914950856d0ade0dc403f80e11a0e0c4441a91a7021507d68e381228337048c1f391c681270914023812306e20cac2aa81f500c61bfc38186450572024c18a937f033507d6122837107520ee42d781f48753048c04a810a874319ac1ce432b874e09140238123024e0cac085839b24c90cae09f84c100c60ee42d7832b07fe450c875803306650cae29d813e8507072c36d832b064a1824141432b8b6a0b5616790ea8507072c2dc837105aa03641418077075213a2141c12303961b6c2da837106560ffc14187c9171e0e84071432b839643aa16ac1cb0b6a1b6c35c82d5027e0a44214816b05ca15540c8832b0d8e09b494386ee88530dc40e58283162e2e3a045c2590616022c86a816c84b30c2c6df808d09b9076680581d9025a096421c441d811a1072050c0a105c9108e2118598884f471c06384258c9e0e72211d0ed068510861c48236826b156471e813519320ffc9064205840a0a0c172441f83421a5a20ec36901a9106e15e82750452001c18044198c8e0e9a20ad1f3021510460318700881f0b4c16e8d9524891036301803e88173d9c1eb8f708813048c1688324880f0c8432482cc880313c42cf85991fbe51a457643fd9ae23cd41448edc87f711040db43f98396445a1fbcfbf05c10b1e0e584ea81a3157c2ab82c680a30c9430a805100ed02ee06880ba87e7072c0b543f18c0201da1f3c64526821c12142d2a7073907f609f80d90006048c2aa81fc844719e414282231fc90f96307839c80e30f9c03843d387a601c21f1c47b00e10f661ec807087c3122c03843d787ae01c21edc3db00e10f761ee807087bf0f8403843d587c601c21e0c52900e10efe243807087670f5403843a387ca01c21c3c51d00e10e161df807086eb145403843698a4201c21a1c5350afd0cce29a84d285f314d4820402b8a9a00aa178c54f00550b962a8802a859f10640154285883a00aa141c41f005509ee2b5802a846315cc01542238ae200aa102c4cf005507a60018a148163037c05841b580aa31220b9c3690409047e08f8bf680f738e45d0404782e6011c09180d9036a00ac03d808b0616404c1bd84b90a4e11d43598f750d2106d609180d9036a2a0403841b5873a05b400792a706f60c2c25f80d9011626920b9c60f00e21b5c09180d902e636fc53f417381b2011c0da82910246003c0b98070836b003c038812300f62a04015407b905a01ec1ce837b07464a9c03b40478446048c085864d0c960e6c18980d908560dbc18a82c105160a340239245102a0ccc0f481b484470e6c0858123062602ec06c933300ee088c9af839d114e18042aa80711b7e40ea111c00f04334cd403840bb8736042c10c810b0736180c05d42198c4e03449af839c83fb022c94741c7848e183c0e3416d8c3601da069cc9b0739031e11091c70c8a526c1368fba8173034c05c8d5b0506359a05cc0b91e2d027e8e0839c805301c437c8a8b0fb626fa001c61f000500968018218800718241ce861500ee000c05e92a6800718241ce861500ee031c185880b03fa00a41b88025000603643388443013e0ffc0b640c78c2a01dc1118221055e0bfc6f880290c2a01dc11182210c4201c400182fb03fa18241ce86d9018e3e7c01542238c120ecc1ce41fd8c2a01dc304839d07be045e19291e5064d038e1c2807081774ccc03b404f86ea0f22014c61f000600a40859269022e17d402786ad017617bc53b86210ae62e7c92f8bd1274d013e2fa8003284a013c9ed827b01c6497a027c6670c7617d430a800303fa17bc0278621226107f6a1282790cce18ec2fa86a90df64344a3741178052042c30486211c32199c0018827022e1a7c17282cf192e013c275813b130e282208bc0290216462c7ee80290216209c00184e900c6325c63d80ba817b0e1c0fe402985e2185403b828505b200a4994826280530bc4142861500ee18241ce85a700061a3410580bd05ea0bec36682d9078200a484d949524c208c411181e905f23f0c1a181170f110bc618982af1fee0bc21f4c2d905ae0a9a1e0c2af05b2098c05e82f6850b0c441898245106a0c52069ced31a960a1476b40ab81560362001c3e90006034c1e043e980aa185403b83e907db0c9419392790569034e1f480030056015430a807701a60c9491f84c10652239c02a86d707d7390c1ce43e980aa0f7e3048621073a185403b83d19b4601c21e0cb010366103a1ddc32504420c9a1d9c615242e01da184c47f00e10bc630a8076856f01dc1c592b4833f067c015422d85824e24038414f8c120e72085c2f1056e053c184822d066a0d640858916876308841d6c60300ed0e9e301839c80ef447c03b403da23e00f20b8d11f02e100e688f8038833b447c0ce4095a23e0252037d11f00dd02fe88f80be807f447c01f40bda23e02f205ad11f0169011688f80448083447c020439da23e1a521cdd11f27a50e5e88f8bfc872b447c9f44391a23e4db21c7d11f22890e2e88f8a9a8707447c592437fa23e))))) (q (q (q (ReplayFast.packedGroup 6 0x114c0ed416d9f76098a0b2d09b04c600fc42b9428829b042c19792051f8649f409b9245009609b4878949907d5050e05880d7002e050c01c832f22aa48147e1927d06b20d6ca1887572445050e06b80b102ca0e741d680b101ae16948ee818504c5035e058809506920ab406b82a702860abc0a6810b240a067430192f307390536157814d018f031c1d6414d855e01cc0ad82a7052e0e748f280770c360d648e38697066e0ce432883bf07c2094c1af414385820aba06bc349054e001c16440b181620c4a05ec6c90de2191432494851456042a058c31506220254091832f248a091204ac0b1012a12f426e8621011102d603b8349062a02ce84d822105e9025604a80b185320c2c17f86150335028e19a93c71b3e1bcc0f1936501b1025630a80bd00ed02460688ab31f5101fe1678cfa80e701bc00180730166002c11482ff267e09d2039c0730b3e11d42cc856f00fe024493e9031000608a417f801706c609d418087f302864bfa048c06f000604c405a822904ea491497f832d0c8a1042045c3db07be378c0b98ddc80e701bc00187fb00e608a203fc06f002e000c06b853114fa144c945807383c609d440a82fe802f022c03f80730162005c28c8194802f01bc03f80730162022c24180170e4242ec0f18191027645ec0d481b6811701fc03980170162072c04583ff02d60b942aa8231251e0de428c806e8117005c03f80730162072c274837b0f9101ce19180b100e60b04193407380fe01cc2c0800303421a5c058407387520c9416c82e70c360eec03b401780fe160400b8073067e0aac8094073812a05b400b833f01160ea416c82e909b2426c04a85c10d56183c365839c802f01fc05884830146005c1d4807f011601cc0588483012a0534048810a814701fc03980b10906025413a80a30216053621a840307124a8c1c640a384ea0ea403f808b01620246048838100ed01ce1d4808b012a01fc058807304ea4d1c03b8091029901ce03f80b10906022c1d4806300e61554947942703c6028c0c581d8814702c403f8483002f01fc03180b1002e0bfa039c07f0162120c1d4808b05b2018c174812d00e6064417883ff086e028c0db81e3058901ce1d4807f0116018c03980b083170644039408b80fe1604192830b097a022a04ac07f0b0202c404a83250616096420e808d097607f40c587c8812b064c08582b7075201fc2c080b1000606840c9810b034a09dc04a82fe84ef0da40469012834b0cfc1b4829b04ee0e9a0c9c3a900fe064c19f909b06d2085c0d2829b80ee0e2c35241a580fe0da411e837b2025064e03f80b10752024403f800301620e2c3e48e1b0c4902c603f85810752000c190812305b20b9c10b80b1045237dc7a6901300ee0dec046823d029b18040858165073902c6058800302460ea4092c2d9022f0fe417440b180fe1604001812306420fdc2018193021501fe001807f05c20c84058812d034a01bc03f800306820ea4682825d00fe000c170813f0982048c19083550752426c10b8391024a01da058c00300fe0ea4805812280ff01fc08583a9022e0bec058809500ed045e085813f022e0b8c193840325460e7436b829b1f79045e0a6813f02160ea413791d327760cb408b8fd10c5e0c6c19184050662477c40a94391b49053618a813f02160c94201839b048a18bc922832d022f1914323814d0e0102c606c8ff705f50036001800d062901fe03f83a900060c540068077048a186c2048fc480ff01fc17d8347016201dc11091e5240a0e7433982de81630bec16080030c36107a03fc117075202c403f83228163045c20082c129560ea4805909b292a04b410b861b045a02c4194440187520c9c03fc07f07e31a44149c61b05a1045e1d4807705260e748f28117254e402c584837b025a13c417f43e78c3608b21d4c00307520ab4157834901863dfc15a43a986260ad41578003055a0d24922832d102a078c11683a9053210443fd864500de4bfc23a8a4487532eac30d806f00ee31fc200438d87e20e721c0c38916121f2470d839c823b19cc1ce405ba3660474559402b80561e2c02d437387ba3b0a1b7cca319420f6464e423b9f8208ec2214289806616e40aa405b80b60f6c7b78e7f0a6e3da211dc23b095d0a1e17292ef00550936910839c84370bf41df82fa83eb44bc2744015873a08941bf824d08160052022c10b048a0dcc0229332834b069409f82ad017e0d0409182fd21363b541ac41a5885607d45d581a483eb07d45d5822883eb07e40fa81910b3e10ac0fc812d036e028c23a9489225608f479c807683eb12fc9fc853c834b042c114812d055a0c8420181f9234a3f3c2aa8191036e0bf4938826f0b3601dc318912b29123aea0c9c19300ee4cec17e419386820bf40c982ad0146426c8058289050e04b48e992bb06bd066e93c807683270ab417083210326426c93384388327186c1844129863e2cca092c2d90856180c1ce86cb01624a5c08540b18db204fc5a485af047a032c06681fb17322ed43208f11004600cc09481a480ff01fc20c810a80ff10ac09f864505b247cca1491f5119202c42608e9f024a01fc1ce8bab063e174c00040b18db21eb437f90d128cd01fe208806317a201fc37f400d808e0c94091824506de0b04058839d1efe2c249539217238e1a5c49580d906160dec1c0838d085a) (ReplayFast.packedGroup 6 0x10247e28122808f02d40088045008e0c9c6d78320808f01dc031807701c6001c5d5806f01460b441c38070808b004403b82af056a038c8b94011801a01dc00880bf00e6011414883130d8e011c0eb934920e10116006801100ee01140a780ba80e700440068291062a0c4c3f480d88023001c007800d00e602cc1dc80c3013e02441e5823b0022454a048c00d01a22acc0518f6f0122261c18b8d95069a3e3204fc09f014e11cc12540c3816601cc00680070186029c334824a8187001c00780b30772063c03980a3001a2acc0688f6f0122261c09d91e109e21acc0f282691f4e0e8c67640b381ae01cc0598007001e042c03b80a3000e03a4157819d01860dd428281cb224613a2074c3351e460cd400381cb09d20dec12180931089035e006803d80ee00f499482ea80e7035c03980e781a6426a039c0d701660cd40cd86c7216e0aec039810b01ce485417e40738166035c85b82bb0d8e0cd403980e7a50642a2039c0b301ae066c363833505fa426c37886450c9e01cc1ce82cf038e2a5c20640d7855e035c00682c9016601dc15691c7084e05c206bc0d703662c0206bc00717560abc0ce800f00de0e1c05187771b823db2063c0d700ed02ce1a480b300ed028e03b80a32676031a06bd2170739035636386f30aaa157c0b340c7814600340038041055e0bac79181248147091403b800d000e0a4418a837106260cd40638bab1e46072c051839309d20dec142806f05220c4c18a8335051216e41a681290621028e0068291000e0c4c18a833501463c8c0638bab070a0e7406a82830c1202ea06ac32500ee038c037800d05220c4c18a8335069a0c4418f8f4f028e4ffc0aa8e28814701dc00380c7175601bc00682910d8e0c4c18a80470946028a063c00d05220c4c18a8335000e031c03b40d3801a0bac03b82210521031e79190a7039604f205fc291062a0cd4189400d8006001c00b800f0c4a001c00b800f000601dc4ec800d021602fc7fb82fb04360dd4653800703963a8a05fc077000e005c4ec810b001a2eac037887101d23fdc17a82af1a0a098a006c0170006003205ecfd70215029e0e582cf00f2027e16783f2812b132c27440938ab60bea006c00d062501ce322864f013d018e1c8909a80730da400dc2cb0d49001e003801700360b2401c909b052100e6003801700360b7401c82cd05d60a4411083e700ed006e031801b007201cc0858093055e0bfc12282d905d2426c099810f25120252049c01b000e0c9a039c01b000e0c9c0398077007219242ec40738072006c00383270c920fc2031c2f50037006c003832300720c54021c3492136088403b861b05a2180c126401b8072006c00382c106b20cd41bb82b505820d6419a83e700ee0674210401b807236bc18940078072001c00d832b0086024c2d7801b05b2001c01c909b042e01cc6f287fb014e0b741a782eb0292205409b8062814f006c03980430126426c10b823d06f616bc6f2900b009616fc16c8627007202546d783952025025617a813721e24e62049c01b05b2010c00380770126088417f82eb05ea02f408782cb0b85024e84d801a80e7006c0038039057a09d46d782fe8087042c00d800700720254021826f017601cc04982dd07623eea049c0930b4a0eb2049c01b007219242f840738742042a021c10b000e0254175804103ee1d2400d82ff000e0bac12282d90c0601dc25e86c71681006e003809500720abc00d8171238e0d2200dc2af06920c4c06380d30591001e01c800705de006c1a4831300e6056c14c86eb055e0b0414b83130856491440a81bf00860674301861b073a24ac031cfc501ea0efc1f18252808706fc176828b051e04cc14e80e7014e0d143c787248037025400d800d801a024c03b401ba13601cc0318039000e025410b801b06c609d417f822105820c5c03b80430c06186c1ce928d072e3cc43358251021619fc2d78ea9210e057422286b906660b3a00dc2170072006c17a822100ee180c30d839d0cd60354085401b8072001c00d87eb2489006e003900b025e04cc05f801b00ee0b2c953811d071d006e1b585bf0c060e7400d829e817f0b6430d80bd80ee183c7a0839c8073025415680950246426c04a803902460b4c0398229000e0e4403b861b0c060e7400b8317251a02c60448065870a3db201cc095024602541a086eb055a02fc15682d92732426c9f282fc800f02c404a80eb083603ac6ca809501ae02c405e8007027e0972003c09501620fa406b80eb1b2a02f400382bf04c60b0492d810b0ff60d749c593e1073a06ec0a1842b0072103409a80648287035c04a80b107d203ac6ca8007057e098c92d810b065236d40a140079b2a02f4003840f05d502f61a0830705ba1b2405e84250de1050e378864522c609b4a148fb700ed03ae06b80b1012a03ac12e8341027f057c17e40eb81ae02c4075827506020bfc1608fc31fea09b41c1807723ae50a2075c0eb05ea02c40758307041603ac06b80b10286042c30d813f042e035611e837b01aa4a44809413f8162426c06b40d5827e0e5406a414385ea19ac1ce8ff7075903ae05880d707d2050c25f80eb029a4a641ce860300ee16949a5414d84c609bc7dd866b074e00fa075c4bf0162005c215810b029a0db40b2826d23a6458c0e2833102da098c160821f051a3f148e380eb014e)) (q (ReplayFast.packedGroup 6 0xf40ac80dd01ae037c1a894b1025300a441d412799420dcc7644125a796165a091ca8b059626fa090c46f00ab0f3c8a58094800f0154003406780ce001a08ec611000d04660908006822707bc003403b8076001a087c1b5000d042e668800681f72cbc00340f39ca2001a078d093000d03b6688800681d7344c00340e99fde001a073d331000d035e82f800681a71b9c00340d18daa001a057c6d3000d02a63688006814b0c74003409b9bda33cc7c88dc91c8d01365088a1e8097072c0fa82c6806b0dd45b68b69018e2a7c5b586c90149004e0038623000e18347bb8013006a03446694035800e004c7f782570002098476e804b05de0f341e580dd17f200d40ac8d8a8097001c00980c31fde187c025809b1ef60a8c44283cd01ba4dc47b0861904ce007479a804d19fa35c204dc4710d11013604d80d3010e03ea025c0df0799007607882cb082d004e0038f7701a63dac1ee83b319a63d841338f3501ae186412b826119c6000476e8f730026007405780e71eaa0ae41588f7b1e3e43a42eb87ca803b001c7b58f7707ba334c069861904ae098476e83b31ec2338c7b9801301b60d9c0008203005a099c79a82ef003a3ac40ac80f3000238bc6c581bd0572096c7bd401d8002080c036817702fa38bc6c58dd302220ae402582111ef61dbc00e4013800e3ddc1ee8cd31fde034c07582ef002605dc0268d8a8027001c07582ef1eee0f7466982671e6a00047f780d31d6203a4079845504060a54036822f1eaa004c054801d0d2103ae0038f7707ba334c1338f3500020a547f780d3015e1dc40738f5501d63ac4079820f03720d42075c17701d313ec71740e786ce0a5400980f31d6205dc0be8e2f02f2374a009d0550ee211541078013037e38bc0bb8eb081af001c7bb83dd19a63fbc30f82671aca35c479a806d01a6098476e83fd04ae000414a820321ce33f4442801d07863dec112862701ae0acc15c8f1f1eaa081c19c875081af0bbc00082950d12483c5fc8f791eaa362c0e68177219e0d5c75840d3800e3fbc7bb803d01a63dac1ee83b319a63d8496f8f0f04ce35c430f825704c218d479a80011dba47247bd40d3807a034c13e8cd281a700f47bb80d187aa4dc47b04051a2d60142063c0070c3e30bc0348c2716e2036446b89ff0442471c160881506b23f1415283e3049e1e4c2e285a30b4a198a061d3711c6d02fe3028006817b0e1468140bb8dd2001a05ac60b000d02ce30b8006814b193c68140a3a572001a050c275046a2b241e88abc813f0c64003409d800e1b4408c933081270b3c111806281231b3432385a7070a176a040c073059501ee16584e480ef187400340738c46001a038c385077e01c2037c0d915c23fd461140698c32001a031d24d095d016e10c8983070a26042d18b7e809b074c1a94049800220847c084f7213d011e56f855b15e90116022804719ba0f547c5404787660f5c67040459f0e336c1ee8f828087332c7ab83dd07aa3d449b88f4e80831c2c02d9135236500fe10683b3273500f63068006804b0dd47b640179f4e3ecc1ee8cf4802b072c172948f195a13a2008c61f000d003600380550b3e517c2114007800e00340088322801b003430a800705ea0d0418a842b002e010c16e4007801a005401f800718ee00f430a8041004a018a020c2af056a08b41564025804a001c01e800d0c2a00fc00a8c770082379c30180070322059c2aa83351c21010600b82cd05d608b4169403f804a00f400a8007001a072c0208615002e00fc0cf8bc70356069c07685cf1e120e7c8f0806f27b201146d4831f04ca180c1818c6f073a4dc41bf8225070a0122022c00d000e09a412b807b0c064ecc18680a4807f009401e8015000e00340e580ed050d0056003800d007e0e6478c812d042e00f430a8017002a070c0224015800e0094006803f007a00540d58f18808b0bb405d4015800e072c0068615002e0b941028f4b04c2003400383990c36180c00a403f800e00941638007004a072c01f8041813a028201fc0070272089c006403d804a003400381cb291d00960088017007a003401f839d0d96009402082d31c8a157c37783ff0c8a47cc1be4041873a005c0068c9b1f8a0a4c166403f802200f400b800d007e157c166861505a63f1430082d0807f130400b853b07fe00fc8e3922505a60b3433280bc807f0ffc00b800d0c8a47cc08590ff0bfa101a01ec017001a0c9c17584c10abe1b1c377853b1fae19141ff8414804b18540064011800e049c006c03d0022157c26086c7016a028c00680771e46342429d853d06760cf40208313033a0bb4282850b022601a41108853046e0b9c0b0804d06ca0b6c012814a8023004400381cb00ee02041f2403d801a00f4148401180220114006804701a22acc05a807707da038c1e885c9073a034c97a803f0c12091c25781a107223c4c21c90e70d2d011e00381cb00ee011c189933d055d011e00381cb09d20dec0088045016a01dc95385c30b920e7435080d30c120cd437981a107223f140494045801a011c05f804500ee01041108609018d01467e083f2808f01143048045008e0044028828500ed011e006801100ee011c16680e301a608da023c007008e02d406a81911bcd011e003800d00ee0b241898f23055e072c99e404580e6011402380e680e702d40088063848a) (q (ReplayFast.packedGroup 6 0x3d74238846f1eca35ac2c180c6808f3d8c074802317f23d5c01e8073174a1be47b6404381d2008c5fc803101ba033406f807300d200f400881f902ae027c1248043008e3d8c3b98f0f1fd24452023c023006203340398069002203a44b980470026165c1ec83a308de3d747878cce808f3fb42338497075635aa021c1f901d2008c5fc803100e6004402183b3043a25cc0098fed08ce118c7b78f710dda3d42021c02300e600c40748bf900d2048c7ab4031814600c201bc3d907b63352018c037004601cc01e80e917f200c437c8042807704ec9c8403180e640140184037808e01cc01b803b0746087401e80c30046112c06680e91eba333c787900504ce095c0ad81771ba213ac79880010fc638b408880f7052a2fe411581c91ea1011e039803700760e8c01e80c3004603a41778bf90b7a38b4667825728ad00ee009807300223fb401b803d01863dbc05185bd18e500de039803d01863db2014c1dd0a6e3a2a011c02300e6004401481f91cad00a6011815b00e600f4009802902ee05f4133826104ae00dc79b8dd501ee0f347188013007a004407480091eda453c673844f1eae212462f8f20806f004c03983d9007a00a412b8001004605f40bb815b002203a401b914f19ce00ec0298f1d1c5a1d346e8403b807a01cc1e6403780e60f6410e803d0052095c000826104ce008c0be81770106028c0ad806901d20d3401b80c322660f246e78f4f1c563b6c1b08178806f014c15080531c5a3dc46e88f3105e607242298086805300a466a83df07b63d8c89d8f6c805308741d183d9199a44ec667402380e600f400880e9079a02b4011802915f64fc4862896900be033c0e981d1007600dc12488491efa2084023405f80e607fca2880c5007642f405c4029804602b401e8073079a01a407480f3217a07ec1a680290ee63c3c025830502f5008e05680e90046165c7e4834303620b1a011c0a301d23b3c86293f1015a00f403983cd00d2004485e80d70046041c080824904d60264057801700be139c0b580c5074a4ffc5a140d7a18a4fc45d48167002e3c3c55a84f0802f034400b40ad81761abc07f80ac81970f3441d40ad802201cc0848e5701e607c47f6803d079a02b405cc0e9069a01a401e80af0ee60382056c0f301d20d340398069007a02b2057c0e9060a05ec02140ad9e1e04a2053c73b0be612dc230816a810f03dc13940539ea20f647ab4037815a00da025c05300960e8c1ec8cdc80a7337c7c483dd1f2101360268a1d1475012e67083db1f1500de034834d005100ce11283d3043a00747d5402f9d660f64756402b81120dd40054029805200ac7c58f9107a63e1a015c02b1f120ecc7c2402b843a0f647c1402380c6008c13480e88047008c163813b005e018c082802b0b3e00ec01b80cd078e00f4064803302a603e408180cb0afa4de4034804b014e09fc130883b0df202e44d6402380d2018c1348023006313ac35780ba8047035c0968063020a03a4011802f0066033401b915101f211140298cc70056040c06593b3017602bc018808704ae1f641c381ea81af018c27486af04d202ea056c0692961018e05180cd006e00f41e4802b004601a40088063015a0ebc0258099001a12ba056c02b1f8e01a400880630192032c01e8033005e008c05680a901ad02b605680c9005601a409a803302b2033401b803d079204cc097810d04ca08ca097c01100d232b40974133815a111c222837b026504d60528e24802b02a402082c703560052099c0c902b2032c1a585f3107626f495389be825f02b4034801100c60324065834b019a00dc01e83c9008a13a435781cb0082111c8b78b0680c7033401b803d079200cca588099013e018c2574097812e2a24562412586de0e8c1ed8ec4802f005c0928ced07b233da092c3a307b63ea2068c5570abe031a015c1090202033406480cb006e00cc017802301a20f1c01e809900d200441d7802b0152001c05180d7808244fc0e58cc705a900ae01b80d1019a0f1c0808109007a004405180d70c6a07ec86281250176004c35786ad09d618f40d1802a824b097c12a92e701ff06c427540d7a6f203246878011007a18d40848101020e033406587790412084c13580d324b2072c1a1859704fe18ec1ff883b1f7e2c1a068c1090202033401b806929620f1c04c409f80d252c401b8023000e027c05780d101fe0d34014804501ae29142cf81fb011d035e011809f01a2001c1a68069296200dc05780ff005201140928033020a023c00880d71e91049606690ed03f2023a04fc037007a027c07fd1ab0249027e05d809f000e0d34134803d00d252c4070c0290089035e01e806900c6028c0038037235652c435886ad01a6035c06d81f3224a467c2cc8555032e09ec014804504c2095c10a942f1e9e0ffc01f91a504e9035e01e806900c6129401b91ab01ae00bc070823f01a61ab4358803d00d2028c00394b100460d340148045011e09841338cf103f2085440182791e9e00fc00e827501123e5a031c037007a46ac03480d729621cec25b80cb020a028c1a5804500c602a4014406380d2035c25b8105296200dc01e91ab0e76032c051834b008a03fc72b8023017602940a0815115da06dc0bd82f903d20b3c03140d788ce119406b846301ba037c01b802f00460d4409780d1013e0904187412f81ba) (ReplayFast.packedGroup 6 0x51940128d4d0022298c41d4033869a00cc0298055001b16642758271058e0fd400883fb001901561fa834d025a01240008ab1004a07aa029c34d0066166402384f100e601160008044808f519404a8112806700f42ca85bd1076118c02a402f869a00bc01e85970242014a017c02f069a00f42de803300e6030c41d804b176600ee0238f0e806700f427484f1039600ec5598055107500be2cf80d90b3e0d349c6803300ba130401780d5018e2b9405980b50d9e309c90c8c28805f167c017405d8b3e059c017c191005d00ce2aa884500e6031a017ceb50155007e0398033005e028c00f864f004a004401b8069006200b450c892d15d20e141c38ee71e8a3c3411080ee8067028c00f86570c9e1744322805d00e600ca017c0730c8a17443278657003e028c017805d0067030c008803315d1017608e80b301822bda017c6eb0c9e007c0518043069a00440168aa715260cd40174057870a0e1c675402f99ba175c659401f803e00bc3278011146d007e01786eb004a007c039833b028e0e1c1c28508805f1964327865b00ca00bc19d805700d601748fc402f80be390c25d802f00be193c03982cb00de0f04036406f89ca04c4036c0250022253a032cff500bf193c02f806900222dd202ec35b00ba0d6202fc2d70c9e004403480250676408c4c7405d837a06b202bc2d706761b1417b405380e6010c025400183020002024c1750001011e0c18000808709a4000403f81a6000201bc25f000100d60bf8000805300a47d1403184ca0002016c255000100ae16381a302cd005e1e28016804b02940004021824a049a00ec98f04420802009c0410025006e493801b12490066165931c8027000c04984ae8013168c91092a708ea0dec3ee83b70131000603980a300020024009803d002203a400c873b0be600745b58b8106ea1fe200ec0090026004400c873b000200f4a3b803100d203a41c280250c9e00740108105096e119c01a8faa803b00c41c280250c9e0044004801300321cec01e9477003a1f549639181020a13ac25b802b08ce3eaa012c0e900320024009803d28ee00940634019800200c400e806901d202ec35786ad0d7600dc06d859903c2077c00c802d16f2168c2e1837b059613a413a40198aaa00040188009002601a401e801101d22e04551938516f600647028779195a2124274808904e900de05d86bb00020024009803d28ee007403480e9006e1f5407680eb02ae099c13a910d02b6022401f8b8116e622249fc884505961bbc79f8ebf1f36117403e403f800200dc076827501120024009803d28ee019201bc0370042095c0048013020a02ec35d86ad000200c400e803d002203a45c08aa327f24e145bd803f17f2119471940378042095c0048013020a02ec3568001007a51dc018801d002203a40168aab006e00fc2338465009100fe259842300fd00de0488b84805b4fe49834021800200c400e8069007a03a471282a9129a252c07e8952800303a41a680090026007401e9477006e00fc02180011fbe014a000c0090026010c01e9477003a00dc106939b01761abc00084e909d602dc27d90aa8003002400980430022011c05d86ad04ae00f4a3b801d006e083401f806901d200040298cad005a52c470280210332015c0c481ab0df20a046f98f2d1eb6506c1618f1a80af077c07540539e9e3cbc1ab8eaa808f00240098043003a00f4a3b8037041a4e6c01f804709f613d48528e0a808f03a400880090026041400e859901761abc05384b708c21cec0348d0f02b2487c886805c80870024009801d0022010c54c813527ee1cea021c01d006e4e6c0218d4d1b3216644b44043803a4e6c0048013007a51dc10683dd09f6429463c40378576002434b80308067008c5654031807a004405d86af006629e457882d70b6e004401e803315e200c40748c4b06762fec044834d1ead00ce1c280110012004c01e9477006600dc01880e91eda0224604833b069a3d4201bc0b1159500ce05d86af00d20044275812d00662ba450c8853137100ce1c280bb0d5e13a40048013007a51dc00e8ead1eda00cc0ad816f1fbe333a019c0bb0d5e03a401991e1003d00ce05d86af26b900c60048013007a00445be8aa7146e02eca3b86af070a3db4044802fa6ba09d2011c2cb254d002603980a308ea0074034803d002203a4011859f26e200bc00483d907461624667826704ae3cc4000806b006a08340958f6f038200c45fc914f1ee100c6347806f0471002600e803d00464dc401780f5014611d4034801101d23db4036844f006e099c02b826104ae3cdc76f80090c6a023c0168031229e339c7ab939b1e4206fc825403181ba11cc0ac887d1ef9008e0518475003a00f407480231ec63acc1e98f6d079a45dc2388bf91efa16749e28587018d008e0518475003a00f4074821d07b23d741e6917717f21674029401d8146008c06f803d002203a4023837b003a08948cf922900be004a00ec04706f6008c02180e917f200c40398069007a00440198463010e0074041812307663e3a043d22b095d020e00e81231f2d00ce023802301d200c40398069007a0044009805f23b60ed4209803280bf01cc0188043008e020c10e80e900462fe4034803d0022051402f8abf1ead020e04683090015017e16580a10229011e021803100e600ac023405387b2)))) (q (q (ReplayFast.packedGroup 5 0x1cc0518a13002a03640038a3b0d9201a4518801d017e28ca00ec01f017900560008069146209d4040800104ea0094013852500d21a945184013807e4b74381400f931e08d44a7400d82be0392000c06900e6010c0008025002a003400380d924aa009c001800f021e004c04c837b007a00845e581e700e228da00bc0a301be03741a580e6802b019c00040138146000c003809d096d003e00080a3015203341e28013013200f40074013800202a405180c528b2004c0308063167d004e00080a90146001c0648041058d003601e800c801f00040518003000e02a404e873b03da004c342810a801b000403980f100860034007809906f6000405180a9004a420c01b8043002a00a407d8017003a08844ae8200803b06bc7608aec802f000403980f100060094021800d001e00a407d80170146036c0858645000e02a48418f3d025a2bb402d801c802f000c00389fb139a005c50140298002001c05180150152010408b4017877e049a00ac2d705b22a3c8b989aa801f00040518003000e1cec00a400d8002028c0548073008603c4003800d010a51641d782c7008203ec08c940c801b00040518003000e02a42748099039646ec0204001814601cc00680010b0200949c890c5217a003c01e834d0195003e0078069137d003e0008581001a00f400b8097001e1be41ba802b006a030c1638ab3005100ae0008581001a005c04b800f06ea00f437c9391218a0f34014802a802f005c012800102f61464006803d0b024e448a590c500e600ac37c802981a23ea200bc00d002e00d42784017885600042c0800d007a4e4403986f90612038c4c483cd1f31003603980010b020d34006801700522acc0228eb4805300042c0834d03960b1c02880430096014c0d58166802f003400b82c700a20124021802c802f010c00083750aae1604559800d1d9600a46f7803f19ee05a40bd8187243e343c06480dd002e0fec258402980020dd402480431c9233dc0b18054801b00fc000858109d21adc0e5804315660dd42ab8cf71f420f7c1eb8fb30e9e3ea2000c02f160e00a42cf8599008e01cc0068049000200b6012803d006200b40bd89bd0df20e1c03a80571d8a39044728f0c805301cc0d8802f160e00ec2ca8475007a030c37c82c709e213ac08d803300520e1c02ac02502f500ee01e802f160e030c37c89bd0b7a165c7e481b1058e13c41a180cd007600941a6817b070e015c04d8591011500ce0e793f2801b0034278402f869a00bc019805500ba0124415405d801e0fbc03b8d8f10750156022802e80a711942f9931700f101161a6803f00a613a427886b70e9e0112029c033069a) (ReplayFast.packedGroup 4 0x3c039806901460094004801b002a0024006807300d2009401183bd12950056000800900d2028c012801300b225ac11088fa8013003402180090026003400f8069002a028c9c58ea5151d00560008069014609d49938aa0801b003c0398013002a0004034811f004a004c00687fb12950036000801300d2047c9a1806901460094493800d1201005600080a3004a008c13a801500160efc7e2859303ce23ea00ac001000e005c7fa8ace801f00440398013002a0f041b4800f003a008c03480251302001c4c9401d80e600541e0806901460094011894b077a249a007c06901460094009892d130a001c007899c802b00040088069014600545f98acb1fea27b200ac00100d2005408f91e5000224c400bc001000e27c200ac00104ea010c03480a300120ef45634013807a005c000801300e6295c01283c1004d004e00986eb002a028c008803d006201341a68f3b002e268c1608a78802f004c37580a3009a007c8224013800201cc0128069004e004c06c800714ea296c1e082cb0039004e0008011004a009c021803d014600fc03980150b0214bc0f38021002e013c0098a1924c2289a009c0170b020efc0098bd1236e12dc0934021800201cc0348a750072296a00ec0010d4a296a00ac01501b2001c51d801d146e00f40ea8a32803b)) (q (ReplayFast.packedGroup 3 0x4c72006c039292d0016051802500260024002898b264e2b9a002c025002600241658005031a24a2002c005001e08d40094005804a004c0048c39001a265a000c0010009002e000800a803700044b6401980022b2200bc00117e100560008bfa802300045ff400f800209d40048013007a0094051894d264e2a8a006c131078201ea004c00100d2028c0098073002200240068ae915960b2c80c89b8801b0034004800f002201cc01f8069002600545ba8ff5139d005600a80171fea006400089ec802f00045f98c43000e20bc6114015803e3a92006c001001200440398069004a004c4b7898f0596406448240098002) (q (ReplayFast.packedGroup 1 0x62000c009000a003c0038003001600541df8025003600048f54005801e002400280a9000e0094006898b105e3082006c0070012004c165800d0782) (ReplayFast.packedGroup 0 0x1cc034803d000a00040048011002e003c00980a3046a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33158 : (runProg 6 (evenMask 217) (s33158,get4 s33158 0) p33158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h78 h84 h94 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4196 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z5298 u86 86),Z811,Z811⟩,⟨Z1873,Z5783,Z1873,Z1873⟩,⟨(R u116 Z2695 116),Z7191,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4442 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5414 u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2042,Z6755,Z2042,Z2042⟩,⟨Z2872,(R Z7356 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z365 71),(R Z4778 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R (R Z5509 u93 93) u96 96),Z1373,Z1373⟩,⟨(R u43 Z2207 43),Z6887,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7594 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z586,Z4883,Z586,Z586⟩,⟨Z1718,(R Z5646 u96 96),Z1718,Z1718⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,⟨Z3524,(R Z7767 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4246 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R (R Z5328 u90 90) u93 93),Z882,Z882⟩,⟨Z1919,Z5838,Z1919,Z1919⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7238 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4498,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5437 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z6788,Z2069,Z2069⟩,⟨(R u57 Z2939 57),Z7418,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4800 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5544 u93 93),Z1461,Z1461⟩,⟨Z2253,(R Z6907 u28 28),Z2253,Z2253⟩,⟨Z3357,(R (R Z7648 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5196 u86 86) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1753,Z5669,Z1753,Z1753⟩,⟨Z2507,(R Z7049 u108 108),Z2507,Z2507⟩,⟨Z3645,(R Z7812 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4311 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z5355 u90 90),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,Z5860,Z1963,Z1963⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7274 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4587,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,Z5460,Z1197,Z1197⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6822,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7468,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4824 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,(R Z5588 u96 96),Z1566,Z1566⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6935,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3415,Z7712,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5223 u86 86) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u43 Z1779 43),Z5695,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2570,Z7107,Z2570,Z2570⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4396 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5392 u90 90),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2007 71),Z6723,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z7323,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),Z4688,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5491,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6852 u108 108),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7539,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z550,Z4848,Z550,Z550⟩,⟨Z1659,(R Z5626 u96 96),Z1659,Z1659⟩,⟨(R u43 Z2418 43),Z6979,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3471,(R Z7743 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R Z5254 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5748,Z1831,Z1831⟩,⟨(R u116 Z2642 116),Z7153,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4205 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5305 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5787,Z1894,Z1894⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7198 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z185,(R Z4449 u96 96),Z185,Z185⟩,⟨Z1088,(R Z5420 u93 93),Z1088,Z1088⟩,⟨Z2048,(R Z6760 u108 108),Z2048,Z2048⟩,⟨Z2876,Z7378,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),(R Z4783 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R Z5515 u93 93) u96 96),Z1379,Z1379⟩,⟨(R (R u43 Z2213 43) u171 171),(R Z6891 u28 28),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩,⟨⟨(R Z595 u108 108),Z4888,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1729,(R Z5652 u96 96),Z1729,Z1729⟩,⟨Z2472,(R Z7023 u108 108),Z2472,Z2472⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4263 u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R (R Z5338 u90 90) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1923,Z5846,Z1923,Z1923⟩,⟨Z2735,(R Z7248 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4508,Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5441 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2073,Z6798,Z2073,Z2073⟩,⟨(R u57 Z2947 57),(R Z7440 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4808,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5566 u93 93),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2257,Z6916,Z2257,Z2257⟩,⟨Z3375,Z7668,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5206 u86 86) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1758,Z5681,Z1758,Z1758⟩,⟨(R u57 Z2521 57),(R Z7072 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,(R Z7827 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5359 u90 90),Z969,Z969⟩,⟨(R (R Z1976 u110 110) u118 118),Z5866,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2827,(R Z7287 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z320 71),Z4650,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),Z5468,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),(R Z6835 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z7479 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4828 u96 96),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1598,(R Z5593 u96 96),Z1598,Z1598⟩,⟨Z2339,Z6945,Z2339,Z2339⟩,⟨Z3424,(R Z7723 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5235 u86 86) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5703,Z1814,Z1814⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7122,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4411 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5396 u90 90),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2016 71),(R Z6727 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,(R Z7333 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z337 7),Z4711,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5496,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6864,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7557 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z557,Z4861,Z557,Z557⟩,⟨(R u65 Z1689 65),(R Z5632 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,Z6987,Z2430,Z2430⟩,⟨Z3491,(R Z7748 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z778,(R Z5266 u86 86),Z778,Z778⟩,⟨Z1845,Z5767,Z1845,Z1845⟩,⟨(R u116 Z2647 116),(R Z7159 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4214 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z5313 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5825,Z1899,Z1899⟩,⟨(R u116 Z2703 116),Z7208,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z194,(R Z4462 u96 96),Z194,Z194⟩,⟨Z1129,(R Z5426 u93 93),Z1129,Z1129⟩,⟨Z2054,Z6772,Z2054,Z2054⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7385,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4789 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5525 u93 93),Z1391,Z1391⟩,⟨(R u43 Z2245 43),Z6895,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3323,(R Z7623 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4892,Z599,Z599⟩,⟨Z1735,Z5660,Z1735,Z1735⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z7033 u108 108),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,⟨Z3610,(R Z7787 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4288 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z5346 u90 90) u96 96),Z932,Z932⟩,⟨Z1931,Z5852,Z1931,Z1931⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7253 u28 28) u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z296 u86 86),Z4562,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1169 71),Z5448,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,(R Z6808 u28 28),Z2078,Z2078⟩,⟨(R u121 Z2957 121),(R Z7448 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,Z4812,Z456,Z456⟩,⟨Z1555,(R Z5575 u93 93),Z1555,Z1555⟩,⟨Z2262,Z6921,Z2262,Z2262⟩,⟨Z3382,(R Z7690 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z5211 u86 86),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1762,Z5686,Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z7081,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7837 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4356,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5370 u90 90),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1986 7),Z5871,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,Z7298,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z325 71),Z4663,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),Z5481,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2128 121),(R Z6842 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z7497 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z540,(R Z4836 u96 96),Z540,Z540⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5602 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6962,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7734 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5245 u86 86) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨Z2613,(R Z7130 u28 28),Z2613,Z2613⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5401 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2860,Z7338,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z341 7),Z4727,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,Z5500,Z1352,Z1352⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6870 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7581,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z573,Z4866,Z573,Z573⟩,⟨(R u65 Z1698 65),(R Z5637 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,(R Z6996 u28 28),Z2441,Z2441⟩,⟨Z3501,(R Z7753 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z783,(R Z5276 u86 86),Z783,Z783⟩,⟨Z1851,Z5774,Z1851,Z1851⟩,⟨Z2655,(R Z7169 u108 108),Z2655,Z2655⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4236 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R Z5324 u90 90),Z869,Z869⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7223 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4486,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5432 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z6783 u28 28),Z2059,Z2059⟩,⟨(R u116 Z2910 116),Z7404,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4796 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1429 84),(R Z5530 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u43 Z2249 43),Z6900,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3351,(R Z7639 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z621 u14 14),Z4899,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7042,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3635,Z7798,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4305 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R (R Z5350 u90 90) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5856,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2764,Z7262,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z308 7),Z4579,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2082,Z6813,Z2082,Z2082⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7458,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4818 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1559,(R Z5582 u93 93),Z1559,Z1559⟩,⟨Z2313,Z6927,Z2313,Z2313⟩,⟨Z3388,Z7698,Z3388,Z3388⟩⟩,⟨⟨Z705,(R Z5219 u86 86),Z705,Z705⟩,⟨(R u43 Z1767 43),Z5691,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u121 Z2548 121),Z7099,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4367,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R Z5380 u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),Z6716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2842,Z7314,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4671,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5485,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z6847 u28 28),Z2145,Z2145⟩,⟨(R u121 Z3057 121),(R Z7518 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4843,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5611 u96 96),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2404,Z6973,Z2404,Z2404⟩,⟨Z3447,(R Z7738 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R Z5250 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z5736,Z1823,Z1823⟩,⟨Z2633,Z7145,Z2633,Z2633⟩,Z3927⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4424 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1062,(R Z5409 u90 90),Z1062,Z1062⟩,⟨Z2035,Z6749,Z2035,Z2035⟩,⟨Z2865,Z7347,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z361 71),(R Z4772 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5504,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u43 Z2197 43),(R Z6880 u108 108),(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨Z3255,(R Z7590 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z578,Z4878,Z578,Z578⟩,⟨(R u65 Z1704 65),(R Z5642 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u107 107),Z7004,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3517,(R Z7760 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z797 78),(R Z5291 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u116 Z1860 116),Z5779,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2659,Z7181,Z2659,Z2659⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4198 u86 86) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5300 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5784,Z1879,Z1879⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7192 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4443 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,(R Z5415 u90 90),Z1077,Z1077⟩,⟨Z2044,Z6756,Z2044,Z2044⟩,⟨Z2873,(R (R Z7358 u28 28) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z366 71),(R Z4779 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,(R (R Z5510 u93 93) u96 96),Z1374,Z1374⟩,⟨(R u43 Z2209 43),Z6888,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z589,Z4884,Z589,Z589⟩,⟨Z1723,(R Z5648 u96 96),Z1723,Z1723⟩,⟨Z2459,(R Z7018 u108 108),Z2459,Z2459⟩,⟨Z3525,Z7769,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4248 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R (R Z5332 u90 90) u93 93),Z884,Z884⟩,⟨Z1920,Z5840,Z1920,Z1920⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7239,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z247,Z4502,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5438 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z6789 u108 108),Z2070,Z2070⟩,⟨(R u57 Z2941 57),(R Z7419 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4801,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z5549 u93 93),Z1464,Z1464⟩,⟨Z2254,Z6908,Z2254,Z2254⟩,⟨Z3359,Z7653,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5203 u86 86) u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1755,Z5670,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7819 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4315 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5356 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5861,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z7275,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4630,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,Z5462,Z1198,Z1198⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6825 u108 108),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z3022 57),Z7469,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4825 u93 93),Z493,Z493⟩,⟨Z1577,(R Z5590 u96 96),Z1577,Z1577⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,⟨Z3417,Z7713,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5227 u86 86) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 Z1782 43),Z5696,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7110,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4399 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5393 u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2010 71),Z6724,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2851,Z7327,Z2851,Z2851⟩⟩,⟨⟨Z334,Z4691,Z334,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z5492,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6856,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7542 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z551,Z4852,Z551,Z551⟩,⟨(R u1 Z1663 1),(R Z5627 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u43 Z2420 43),Z6981,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3472,(R (R Z7744 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z758,(R Z5255 u86 86),Z758,Z758⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R u116 Z2644 116),(R Z7154 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4206 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z5308 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z5788,Z1895,Z1895⟩,⟨(R u116 Z2700 116),Z7199,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4450 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5421 u93 93),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2049,Z6761,Z2049,Z2049⟩,⟨Z2877,(R Z7379 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R Z4784 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,(R (R Z5516 u93 93) u96 96),Z1386,Z1386⟩,⟨(R (R u43 Z2215 43) u171 171),Z6892,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩,⟨⟨(R Z596 u108 108),Z4889,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1730,Z5653,Z1730,Z1730⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7027 u108 108),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3548,(R Z7778 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5339 u90 90) u93 93),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,Z5848,Z1924,Z1924⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7249 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z271 u14 14),Z4510,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5442 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,Z6799,Z2074,Z2074⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7445 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z436,Z4809,Z436,Z436⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5567 u93 93),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2258,Z6917,Z2258,Z2258⟩,⟨Z3376,(R Z7669 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5208 u86 86) u93 93),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1759,Z5683,Z1759,Z1759⟩,⟨(R u57 Z2522 57),Z7075,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,(R Z7829 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4342,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z5360 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨Z2828,(R Z7289 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,Z5470,Z1206,Z1206⟩,⟨(R u121 Z2117 121),(R Z6839 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7483 u108 108),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z514,(R Z4832 u96 96),Z514,Z514⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5595 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6952,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,(R Z7727 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5237 u86 86) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),Z5705,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2589 116),(R Z7124 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5397 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2018 71),Z6731,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,Z7334,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z338 7),Z4719,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5497,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6865 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3211,(R Z7561 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z559,Z4862,Z559,Z559⟩,⟨(R u65 Z1692 65),(R Z5633 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,(R Z6988 u108 108),Z2431,Z2431⟩,⟨Z3495,(R Z7749 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z779 u14 14),(R Z5270 u86 86),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1847 116),Z5768,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2649 116),Z7162,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4223 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5314 u90 90) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z5826,Z1900,Z1900⟩,⟨(R u116 Z2704 116),(R Z7211 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4467 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5428 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z6775 u108 108),Z2055,Z2055⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7388 u108 108),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4792 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5526 u93 93),Z1392,Z1392⟩,⟨(R u43 Z2246 43),Z6896,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,Z7624,Z3325,Z3325⟩⟩,⟨⟨Z615,Z4893,Z615,Z615⟩,⟨Z1740,Z5661,Z1740,Z1740⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7035,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3613,Z7788,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4295 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5347 u90 90) u96 96),Z935,Z935⟩,⟨Z1937,Z5853,Z1937,Z1937⟩,⟨Z2757,(R Z7254 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z302 7),Z4563,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5449,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2079,Z6809,Z2079,Z2079⟩,⟨(R u121 Z2961 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z460,(R (R Z4813 u93 93) u96 96),Z460,Z460⟩,⟨Z1556,(R Z5576 u93 93),Z1556,Z1556⟩,⟨Z2268,Z6923,Z2268,Z2268⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z5214 u86 86),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1763,Z5687,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z7095,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7843 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4358,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R Z5371 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),Z5872,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,Z7301,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z326 71),Z4666,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5482,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2131 u107 107),(R Z6843 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),Z7505,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4837 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1604 u96 96),(R Z5606 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2347 u125 125),Z6964,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z7735 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5246 u86 86) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z5715,Z1819,Z1819⟩,⟨Z2626,(R Z7132 u28 28),Z2626,Z2626⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4419 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5406 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z7340,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z342 7),Z4729,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u43 Z2191 43),(R Z6874 u108 108),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7584 u108 108),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z574,Z4867,Z574,Z574⟩,⟨(R u65 Z1700 65),(R Z5638 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,(R (R Z6997 u28 28) u108 108),Z2443,Z2443⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z788 78),(R Z5287 u86 86),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u116 Z1854 116),Z5776,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2656,Z7173,Z2656,Z2656⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4238 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z871,(R Z5325 u90 90),Z871,Z871⟩,⟨Z1909,Z5833,Z1909,Z1909⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7227,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4487,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5433 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6784,Z2061,Z2061⟩,⟨Z2914,(R Z7407 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R Z4797 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,(R Z5531 u93 93),Z1430,Z1430⟩,⟨(R u43 Z2250 43),Z6903,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3352,(R Z7643 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4901,Z625,Z625⟩,⟨Z1749,Z5666,Z1749,Z1749⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7043 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3637,(R Z7799 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,(R Z4306 u90 90),Z35,Z35⟩,⟨(R Z942 u20 20),(R (R Z5351 u90 90) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z5857,Z1951,Z1951⟩,⟨(R (R Z2766 u118 118) u125 125),Z7265,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4581,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,Z5453,Z1182,Z1182⟩,⟨Z2083,(R Z6814 u108 108),Z2083,Z2083⟩,⟨Z3018,Z7461,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z479 78),(R Z4820 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1560,(R Z5584 u93 93),Z1560,Z1560⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6928 u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3390,(R Z7701 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R Z5220 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u43 Z1770 43),Z5692,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u121 Z2550 121),Z7101,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4371 u93 93) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5381 u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2843,Z7320,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),Z4682,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),Z5486,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6848,Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z7523 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,Z4844,Z546,Z546⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5612 u96 96),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2407 43),Z6975,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3449,(R Z7740 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R Z5251 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨(R (R Z2634 u52 52) u179 179),Z7146,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z3931⟩⟩,⟨⟨⟨Z163,(R Z4427 u96 96),Z163,Z163⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5410 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2036,Z6750,Z2036,Z2036⟩,⟨Z2866,Z7350,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z362 71),(R Z4774 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1368,Z5505,Z1368,Z1368⟩,⟨(R u43 Z2198 43),Z6884,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3256,(R Z7591 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z580,Z4880,Z580,Z580⟩,⟨Z1712,(R Z5643 u96 96),Z1712,Z1712⟩,⟨Z2451,Z7006,Z2451,Z2451⟩,⟨Z3519,(R Z7762 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z799 78),(R Z5292 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u116 Z1863 116),Z5780,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2665,Z7182,Z2665,Z2665⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4199 u86 86) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5301 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5785,Z1885,Z1885⟩,⟨(R u116 Z2697 116),Z7193,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z182,(R Z4446 u96 96),Z182,Z182⟩,⟨Z1079,(R Z5417 u90 90),Z1079,Z1079⟩,⟨Z2046,Z6757,Z2046,Z2046⟩,⟨Z2874,Z7363,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R Z4781 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R (R Z5511 u93 93) u96 96),Z1375,Z1375⟩,⟨(R (R u43 Z2210 43) u171 171),Z6889,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7605,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z593,Z4886,Z593,Z593⟩,⟨Z1724,(R Z5649 u96 96),Z1724,Z1724⟩,⟨Z2461,Z7019,Z2461,Z2461⟩,⟨Z3545,Z7771,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4251 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z5333 u90 90) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1921,Z5841,Z1921,Z1921⟩,⟨(R u116 Z2713 116),Z7241,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z268 u14 14),Z4504,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1149 7),(R Z5439 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6794,Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z7427,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4803,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5550 u93 93),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2255,Z6910,Z2255,Z2255⟩,⟨Z3372,Z7660,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5204 u86 86) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1756,Z5671,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z7070,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7823 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4318 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5357 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5862,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2825,(R Z7279 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4644,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,Z5463,Z1202,Z1202⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6831,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3029 57),(R Z7470 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z499,(R Z4826 u96 96),Z499,Z499⟩,⟨Z1579,(R Z5591 u96 96),Z1579,Z1579⟩,⟨Z2334,Z6940,Z2334,Z2334⟩,⟨Z3420,(R Z7714 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5233 u86 86) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5697,Z1788,Z1788⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7114 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4402 u93 93),Z88,Z88⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5394 u90 90),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2012 71),Z6725,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,Z7329,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z335 7),Z4698,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1296,Z5493,Z1296,Z1296⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6858,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7547,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z553,Z4853,Z553,Z553⟩,⟨(R u1 Z1666 1),(R Z5629 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,(R Z6982 u28 28),Z2425,Z2425⟩,⟨Z3475,(R Z7745 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z768,(R Z5256 u86 86),Z768,Z768⟩,⟨Z1836,Z5752,Z1836,Z1836⟩,⟨(R u116 Z2645 116),Z7155,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4208 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5310 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5821,Z1897,Z1897⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7203,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4455 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5424 u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2052,Z6767,Z2052,Z2052⟩,⟨Z2878,Z7380,Z2878,Z2878⟩⟩,⟨⟨Z386,(R (R Z4786 u90 90) u96 96),Z386,Z386⟩,⟨Z1388,(R (R Z5519 u93 93) u96 96),Z1388,Z1388⟩,⟨(R u43 Z2243 43),Z6893,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,(R Z7614 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z597 u108 108),Z4890,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1731,Z5656,Z1731,Z1731⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7028,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3550,Z7779,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4268 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5340 u90 90) u96 96),Z917,Z917⟩,⟨Z1925,Z5850,Z1925,Z1925⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7250 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u78 Z288 78),Z4545,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1165 71),Z5443,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z6801,Z2076,Z2076⟩,⟨(R u121 Z2955 121),(R Z7446 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4810,Z440,Z440⟩,⟨Z1553,(R Z5570 u93 93),Z1553,Z1553⟩,⟨Z2259,Z6919,Z2259,Z2259⟩,⟨Z3378,(R Z7688 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5209 u86 86) u96 96),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1760,Z5684,Z1760,Z1760⟩,⟨(R u121 Z2535 121),Z7076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,Z7831,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4343,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5361 u90 90),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1981 7),Z5868,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2829,Z7291,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z322 71),Z4659,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),Z5471,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),(R Z6840 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z7491 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,(R Z4833 u96 96),Z522,Z522⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5596 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6955 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,(R Z7729 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5241 u86 86) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),Z5706,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2602 116),Z7127,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5398 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6733,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2856,Z7336,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z339 7),Z4722,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5498,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6866,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z561,Z4863,Z561,Z561⟩,⟨(R u65 Z1694 65),(R Z5635 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z6989,Z2435,Z2435⟩,⟨Z3498,(R (R Z7750 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z780 u14 14),(R Z5274 u86 86),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1848,Z5771,Z1848,Z1848⟩,⟨Z2651,(R Z7163 u108 108),Z2651,Z2651⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4226 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5315 u90 90),Z859,Z859⟩,⟨Z1902,Z5827,Z1902,Z1902⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7217 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4471,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5429 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,Z6779,Z2057,Z2057⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7389,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4794 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5527 u93 93),Z1393,Z1393⟩,⟨(R u43 Z2247 43),(R Z6897 u108 108),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3326,(R Z7627 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z618,Z4896,Z618,Z618⟩,⟨Z1743,Z5662,Z1743,Z1743⟩,⟨Z2489,Z7038,Z2489,Z2489⟩,⟨Z3632,(R Z7791 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4302 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z5348 u90 90) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5854,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2758,Z7258,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),Z4564,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5450,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z6810,Z2080,Z2080⟩,⟨(R u121 Z2962 121),Z7456,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4815 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1557,(R Z5579 u93 93),Z1557,Z1557⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5216 u86 86),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1764,Z5689,Z1764,Z1764⟩,⟨(R u121 Z2544 121),Z7096,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3691,(R Z7845 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4361,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5375 u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2834,Z7302,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z327 71),Z4668,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5483,Z1235,Z1235⟩,⟨Z2136,(R (R Z6844 u28 28) u108 108),Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z7508 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4839,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1605 u93 93),(R Z5607 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,Z6968,Z2401,Z2401⟩,⟨Z3445,(R Z7736 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R Z5247 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,Z5716,Z1820,Z1820⟩,⟨Z2629,(R (R Z7133 u28 28) u108 108),Z2629,Z2629⟩,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4421 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5407 u90 90),Z1047,Z1047⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨Z2863,Z7342,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4768 u86 86) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1359,Z5502,Z1359,Z1359⟩,⟨(R u43 Z2194 43),Z6875,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7588 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z575,Z4876,Z575,Z575⟩,⟨(R u65 Z1701 65),(R Z5640 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u107 107),Z7002,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3505,(R (R Z7755 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z791,(R Z5289 u86 86),Z791,Z791⟩,⟨(R u116 Z1856 116),Z5777,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2657,Z7176,Z2657,Z2657⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4243 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R Z5326 u90 90),Z873,Z873⟩,⟨Z1911,Z5835,Z1911,Z1911⟩,⟨(R u116 Z2709 116),Z7231,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4490,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5435 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,Z6786,Z2067,Z2067⟩,⟨(R u116 Z2923 116),(R Z7413 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4798 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1440 84),(R Z5540 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u43 Z2251 43),Z6905,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3353,(R Z7645 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z629 78),Z4902,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1750,Z5667,Z1750,Z1750⟩,⟨(R (R Z2505 u108 108) u128 128),Z7046,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3641,Z7800,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4307 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5352 u90 90),Z943,Z943⟩,⟨Z1954,Z5858,Z1954,Z1954⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7268 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,Z5454,Z1184,Z1184⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6818,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3019 57),Z7463,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z481,(R Z4822 u93 93),Z481,Z481⟩,⟨Z1563,(R Z5586 u93 93),Z1563,Z1563⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6929,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3412,Z7705,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),(R Z5221 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,Z5693,Z1771,Z1771⟩,⟨(R u121 Z2551 121),(R Z7103 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4375 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5390 u90 90),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),Z6719,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,Z7321,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),Z4685,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5487,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6849,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3071,(R Z7526 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z547,Z4846,Z547,Z547⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5615 u96 96),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2408 43),Z6976,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3469,(R Z7741 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R Z5252 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z5742,Z1827,Z1827⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7148 u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z3947⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4430 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1072 u86 86),(R Z5412 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2038,Z6753,Z2038,Z2038⟩,⟨Z2868,(R Z7354 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R Z4776 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,Z5506,Z1370,Z1370⟩,⟨(R u43 Z2200 43),Z6885,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3257,(R Z7592 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z583,Z4881,Z583,Z583⟩,⟨Z1714,(R Z5644 u96 96),Z1714,Z1714⟩,⟨(R Z2452 u107 107),Z7009,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3521,(R (R Z7763 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z802,(R Z5296 u86 86),Z802,Z802⟩,⟨(R Z1866 u108 108),Z5781,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2693 116),(R Z7184 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4190 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4203 u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5304 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5786,Z1893,Z1893⟩,⟨(R u116 Z2698 116),Z7195,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4447 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,(R Z5419 u93 93),Z1082,Z1082⟩,⟨Z2047,Z6759,Z2047,Z2047⟩,⟨Z2875,Z7364,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),(R Z4782 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,(R (R Z5514 u93 93) u96 96),Z1377,Z1377⟩,⟨(R (R u43 Z2212 43) u171 171),Z6890,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨(R Z3263 u125 125),(R Z7608 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z594 u108 108),Z4887,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1726,(R Z5650 u96 96),Z1726,Z1726⟩,⟨Z2463,Z7021,Z2463,Z2463⟩,⟨Z3546,(R Z7772 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4262 u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R (R Z5337 u90 90) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1922,Z5842,Z1922,Z1922⟩,⟨Z2719,(R Z7244 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R Z269 u14 14),Z4506,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5440 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z6795,Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z7437,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4807,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5564 u93 93),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2256,(R Z6913 u108 108),Z2256,Z2256⟩,⟨Z3373,(R Z7663 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5205 u86 86) u90 90),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1757,Z5680,Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z7071,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7824,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4319 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z5358 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5864,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2826,(R Z7283 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),Z4647,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5467,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2100 57),Z6832,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7473,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4827 u96 96),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1597,(R Z5592 u96 96),Z1597,Z1597⟩,⟨Z2336,(R Z6942 u108 108),Z2336,Z2336⟩,⟨Z3422,(R Z7719 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5234 u86 86) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),Z5700,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7120,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5395 u90 90),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2013 71),Z6726,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2853,Z7332,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z336 7),Z4702,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5494,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,(R Z6859 u108 108),Z2171,Z2171⟩,⟨(R u116 Z3106 116),(R Z7548 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z555,Z4857,Z555,Z555⟩,⟨(R u1 Z1672 1),(R Z5630 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,Z6985,Z2429,Z2429⟩,⟨Z3489,(R Z7747 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z777,(R Z5257 u86 86),Z777,Z777⟩,⟨(R (R Z1839 u52 52) u164 164),Z5766,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u116 Z2646 116),Z7158,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4211 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5312 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5823,Z1898,Z1898⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7204,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z189,(R Z4459 u96 96),Z189,Z189⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5425 u93 93),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2053,(R Z6769 u28 28),Z2053,Z2053⟩,⟨Z2888,(R Z7384 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4787 u90 90),Z387,Z387⟩,⟨Z1389,(R Z5522 u93 93),Z1389,Z1389⟩,⟨(R u43 Z2244 43),Z6894,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,Z7617,Z3321,Z3321⟩⟩,⟨⟨(R Z598 u108 108),Z4891,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1734,Z5657,Z1734,Z1734⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7031 u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3606,Z7781,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R (R Z5342 u90 90) u96 96),Z928,Z928⟩,⟨Z1928,Z5851,Z1928,Z1928⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7252 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u78 Z291 78),Z4561,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1167 71),Z5444,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2077,(R Z6802 u108 108),Z2077,Z2077⟩,⟨(R u121 Z2956 121),(R Z7447 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,Z4811,Z450,Z450⟩,⟨Z1554,(R Z5571 u93 93),Z1554,Z1554⟩,⟨Z2260,Z6920,Z2260,Z2260⟩,⟨Z3380,(R Z7689 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),(R Z5210 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1761,Z5685,Z1761,Z1761⟩,⟨(R u121 Z2538 121),(R Z7078 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7836,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z5362 u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1984 7),Z5869,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,Z7295,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z324 71),Z4661,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),Z5472,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7494,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z525,(R Z4835 u96 96),Z525,Z525⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5597 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6961 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,(R Z7733 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5244 u86 86) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),Z5707,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7129 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5399 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6737,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2859,Z7337,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z340 7),Z4724,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨(R (R Z2187 u110 110) u122 122),Z6868,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7578 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z564,Z4865,Z564,Z564⟩,⟨(R u65 Z1695 65),(R Z5636 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,(R Z6995 u28 28),Z2437,Z2437⟩,⟨Z3500,(R Z7751 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z782 u14 14),(R Z5275 u86 86),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u116 Z1850 116),Z5772,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2652,(R Z7167 u108 108),Z2652,Z2652⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4227 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5320 u90 90),Z864,Z864⟩,⟨Z1903,Z5829,Z1903,Z1903⟩,⟨(R u116 Z2706 116),Z7220,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4473,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5431 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6782,Z2058,Z2058⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7396,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4795 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1428 84),(R Z5528 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u43 Z2248 43),Z6898,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3328,Z7636,Z3328,Z3328⟩⟩,⟨⟨(R Z620 u14 14),Z4897,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1744,Z5664,Z1744,Z1744⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7041,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3633,(R Z7793 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4303 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R Z5349 u90 90) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5855,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2761,(R Z7261 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),Z4578,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5451,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,Z6811,Z2081,Z2081⟩,⟨(R u121 Z2963 121),(R Z7457 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4816 u93 93),Z470,Z470⟩,⟨Z1558,(R Z5580 u93 93),Z1558,Z1558⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,⟨Z3386,(R (R Z7693 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5218 u86 86),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1765,Z5690,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3692,(R Z7850 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4362,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5377 u90 90),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1992 7),Z6714,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z7313,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),Z4669,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5484,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R Z6845 u28 28),Z2138,Z2138⟩,⟨(R u121 Z3055 121),Z7515,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4842,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1614,(R Z5610 u96 96),Z1614,Z1614⟩,⟨(R u43 Z2402 43),(R Z6972 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3446,(R (R Z7737 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R Z5248 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z5730,Z1822,Z1822⟩,⟨Z2632,(R Z7141 u108 108),Z2632,Z2632⟩,(R Z3907 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4422 u96 96),Z141,Z141⟩,⟨Z1049,(R Z5408 u90 90),Z1049,Z1049⟩,⟨Z2033,(R Z6744 u108 108),Z2033,Z2033⟩,⟨Z2864,(R Z7343 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z344 7),(R Z4769 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5503,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 Z2196 43),(R Z6878 u108 108),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3254,(R Z7589 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z577,Z4877,Z577,Z577⟩,⟨(R u65 Z1703 65),(R Z5641 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u107 107),Z7003,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3506,(R (R Z7759 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z795 78),(R Z5290 u86 86),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1857,Z5778,Z1857,Z1857⟩,⟨Z2658,Z7179,Z2658,Z2658⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4245 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,(R (R (R Z5327 u90 90) u93 93) u96 96),Z881,Z881⟩,⟨Z1914,Z5837,Z1914,Z1914⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7234 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4494,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5436 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2068,Z6787,Z2068,Z2068⟩,⟨(R (R Z2928 u118 118) u128 128),Z7416,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4799 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5541 u93 93),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u43 Z2252 43),Z6906,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3355,(R Z7647 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z632 78),Z4903,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1752,Z5668,Z1752,Z1752⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7047,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3642,(R Z7808 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4308 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),(R Z5353 u90 90),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1957,Z5859,Z1957,Z1957⟩,⟨(R (R Z2769 u118 118) u125 125),Z7273,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4584,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1191,Z5458,Z1191,Z1191⟩,⟨(R u57 Z2089 57),Z6821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7464 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4823 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1564,(R Z5587 u96 96),Z1564,Z1564⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6931,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3413,(R Z7708 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u43 Z1773 43),Z5694,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2560,Z7106,Z2560,Z2560⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4383 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5391 u90 90),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1997 7),Z6720,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,(R Z7322 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),Z4686,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6851,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z7527 u28 28) u108 108),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z548,Z4847,Z548,Z548⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5616 u96 96),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2413 43),(R Z6978 u108 108),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3470,(R Z7742 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),(R Z5253 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z5745,Z1829,Z1829⟩,⟨(R u116 Z2640 116),Z7151,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4439 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5413 u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2041,(R Z6754 u28 28),Z2041,Z2041⟩,⟨Z2869,(R Z7355 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R Z4777 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5508,Z1372,Z1372⟩,⟨(R u43 Z2202 43),Z6886,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7593 u28 28) u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z584,Z4882,Z584,Z584⟩,⟨Z1717,(R Z5645 u96 96),Z1717,Z1717⟩,⟨(R Z2453 u107 107),(R Z7012 u108 108),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3522,(R (R Z7765 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z809 u96 96),(R Z5297 u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R u116 Z2694 116),Z7188,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4191 u86 86) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33158 ok33158)
