import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s15228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987273641721900) (lf 57349) (lf 57349)) (node (lf 10994466657705893576714) (lf 122054918258696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 114912791167120) (lf 3408193)) (node (node (lf 139271) (lf 100062269636662) (lf 139271) (lf 139271)) (node (lf 12550824099) (lf 12349292570) (lf 12550824099) (lf 12550824099)) (lf 6778806341) (lf 3408255)) (node (node (lf 100615985504407) (lf 105561572671552) (lf 100615985504407) (lf 100615985504407)) (lf 106115691372703) (lf 110621361578709332299202606) (lf 105561572507659)) (node (node (lf 10805780625) (lf 136347495727188) (lf 10805780625) (lf 10805780625)) (lf 8486466154191170060422) (lf 3326211) (lf 864774698855563288))) (node (node (node (lf 1597587) (lf 819754096684089396) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 6272640659568023879692) (lf 97318390243469) (lf 97318390243469)) (lf 1531270608053633044) (lf 3342673)) (node (node (lf 1140957193) (lf 1035927976699265078) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 122056797306916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407143526599) (lf 94567328858156)) (node (node (lf 101715631349911) (lf 109957874286664) (lf 101715631349911) (lf 101715631349911)) (lf 106115691323553) (lf 811059) (lf 8456405003)) (node (node (lf 1351717) (lf 117655261184086) (lf 1351717) (lf 1351717)) (lf 12101532530700077006856) (lf 3326223) (lf 83569326899224))) (node (node (node (lf 7231862348606289805445) (lf 963869283015376948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 7305766414088694906892) (lf 11879702695) (lf 11879702695)) (lf 1558297154224275530) (lf 3342687)) (node (node (lf 14027202705) (lf 900822187572265018) (lf 14027202705) (lf 14027202705)) (node (lf 106115288719513) (lf 127555160834096) (lf 106115288719513) (lf 106115288719513)) (lf 66528037642343) (lf 100060658843655)) (node (node (lf 1269901) (lf 109959619412040) (lf 1269901) (lf 1269901)) (lf 15235342531) (lf 8523800663) (lf 126450683117579)) (node (node (lf 10846928735012479320070) (lf 136347898544218) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535388921869) (lf 3309861) (lf 6863008545114027376684))) (node (node (node (lf 7379382255801213173892) (lf 837769592960401462) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953460911) (lf 104463537258516) (lf 12953460911) (lf 12953460911)) (lf 122609909481630) (lf 3391859)) (node (node (lf 10182981044251920580612) (lf 1116994970223149114) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1414164371814563866) (lf 7674737355146901635140) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15973761194) (lf 102261292744711)) (node (node (lf 14966595743) (lf 136347495694412) (lf 14966595743) (lf 14966595743)) (lf 109964384813188) (lf 16712122600) (lf 8486276976612030644248)) (node (node (lf 15637815461) (lf 1117019159881777254) (lf 15637815461) (lf 15637815461)) (lf 13893198023) (lf 3424565) (lf 864785694911365164)))) (node (node (node (node (lf 548875) (lf 94566456524844) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 8781325796003048243212) (lf 12550758563) (lf 12550758563)) (lf 1728595) (lf 3547567)) (node (node (lf 81605370723245044590002182) (lf 963870381587464246) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 127554087092256) (lf 169328347856916) (lf 169328347856916)) (lf 57731139018789) (lf 774702708119928856)) (node (node (lf 7896026202252887867526) (lf 105559827890240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 864796144299327662) (lf 7584211049) (lf 6443073547)) (node (node (lf 2617548835) (lf 136347495825492) (lf 2617548835) (lf 2617548835)) (lf 44535120453701) (lf 3514795) (lf 83569326784536))) (node (node (node (lf 2483134469) (lf 864790091213045812) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 7010528436916257636364) (lf 95119165653132) (lf 95119165653132)) (lf 52232641470487) (lf 3490133)) (node (node (lf 5435957257) (lf 1035927977370370102) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 127554489745446) (lf 105015777091735) (lf 105015777091735)) (lf 131407143297191) (lf 1116987274916986924)) (node (node (lf 828750302635278484) (lf 963880278131654728) (lf 828750302635278484) (lf 828750302635278484)) (lf 869299194036617376) (lf 2023635) (lf 117656200593419)) (node (node (lf 10773348923200854310916) (lf 117656200806486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107132035269) (lf 3211543) (lf 83570400690200))) (node (node (node (lf 581639) (lf 98962758172724) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 7453376395475658784780) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 3490145)) (node (node (lf 5570224147) (lf 102262098198586) (lf 5570224147) (lf 5570224147)) (node (lf 12953526453) (lf 13154844740) (lf 12953526453) (lf 12953526453)) (lf 62129454227529) (lf 100064887078966)) (node (node (lf 87971266199692) (lf 6711574604) (lf 87971266199692) (lf 87971266199692)) (lf 1613893) (lf 16712130791) (lf 9329049700)) (node (node (lf 15503646887) (lf 126452293746784) (lf 15503646887) (lf 15503646887)) (lf 5436465227) (lf 3260711) (lf 819749696221659180))) (node (node (node (lf 352267) (lf 7379562420672666271798) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 6494019608349008805910) (lf 864788446912544912) (lf 864788446912544912)) (lf 1585320401457250336) (lf 3375481)) (node (node (lf 10268876933) (lf 102263038017594) (lf 10268876933) (lf 10268876933)) (node (lf 104466155389082) (lf 8560226106682844512324) (lf 104466155389082) (lf 104466155389082)) (lf 925797) (lf 102263910432826)) (node (node (lf 12819095703) (lf 8456536140) (lf 12819095703) (lf 12819095703)) (lf 56630687899719) (lf 16712007864) (lf 7084369463003828371480)) (node (node (lf 12416589961) (lf 6494019600652427411464) (lf 12416589961) (lf 12416589961)) (lf 16040714439) (lf 3359031) (lf 1035922479140929580)))) (node (node (node (node (lf 1335429) (lf 1116987274044571692) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 828747003226963980) (lf 26941055131661) (lf 26941055131661)) (lf 6107619411) (lf 3162439)) (node (node (lf 1302667) (lf 100064014532662) (lf 1302667) (lf 1302667)) (node (lf 99517816152213) (lf 7305676355290286866468) (lf 99517816152213) (lf 99517816152213)) (lf 61029942616135) (lf 83572212875288)) (node (node (lf 18143619768341) (lf 105560633278528) (lf 18143619768341) (lf 18143619768341)) (lf 860289795624386718) (lf 62129856716849) (lf 9328951372)) (node (node (lf 3422871587) (lf 117655261102166) (lf 3422871587) (lf 3422871587)) (lf 44535120453641) (lf 3227913) (lf 83571340050456))) (node (node (node (lf 9463472261) (lf 9150485879449511854132) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 8191120057635816423436) (lf 4228259887) (lf 4228259887)) (lf 12618104419007622332438) (lf 3490135)) (node (node (lf 82209907429036952849055752) (lf 7379562422871689527354) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076626847213796245654) (lf 96768432144426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8781695141208057757862) (lf 98965375369268)) (node (node (lf 1269787) (lf 109958679756872) (lf 1269787) (lf 1269787)) (lf 5570617411) (lf 1728691) (lf 136348770959450)) (node (node (lf 12148121765) (lf 7516979290) (lf 12148121765) (lf 12148121765)) (lf 8560226109437932765320) (lf 3244315) (lf 1116976278525476888))) (node (node (node (lf 1630343) (lf 98964503035956) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 8560199054298754662412) (lf 1450033) (lf 1450033)) (lf 69825498701911) (lf 3457383)) (node (node (lf 10403111059) (lf 102263037788218) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 14899675230) (lf 12953526425) (lf 12953526425)) (lf 136904835915977) (lf 100064014286859)) (node (node (lf 6375612447) (lf 8456405068) (lf 6375612447) (lf 6375612447)) (lf 55531042054213) (lf 16577781943) (lf 8456536075)) (node (node (lf 11208532105) (lf 126451354222692) (lf 11208532105) (lf 11208532105)) (lf 5302214727) (lf 3260715) (lf 819749698637578284))) (node (node (node (lf 1400971) (lf 864791190724673590) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 6272613645666841002010) (lf 3959873587) (lf 3959873587)) (lf 6913024067) (lf 3473785)) (node (node (lf 810731505810817156) (lf 105558754033728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956091) (lf 8560226107782356140102) (lf 69823350956091) (lf 69823350956091)) (lf 827437) (lf 105558753935371)) (node (node (lf 35736342749209) (lf 8456634444) (lf 35736342749209) (lf 35736342749209)) (lf 113812943986883) (lf 1720444884563509310) (lf 8486322012608304431128)) (node (node (lf 828759099600830600) (lf 7674728314962298044424) (lf 828759099600830600) (lf 828759099600830600)) (lf 62127843418185) (lf 3522871) (lf 963864884029325356)))) (node (node (node (node (lf 1204363) (lf 819754093865517108) (lf 1204363) (lf 1204363)) (node (lf 3288702989) (lf 8781343810401557757964) (lf 3288702989) (lf 3288702989)) (lf 14430134419) (lf 3424585)) (node (node (lf 1433759) (lf 1116992771199811638) (lf 1433759) (lf 1433759)) (node (lf 99517749035156) (lf 8781415881189735350308) (lf 99517749035156) (lf 99517749035156)) (lf 108203214782563847118798918) (lf 864785690750451723)) (node (node (lf 1261025489527685128) (lf 1035933475868033088) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 175926223028256) (lf 62129454063665) (lf 8456339467)) (node (node (lf 11476983971) (lf 117655261151318) (lf 11476983971) (lf 11476983971)) (lf 57729259970569) (lf 3211535) (lf 963853889852588056))) (node (node (node (lf 11074117765) (lf 98964502839348) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 96766418878476) (lf 7449468971) (lf 7449468971)) (lf 1108003719927611542) (lf 3490139)) (node (node (lf 10805715081) (lf 864793389747929146) (lf 10805715081) (lf 10805715081)) (node (lf 12416639157) (lf 936849889374634032) (lf 12416639157) (lf 12416639157)) (lf 1908841) (lf 98964502642699)) (node (node (lf 837756402512576650) (lf 109959619313736) (lf 837756402512576650) (lf 837756402512576650)) (lf 14161584323) (lf 8121147495) (lf 7516979211)) (node (node (lf 810742502000967812) (lf 8456536154) (lf 810742502000967812) (lf 810742502000967812)) (lf 1663051) (lf 3277089) (lf 1116976278525575192))) (node (node (node (lf 10268778629) (lf 7379535399074901999670) (lf 10268778629) (lf 10268778629)) (node (lf 11215908654132681342992) (lf 8781650055176219508748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 105785658223678075989245982) (lf 3309935)) (node (node (lf 1220629) (lf 102261293056058) (lf 1220629) (lf 1220629)) (node (lf 9150449853405433594008) (lf 108864402407486) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 136355080093896) (lf 102263910203450)) (node (node (lf 6375596055) (lf 6711623756) (lf 6375596055) (lf 6375596055)) (lf 97926681115943859833552900) (lf 206716307161192) (lf 8456634379)) (node (node (lf 12416508041) (lf 8456634468) (lf 12416508041) (lf 12416508041)) (lf 14027448523) (lf 3244337) (lf 864785691555921964))) (node (node (node (lf 11611021453) (lf 900819986669961270) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 6494019610548032061466) (lf 12148170899) (lf 12148170899)) (lf 1859779) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 105560633081920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405495) (lf 127557308317776) (lf 106115691405495) (lf 106115691405495)) (lf 69826572574767) (lf 105559827677191)) (node (node (lf 10625612834976808763408) (lf 6711672916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 127008023060679) (lf 3252619) (lf 7084387477402337886232)) (node (node (lf 1044936280432230536) (lf 108860778528776) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 101553901350691461298487368) (lf 3506491) (lf 963864884968865836))))) (node (node (node (node (node (lf 548869) (lf 1035922479141126188) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 127552476479496) (lf 11745468587) (lf 11745468587)) (lf 14027440272) (lf 3440961)) (node (node (lf 385035) (lf 1035927976699068470) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 999900282681540634) (lf 12550824083) (lf 12550824083)) (lf 6778806309) (lf 3441023)) (node (node (lf 118209782161559) (lf 963875880085143616) (lf 118209782161559) (lf 118209782161559)) (lf 105015911309487) (lf 16040911055) (lf 5637767179)) (node (node (lf 12953329817) (lf 8456536148) (lf 12953329817) (lf 12953329817)) (lf 8486466157489772093574) (lf 3350935) (lf 864774699795087384))) (node (node (node (lf 1597603) (lf 7084387492795500675124) (lf 1597603) (lf 1597603)) (node (lf 96768634470564) (lf 7453232280287582666764) (lf 96768634470564) (lf 96768634470564)) (lf 1531270608053633044) (lf 3375445)) (node (node (lf 3288473613) (lf 100063075139638) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 127554355527716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526567) (lf 94567328907308)) (node (node (lf 88520954912905) (lf 109958679593032) (lf 88520954912905) (lf 88520954912905)) (lf 106115288670369) (lf 679987) (lf 117653784674315)) (node (node (lf 29140078338053) (lf 117656200708182) (lf 29140078338053) (lf 29140078338053)) (lf 114912455614661) (lf 3490065) (lf 83571340165144))) (node (node (node (lf 73735) (lf 8486466143189543338036) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 104463000387596) (lf 12819243183) (lf 12819243183)) (lf 1558297154224275482) (lf 3375457)) (node (node (lf 1543675923) (lf 9150485882748046737466) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 909831590682116158) (lf 136902151184567) (lf 136902151184567)) (lf 62129454243913) (lf 100060658843659)) (node (node (lf 1319061) (lf 1117002667207360584) (lf 1319061) (lf 1319061)) (lf 14161633475) (lf 8523800631) (lf 7517011975)) (node (node (lf 10847144907794593103878) (lf 126450683117664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5167996941) (lf 3162407) (lf 7084369473998944649260))) (node (node (node (lf 1138699) (lf 8486340043499488362550) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 6272586621870053474326) (lf 12953460909) (lf 12953460909)) (lf 53332689952801) (lf 3424627)) (node (node (lf 10268876947) (lf 102263037919290) (lf 10268876947) (lf 10268876947)) (node (lf 1414162721943142426) (lf 108864805060676) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15973564586) (lf 102261292744715)) (node (node (lf 10671579287) (lf 126450683117644) (lf 10671579287) (lf 10671579287)) (lf 13222035588) (lf 136905708339384) (lf 810731502521712664)) (node (node (lf 12416491657) (lf 136347898544240) (lf 12416491657) (lf 12416491657)) (lf 14966972619) (lf 3473717) (lf 94563637755948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479812231212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 6051225687487578062860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5839167571) (lf 3195205)) (node (node (lf 1302673) (lf 100062269702198) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 6272640672762163413028) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6778560549) (lf 837753102903230488)) (node (node (lf 7896026205551489900678) (lf 105559827939392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 864796144299327646) (lf 7584210993) (lf 6711508999)) (node (node (lf 2885984291) (lf 8456634452) (lf 2885984291) (lf 2885984291)) (lf 57729259987013) (lf 3547567) (lf 83569595219992))) (node (node (node (lf 2483200005) (lf 864790092018352180) (lf 2483200005) (lf 2483200005)) (node (lf 96768634421388) (lf 7305676342096147333132) (lf 96768634421388) (lf 96768634421388)) (lf 52232641372183) (lf 3539285)) (node (node (lf 3288604689) (lf 1035927978309894198) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 7010555475006696325162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805189808295) (lf 837768496066019380)) (node (node (lf 828746454143238280) (lf 963880278936961096) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115221553312) (lf 2023603) (lf 9328918618)) (node (node (lf 11611185315) (lf 1117010363788755030) (lf 11611185315) (lf 11611185315)) (lf 128106595131529) (lf 3227927) (lf 83571340214296))) (node (node (node (lf 1122439) (lf 98963563479092) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8191246158425383026700) (lf 16040452267) (lf 16040452267)) (lf 53332690034775) (lf 3514795)) (node (node (lf 10134659219) (lf 1116994970222952506) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703129) (lf 13289062470) (lf 106115288703129) (lf 106115288703129)) (lf 66527500738633) (lf 100063074762759)) (node (node (lf 2214846491) (lf 126450682986572) (lf 2214846491) (lf 2214846491)) (lf 46734143692867) (lf 16712130775) (lf 136347495727115)) (node (node (lf 8486322024707295297670) (lf 136347495825504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436465223) (lf 3309863) (lf 819749696892747820))) (node (node (node (lf 614411) (lf 864791189114060854) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 8191120063133374562326) (lf 1466419) (lf 1466419)) (lf 193520556703776) (lf 3408249)) (node (node (lf 12147957909) (lf 1116994970625966138) (lf 12147957909) (lf 12147957909)) (node (lf 102816283967642) (lf 127556503011396) (lf 102816283967642) (lf 102816283967642)) (lf 925773) (lf 1116994971498381370)) (node (node (lf 14966579351) (lf 126451354222668) (lf 14966579351) (lf 14966579351)) (lf 56630687883331) (lf 69826438225983) (lf 7896026202248525037592)) (node (node (lf 15637881009) (lf 12349145096) (lf 15637881009) (lf 15637881009)) (lf 16040845519) (lf 3408183) (lf 94565516804140)))) (node (node (node (node (lf 1597573) (lf 6863008549512073887796) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7010456379322219577356) (lf 24741897609229) (lf 24741897609229)) (lf 5839151171) (lf 3227975)) (node (node (lf 1433739) (lf 8486466144289054965814) (lf 1433739) (lf 1433739)) (node (lf 101716973625493) (lf 7453250307880231714852) (lf 101716973625493) (lf 101716973625493)) (lf 61029942616103) (lf 810742500255236140)) (node (node (lf 13745439023113) (lf 1116998268758032448) (lf 13745439023113) (lf 13745439023113)) (lf 1581121) (lf 7584161873) (lf 7516815367)) (node (node (lf 11476967587) (lf 1117010363385856086) (lf 11476967587) (lf 11476967587)) (lf 57729259986953) (lf 3195149) (lf 83570400591896))) (node (node (node (lf 10000343173) (lf 963869282075770932) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 8560054939110678544396) (lf 7449485359) (lf 7449485359)) (lf 1108007568553951430) (lf 3359067)) (node (node (lf 9731940489) (lf 864793388137316410) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 8560081977201117233194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076843046387410583718) (lf 98962757812231)) (node (node (lf 10404368998033136959498) (lf 1035937872303915080) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 6644359235) (lf 135255098540210) (lf 8456454155)) (node (node (lf 11611185285) (lf 136347495694426) (lf 11611185285) (lf 11611185285)) (lf 1044945627757707400) (lf 3277083) (lf 83571340247064))) (node (node (node (lf 1122313) (lf 1035926877858742324) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 8781559983183671934988) (lf 35737416622125) (lf 35737416622125)) (lf 69825498701855) (lf 3342697)) (node (node (lf 12013723795) (lf 963872581550260282) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 15570763880) (lf 16711688377) (lf 16711688377)) (lf 16712016103) (lf 864793387331960843)) (node (node (lf 2080595991) (lf 117654455763020) (lf 2080595991) (lf 2080595991)) (lf 55531042086981) (lf 16577650871) (lf 126451354222603)) (node (node (lf 15637733541) (lf 1117019159478976612) (lf 15637733541) (lf 15637733541)) (lf 7449731147) (lf 3326251) (lf 7084387488397454164012))) (node (node (node (lf 1663115) (lf 8486367065097252634678) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 6272631660065350516762) (lf 12282405043) (lf 12282405043)) (lf 1892579) (lf 3506553)) (node (node (lf 1237015) (lf 105559156686912) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 122059079008326) (lf 69823350956087) (lf 69823350956087)) (lf 630829) (lf 963875879145439243)) (node (node (lf 35736342700049) (lf 117654455763028) (lf 35736342700049) (lf 35736342700049)) (lf 118210990497987) (lf 3187075) (lf 819738702581776408)) (node (node (lf 1044936280432230564) (lf 107761266884616) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 62128917192781) (lf 3359035) (lf 94565516869676)))) (node (node (node (node (lf 1335435) (lf 7896026217641687826484) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 6272631652368769122316) (lf 3020201997) (lf 3020201997)) (lf 46734814781461) (lf 3457353)) (node (node (lf 1695903) (lf 1035927976699232310) (lf 1695903) (lf 1695903)) (node (lf 101167217803412) (lf 7010555471708161441828) (lf 101167217803412) (lf 101167217803412)) (lf 108203214782563847118798886) (lf 94567328743468)) (node (node (lf 88520954929301) (lf 105561572900928) (lf 88520954929301) (lf 88520954929301)) (lf 1441187619047604256) (lf 974947) (lf 6711574535)) (node (node (lf 12013887651) (lf 1117010363385905238) (lf 12013887651) (lf 12013887651)) (lf 57729796874249) (lf 3244303) (lf 8486466127796380549144))) (node (node (node (lf 13221601413) (lf 98962758074420) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 855785093665898508) (lf 4228243495) (lf 4228243495)) (lf 1108007568553853078) (lf 3539291)) (node (node (lf 11879456905) (lf 8486367067296275890234) (lf 11879456905) (lf 11879456905)) (node (lf 101717107974297) (lf 12349472816) (lf 101717107974297) (lf 101717107974297)) (lf 62129454243941) (lf 837769590141796363)) (node (node (lf 10805797013) (lf 1035937872975020104) (lf 10805797013) (lf 10805797013)) (lf 15235326147) (lf 8121147479) (lf 8456503307)) (node (node (lf 1368103) (lf 126451354222682) (lf 1368103) (lf 1368103)) (lf 13893198019) (lf 3178789) (lf 83571340345368))) (node (node (node (lf 13490004101) (lf 837769591349788726) (lf 13490004101) (lf 13490004101)) (node (lf 11216124826914795126800) (lf 828744804740546580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14967029966) (lf 3342703)) (node (node (lf 46732801122323) (lf 102262098362426) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 111063425695806) (lf 34638576050203) (lf 34638576050203)) (lf 16040681643) (lf 963872580610506763)) (node (node (lf 6375858207) (lf 7516930124) (lf 6375858207) (lf 6375858207)) (lf 13423386818) (lf 206716307161192) (lf 774702703892070424)) (node (node (lf 15637880999) (lf 136347898544228) (lf 15637880999) (lf 15637880999)) (lf 14027448519) (lf 3260721) (lf 864785692092792876))) (node (node (node (lf 11610988677) (lf 900819989488533558) (lf 11610988677) (lf 11610988677)) (node (lf 12550856883) (lf 7010528444612839030810) (lf 12550856883) (lf 12550856883)) (lf 1859747) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 105561572606016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115691405487) (lf 69826438291535) (lf 105559827677195)) (node (node (lf 10625756950164884619280) (lf 7516979284) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 127008023044291) (lf 3260675) (lf 837753100285984792)) (node (node (lf 1044936280432214152) (lf 8560181037701221892104) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 101553901283135817486237712) (lf 3522875) (lf 963864885774172204))))) (node (node (node (node (node (lf 286727) (lf 94565517000748) (lf 286727) (lf 286727)) (node (lf 11611234467) (lf 6272568601973985820684) (lf 11611234467) (lf 11611234467)) (lf 114912791167120) (lf 3506497)) (node (node (lf 647179) (lf 100063074943030) (lf 647179) (lf 647179)) (node (lf 1482805) (lf 936849888300892192) (lf 1482805) (lf 1482805)) (lf 7047258181) (lf 3506559)) (node (node (lf 6715326495144419672198) (lf 963875880890449984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911309471) (lf 16040911023) (lf 6040420359)) (node (node (lf 106113677861009) (lf 126451354222676) (lf 106113677861009) (lf 106113677861009)) (lf 8486466157489704943750) (lf 3449251) (lf 900803495069286424))) (node (node (node (lf 7158066364012550996100) (lf 837768495193604148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 8191102043237306908684) (lf 792728653582860428) (lf 792728653582860428)) (lf 186922681532436) (lf 3391829)) (node (node (lf 5435957261) (lf 1116992771199893558) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 6494019617145101828134) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 135805726941383) (lf 94564711235595)) (node (node (lf 101715094446217) (lf 109957605916744) (lf 101715094446217) (lf 101715094446217)) (lf 106115624272048) (lf 1666396739890462770) (lf 117654187327499)) (node (node (lf 55528894341157) (lf 1035945569556414550) (lf 55528894341157) (lf 55528894341157)) (lf 114912455614601) (lf 3195157) (lf 83569595383832))) (node (node (node (lf 188423) (lf 963869283820683316) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 8191210129628363997196) (lf 16040468655) (lf 16040468655)) (lf 1558297154224209946) (lf 3408225)) (node (node (lf 5570207763) (lf 900822188511789114) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 12752191550) (lf 12416639129) (lf 12416639129)) (lf 66527500755017) (lf 100064886882358)) (node (node (lf 1319053) (lf 6040485964) (lf 1319053) (lf 1319053)) (lf 15235375299) (lf 7986798679) (lf 9060614244)) (node (node (lf 15503515811) (lf 7517012064) (lf 15503515811) (lf 15503515811)) (lf 5436448837) (lf 3211559) (lf 819749695282135084))) (node (node (node (lf 106507) (lf 837769593765707830) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 828750302432985110) (lf 11879686289) (lf 11879686289)) (lf 193520556818512) (lf 3506547)) (node (node (lf 99516071190675) (lf 1035930176393625658) (lf 99516071190675) (lf 99516071190675)) (node (lf 104466155454634) (lf 8560181070686570725444) (lf 104466155454634) (lf 104466155454634)) (lf 15168258218) (lf 102262098051079)) (node (node (lf 12819095707) (lf 7517012044) (lf 12819095707) (lf 12819095707)) (lf 13423386756) (lf 16712122552) (lf 810731503327019032)) (node (node (lf 15637880997) (lf 6272523563778688778248) (lf 15637880997) (lf 15637880997)) (lf 16040714443) (lf 3506485) (lf 94564443062316)))) (node (node (node (node (lf 1138821) (lf 1116987273641852972) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 6272586616372495335436) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 3227973)) (node (node (lf 1433745) (lf 1035927976699134006) (lf 1433745) (lf 1433745)) (node (lf 169328347742228) (lf 6494019616045590200356) (lf 169328347742228) (lf 169328347742228)) (lf 1892455) (lf 83569594793991)) (node (node (lf 7896026205551422750854) (lf 105561572769856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 864796144299262110) (lf 62129856913489) (lf 9060515916)) (node (node (lf 6644080675) (lf 117654455795798) (lf 6644080675) (lf 6644080675)) (lf 40136939708425) (lf 3383707) (lf 1035911484024651800))) (node (node (node (lf 4630683653) (lf 864790092957876276) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 7453250294686092181516) (lf 3288719403) (lf 3288719403)) (lf 12618104422856248672326) (lf 3359063)) (node (node (lf 5436088337) (lf 100064014762038) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 7305703380186586021930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266394310) (lf 864790088797028363)) (node (node (lf 828750302635278472) (lf 109957874401352) (lf 828750302635278472) (lf 828750302635278472)) (lf 4765294659) (lf 1859795) (lf 6711623691)) (node (node (lf 12148056227) (lf 6711672922) (lf 12148056227) (lf 12148056227)) (lf 1044949476249747652) (lf 3277079) (lf 1035911484024848408))) (node (node (node (lf 1237127) (lf 1035926877187637300) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 8781541968785162420236) (lf 16040452263) (lf 16040452263)) (lf 53332690034767) (lf 3539297)) (node (node (lf 12013707411) (lf 102263037722682) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 13557497930) (lf 12416622745) (lf 12416622745)) (lf 66528037642313) (lf 100063074762763)) (node (node (lf 2214846487) (lf 7516880972) (lf 2214846487) (lf 2214846487)) (lf 46734412161093) (lf 16712130743) (lf 136348770959460)) (node (node (lf 11879637157) (lf 8456634464) (lf 11879637157) (lf 11879637157)) (lf 6376005711) (lf 3326247) (lf 819749697698054188))) (node (node (node (lf 1155211) (lf 864791189650931766) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 12349259798) (lf 3691421747) (lf 3691421747)) (lf 1859683) (lf 3424633)) (node (node (lf 99516071190661) (lf 900825485301841984) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 130855037943876) (lf 1564735) (lf 1564735)) (lf 925741) (lf 102263037575179)) (node (node (lf 14966841503) (lf 1117019159478976588) (lf 14966841503) (lf 14966841503)) (lf 98531217785703672605851654) (lf 1720444884563640414) (lf 819738701508034584)) (node (node (lf 15637815433) (lf 104462731952136) (lf 15637815433) (lf 15637815433)) (lf 1712209) (lf 3424567) (lf 1116987273641558060)))) (node (node (node (node (lf 1138823) (lf 7084369478396991160372) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 7453178237092054122508) (lf 26941055082509) (lf 26941055082509)) (lf 6107586627) (lf 3293511)) (node (node (lf 1695883) (lf 9150548930943806783542) (lf 1695883) (lf 1695883)) (node (lf 101167217918116) (lf 93469494558756) (lf 101167217918116) (lf 101167217918116)) (lf 61029808365607) (lf 819749699509993516)) (node (node (lf 18143619768329) (lf 105561572802624) (lf 18143619768329) (lf 18143619768329)) (lf 35738356162593) (lf 7584161841) (lf 9060614220)) (node (node (lf 12013838499) (lf 117654455844950) (lf 12013838499) (lf 12013838499)) (lf 57729796874309) (lf 3244301) (lf 963853889181499416))) (node (node (node (lf 11074084997) (lf 98962758008884) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 8781415867995595816972) (lf 3154468903) (lf 3154468903)) (lf 999917328870719638) (lf 3391835)) (node (node (lf 11879456909) (lf 864793388674187322) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 8781442906086034505770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266164902) (lf 98962757812235)) (node (node (lf 12550660251) (lf 109958679789640) (lf 12550660251) (lf 12550660251)) (lf 13356277955) (lf 2023543) (lf 9329164378)) (node (node (lf 12148056197) (lf 126450683117658) (lf 12148056197) (lf 12148056197)) (lf 1044949476249747592) (lf 3178785) (lf 1035911484695953432))) (node (node (node (lf 79791760533807327459983364) (lf 1116991671688364084) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416605713) (lf 122055186694156) (lf 35737416605713) (lf 35737416605713)) (lf 69825364451415) (lf 3244399)) (node (node (lf 12013756563) (lf 963872582355566650) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 15973417070) (lf 136902151184537) (lf 136902151184537)) (lf 15638257865) (lf 102259682131979)) (node (node (lf 4228112411) (lf 117656200593484) (lf 4228112411) (lf 4228112411)) (lf 97926681115943860034904130) (lf 1117028512710705334) (lf 136347495825419)) (node (node (lf 12416589991) (lf 126452293746788) (lf 12416589991) (lf 12416589991)) (lf 7449731143) (lf 3178801) (lf 837764096207568940))) (node (node (node (lf 9887652990688889487364) (lf 9150449851752004452406) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 6493992588950267789338) (lf 12550840499) (lf 12550840499)) (lf 15504007363) (lf 3539321)) (node (node (lf 30238650343447) (lf 105559559340096) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148527) (lf 127556637229126) (lf 34638576148527) (lf 34638576148527)) (lf 1957999) (lf 105559156588555)) (node (node (lf 53330676293657) (lf 1035945568885194836) (lf 53330676293657) (lf 53330676293657)) (lf 127007083520195) (lf 3195139) (lf 9150404799263056248856)) (node (node (lf 1044931881714614408) (lf 8560172030501967134728) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 62128917192777) (lf 3391803) (lf 1116987273641623596)))) (node (node (node (node (lf 1597579) (lf 819754094939258932) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 7010501415318493364236) (lf 97318390292645) (lf 97318390292645)) (lf 186922681647172) (lf 3178833)) (node (node (lf 1695919) (lf 100063075106870) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 96768029491236) (lf 1499191) (lf 1499191)) (lf 108203214755541699262988326) (lf 94567328809004)) (node (node (lf 101715094462613) (lf 1116998269160849472) (lf 101715094462613) (lf 101715094462613)) (lf 175926222913568) (lf 974931) (lf 6711574539)) (node (node (lf 15235113123) (lf 117656200675414) (lf 15235113123) (lf 15235113123)) (lf 12101532526851584983048) (lf 3260687) (lf 963853890657894424))) (node (node (node (lf 13221666949) (lf 98963563380788) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 909828289194442764) (lf 7449468967) (lf 7449468967)) (lf 9076798001593970114710) (lf 3277151)) (node (node (lf 14026940553) (lf 9150449853951027707962) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297269) (lf 107763951239216) (lf 136901614297269) (lf 136901614297269)) (lf 66527500755045) (lf 837769595577647158)) (node (node (lf 1319067) (lf 9150620998433449492552) (lf 1319067) (lf 1319067)) (lf 13624729795) (lf 8121147447) (lf 9329164384)) (node (node (lf 56628540137507) (lf 126452293746778) (lf 56628540137507) (lf 56628540137507)) (lf 113263322349706) (lf 3195173) (lf 6715425585324827770924))) (node (node (node (lf 13490069641) (lf 837769591886659638) (lf 13490069641) (lf 13490069641)) (node (lf 11216124835161333678096) (lf 828750302298767380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14967029918) (lf 3482023)) (node (node (lf 46732801155093) (lf 1035930175722520634) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629418) (lf 114361960628286) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15235375275) (lf 102260621656075)) (node (node (lf 10805829783) (lf 6711672908) (lf 10805829783) (lf 10805829783)) (lf 109964384813188) (lf 25233924214) (lf 774702704428941336)) (node (node (lf 15637733513) (lf 1117019159479058534) (lf 15637733513) (lf 15637733513)) (lf 14966989007) (lf 3375413) (lf 864785693166534700))) (node (node (node (lf 774698310208405636) (lf 100061195894838) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 7674611231267590848538) (lf 12282388643) (lf 12282388643)) (lf 57731139264581) (lf 3359103)) (node (node (lf 84023517546408279848181766) (lf 105559827841088) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 106115691405471) (lf 69826438291503) (lf 105560632983563)) (node (node (lf 10805829785) (lf 126450683117652) (lf 10805829785) (lf 10805829785)) (lf 7896134315035445444742) (lf 3293443) (lf 837753102030815256)) (node (node (lf 1400875) (lf 114358336749576) (lf 1400875) (lf 1400875)) (lf 101553901350691461298487312) (lf 3350935) (lf 94565516918828))))) (node (node (node (node (node (lf 286731) (lf 1116987273641754668) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 7010438364923710062604) (lf 12550774955) (lf 12550774955)) (lf 14027391120) (lf 3522881)) (node (node (lf 385055) (lf 100064014467126) (lf 385055) (lf 385055)) (node (lf 169328347856932) (lf 12349341728) (lf 169328347856932) (lf 169328347856932)) (lf 7047258149) (lf 3539327)) (node (node (lf 7895918115861830975622) (lf 963875881829974080) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7084410014100092207262) (lf 131407076245678) (lf 6040420363)) (node (node (lf 864779649745617040) (lf 126452293746772) (lf 864779649745617040) (lf 864779649745617040)) (lf 1646665) (lf 3457285) (lf 900803495874592792))) (node (node (node (lf 872488965) (lf 864790089602433076) (lf 872488965) (lf 872488965)) (node (lf 96768634470540) (lf 6494019602851450667020) (lf 96768634470540) (lf 96768634470540)) (lf 1761367) (lf 3424597)) (node (node (lf 3288473609) (lf 100064014663734) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 12349390886) (lf 105015777091763) (lf 105015777091763)) (lf 135805726941351) (lf 94567328940076)) (node (node (lf 6789122479188201341064) (lf 109958679658568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115624272032) (lf 2023651) (lf 117655261069319)) (node (node (lf 10773132750418740527108) (lf 1035945570495938646) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 128106595147913) (lf 3162391) (lf 1035911484024815640))) (node (node (node (lf 319495) (lf 963869284760207412) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8191237151226128269324) (lf 11745452199) (lf 11745452199)) (lf 1558295504352788506) (lf 3440993)) (node (node (lf 1812127763) (lf 102261292892218) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 999903583229689918) (lf 16711622839) (lf 16711622839)) (lf 66528037642341) (lf 100062269456395)) (node (node (lf 1220749) (lf 6443139148) (lf 1220749) (lf 1220749)) (lf 8338874188302428700867) (lf 7986667575) (lf 7517011979)) (node (node (lf 15503581351) (lf 8456536160) (lf 15503581351) (lf 15503581351)) (lf 44535388872717) (lf 3227943) (lf 819749695819005996))) (node (node (node (lf 221195) (lf 9150422830154240180278) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 6272631657866327261206) (lf 12953460881) (lf 12953460881)) (lf 193520556818464) (lf 3252619)) (node (node (lf 12147925139) (lf 1035930177333149754) (lf 12147925139) (lf 12147925139)) (node (lf 104466155454618) (lf 114362363281476) (lf 104466155454618) (lf 104466155454618)) (lf 130857051963562) (lf 102262098051083)) (node (node (lf 14966579355) (lf 136347495727180) (lf 14966579355) (lf 14966579355)) (lf 1630279) (lf 136905708339384) (lf 6863008534118911098904)) (node (node (lf 15637717129) (lf 6272631650169745866760) (lf 15637717129) (lf 15637717129)) (lf 14966972615) (lf 3522869) (lf 94564711497772)))) (node (node (node (node (lf 1204357) (lf 94566456623148) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 6493947545257412608012) (lf 26941055131685) (lf 26941055131685)) (lf 5704933443) (lf 3342661)) (node (node (lf 1695889) (lf 100063075008566) (lf 1695889) (lf 1695889)) (node (lf 101716973740181) (lf 7010528450110397169700) (lf 101716973740181) (lf 101716973740181)) (lf 61029942616163) (lf 1116976279800709144)) (node (node (lf 1253401) (lf 1035933474257403968) (lf 1253401) (lf 1253401)) (lf 864796144030826654) (lf 62129856913457) (lf 6711509003)) (node (node (lf 2886000675) (lf 1035945568885227606) (lf 2886000675) (lf 2886000675)) (lf 57729796874311) (lf 3178761) (lf 83570400526360))) (node (node (node (lf 78582687194285503361908741) (lf 900818889037381684) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3288719399) (lf 93467883945996) (lf 3288719399) (lf 3288719399)) (lf 12618104422856248672278) (lf 3424599)) (node (node (lf 5436219409) (lf 1116992771602710582) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 7453277332776530870314) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870068535266394278) (lf 98965375320116)) (node (node (lf 828750302635262088) (lf 109957874450504) (lf 828750302635262088) (lf 828750302635262088)) (lf 5033746499) (lf 1859763) (lf 7516930059)) (node (node (lf 99517413499043) (lf 126450683084890) (lf 99517413499043) (lf 99517413499043)) (lf 936859236700815496) (lf 3424537) (lf 83570400722968))) (node (node (node (lf 1368199) (lf 98963563511860) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 111060070252556) (lf 16040583343) (lf 16040583343)) (lf 69825498701915) (lf 3424615)) (node (node (lf 14161191059) (lf 102262098264122) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 13960151120) (lf 16711622837) (lf 16711622837)) (lf 13282196226605860044872) (lf 1116992772475125814)) (node (node (lf 4228128799) (lf 136347495596108) (lf 4228128799) (lf 4228128799)) (lf 55530505183301) (lf 16577781975) (lf 8456536071)) (node (node (lf 12416508069) (lf 136347898544224) (lf 12416508069) (lf 12416508069)) (lf 7449747535) (lf 3195179) (lf 9150404810258172526636))) (node (node (node (lf 1269899) (lf 7896071254737473241142) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 104463671476246) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 3449251)) (node (node (lf 12147925125) (lf 900825487046672448) (lf 12147925125) (lf 12147925125)) (node (lf 35738356244535) (lf 114362497499206) (lf 35738356244535) (lf 35738356244535)) (lf 827469) (lf 105558217064459)) (node (node (lf 1318945) (lf 136347495825484) (lf 1318945) (lf 1318945)) (lf 98531217821735768226848774) (lf 1720444884563640382) (lf 819738701776470040)) (node (node (lf 15637880969) (lf 7305793433487435923464) (lf 15637880969) (lf 15637880969)) (lf 53331750395977) (lf 3473719) (lf 94566456328236)))) (node (node (node (node (lf 1204359) (lf 819754093328646196) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 8191048000041778364428) (lf 3288703013) (lf 3288703013)) (lf 14430134467) (lf 3342663)) (node (node (lf 1695879) (lf 963870384271835190) (lf 1695879) (lf 1695879)) (node (lf 101167217918100) (lf 8560054952304818077732) (lf 101167217918100) (lf 101167217918100)) (lf 61029808136231) (lf 837764098019508268)) (node (node (lf 18143619751945) (lf 1035933474928508992) (lf 18143619751945) (lf 18143619751945)) (lf 175926223028272) (lf 7583965233) (lf 136348770959436)) (node (node (lf 15235063971) (lf 1035945568885276758) (lf 15235063971) (lf 15235063971)) (lf 44535120437257) (lf 3162383) (lf 963853889584152600))) (node (node (node (lf 13221568645) (lf 98963563315252) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 7010555458514021908492) (lf 4228243499) (lf 4228243499)) (lf 1108007568553951382) (lf 3440987)) (node (node (lf 14026940557) (lf 7896071256936496496698) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 12349423658) (lf 106115288719541) (lf 106115288719541)) (lf 9076870067985174806694) (lf 1116991672963498036)) (node (node (lf 12550627475) (lf 1117002666804543560) (lf 12550627475) (lf 12550627475)) (lf 13624713411) (lf 8523817079) (lf 9328951392)) (node (node (lf 99517413499013) (lf 7517012058) (lf 99517413499013) (lf 99517413499013)) (lf 1044949476249731208) (lf 3244321) (lf 1035911485635477528))) (node (node (node (lf 9740205138888510980100) (lf 98964503134260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 127552744914956) (lf 62126769446957) (lf 62126769446957)) (lf 105784551419033653416149022) (lf 3285391)) (node (node (lf 14161240211) (lf 963872583295090746) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 107764890763326) (lf 16711622809) (lf 16711622809)) (lf 16712016073) (lf 102263910137914)) (node (node (lf 4228112407) (lf 6443188300) (lf 4228112407) (lf 4228112407)) (lf 97926681079912863791333380) (lf 2039929) (lf 136348770959472)) (node (node (lf 11879637129) (lf 136347495825508) (lf 11879637129) (lf 11879637129)) (lf 7449862223) (lf 3211569) (lf 837764097147093036))) (node (node (node (lf 81000834017446539126980612) (lf 864791192469504054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 6272640667264605274138) (lf 12148170915) (lf 12148170915)) (lf 15504007331) (lf 3187075)) (node (node (lf 47832447000599) (lf 105559827775552) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 122059750096976) (lf 69823216705591) (lf 69823216705591)) (lf 69826572574823) (lf 105559559241739)) (node (node (lf 53330676293649) (lf 117655261069396) (lf 53330676293649) (lf 53330676293649)) (lf 118211393167559) (lf 3227907) (lf 819738703521300504)) (node (node (lf 1044936279761125512) (lf 7674737322161552801800) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 53331750363153) (lf 3440955) (lf 963864884297777196)))) (node (node (node (node (lf 1335443) (lf 819754095744565300) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 90169349013516) (lf 97318390292621) (lf 97318390292621)) (lf 186922681647124) (lf 3211601)) (node (node (lf 7600842271574581133446) (lf 1116992771199860790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 12349374500) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777095) (lf 963864887586111532)) (node (node (lf 88520954929289) (lf 109956800544840) (lf 88520954929289) (lf 88520954929289)) (lf 106115691389089) (lf 974899) (lf 136348770959444)) (node (node (lf 8338730055520019054755) (lf 1035945568885309526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12101532530700077023240) (lf 3293455) (lf 963853891597418520))) (node (node (node (lf 13221798021) (lf 98964502904884) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 12349177868) (lf 11879702699) (lf 11879702699)) (lf 52232909905947) (lf 3318163)) (node (node (lf 14027071633) (lf 900822186766958650) (lf 14027071633) (lf 14027071633)) (node (lf 12953526455) (lf 122057602613296) (lf 12953526455) (lf 12953526455)) (lf 57731273498697) (lf 864791188308672523)) (node (node (lf 1269909) (lf 1117002666804641864) (lf 1269909) (lf 1269909)) (lf 14161600707) (lf 8523800679) (lf 126450683117575)) (node (node (lf 56628540203047) (lf 8456634458) (lf 56628540203047) (lf 56628540203047)) (lf 44535388921925) (lf 3227941) (lf 810742496027377708))) (node (node (node (lf 13490135177) (lf 7896044233139708969014) (lf 13490135177) (lf 13490135177)) (node (lf 11879702701) (lf 12349243412) (lf 11879702701) (lf 11879702701)) (lf 14966964382) (lf 3359091)) (node (node (lf 46732801122309) (lf 102262098395194) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 127556100358206) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15973761226) (lf 102263910252602)) (node (node (lf 12819112095) (lf 7516979276) (lf 12819112095) (lf 12819112095)) (lf 109964384813188) (lf 25233924200) (lf 774702705502683160)) (node (node (lf 11879620745) (lf 126452293828710) (lf 11879620745) (lf 11879620745)) (lf 16040730831) (lf 3391797) (lf 864785693971841068))) (node (node (node (lf 139275) (lf 100061598548022) (lf 139275) (lf 139275)) (node (lf 12282388627) (lf 8191120065332397817882) (lf 12282388627) (lf 12282388627)) (lf 57731139264549) (lf 3383707)) (node (node (lf 100615582834835) (lf 105560633147456) (lf 100615582834835) (lf 100615582834835)) (lf 106115691372719) (lf 13503521126143398363182) (lf 1116998270033264704)) (node (node (lf 12953329823) (lf 7517012052) (lf 12953329823) (lf 12953329823)) (lf 8486430125394151096454) (lf 3318163) (lf 864774698050256920)) (node (node (lf 90067113590792198824411146) (lf 8560226073697495678984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14027440328) (lf 3375425) (lf 1116987273641672748))))))
set_option maxRecDepth 524288 in
private def p15228 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17240214b8988e6137a5c3ca53092e29222e8c50d092213fa252c47b0ba1128625084a50a652e161a0833f0a652e0e1398294970305ac0264b79861a2de41874221816a08841344b7984f60baa33dc2fd013d05b60b6867a963b11cc2724b158bfa1732586c3eb0cbd19fe11784930a1e13fa33dc24f161919e613782dc86fb0f6c1be4677850e177c30083168aeb03ec58885748cdf0234045830c86bb0cd41ae4667962a070a1fdc59707f5199607381ad004916d62cb85b48b6303ec2d88132832b06540dc4663866a014232fc24f0a0d0cb6196836c8cbb093c18640d3803e034c14b81b88cb718c429246598c0e0c6219dc33b067214ca32bc24f061d194e2f485dc8ca318fc23245d7814600a410a85d685670acc083464f881a0d3420e42b38aa60ab2155c2ab0a560aca325c20d00f9172e2e5836c8baf01942eb457f808e15fa2b9c06b0ae503e60a680f88c93053433d461d87962de230ac0650c39015e11a86148087010c02b4055808601520e0c047038101de0328076840301a4100413380ce04ca1b6c04906d90dbe024836e81f7011407d40fd808a03f2320c66f0cc518be337864e8c3319bc31746098cde18622f6c66f0bd916be33785ae877b199c1de45bf8cce16fa2cbc6770b2d181e30486068bf718242fd45e78c12179a058c64b016118fe32586488c73192c31c46318c9618c2314c64b0c5100be32e802e8c7b1974328461b8cba186a2bdc67f0af517f62fe865a8c1f17f4329460b8bfa19022e0c5fd0c1d16f631f86588b7318fc2e045a38cae18f22c3c6570b710e9633c83a48b0319e4305457d8cf216f2292c6650a4915ee32f85248163168c058402f8b0e00ba005c581001515de2be800a8aeb15ec00543bd8aee002a1d2c57500150dfe0388b1c841702f41d241cb80e60ef203ec06d00f9013e02781ca833301c4105410580e20662028c05106fd0136026810482170134085410d809a0432030c04b00c104260268108820f0134083438180a20e021c1c05107050df6028837c95f7013c57d4b7f809a057409081048ba311e401245b38a9615821c2c051070916762e885b280eb01940518215005201d207cc0c3022203e20e1c047038502262ce808896fb03041ee809e8b9317242c74b7b858a0ab25aac08916aa03ea30ec02700ed15ce05383d10ae50f261e48043065e18725bcc0430c3b0e441b643fb8c3a0fea2d0c5a1011119ee021811501f515ce1c980430ae5165e2cb80888aff15fc0e146618cf6198429245b18b5616c22ccc00b011216642ba460d8cce183230bc5fd0c2d2dde310831c8b2316442ca4b758822112c2214b7382ca090c18641ff80d207fa5b8c2f1062d2dbe34085f58cf617d22e8c6570ba1188633686028b07160c3104b4f881a2d3a2c4c5890c51101e203846696db14dc2ad46358cf618d25b5c4f5095d19b6337866c8b3f167c0444b698c62192c34246258cf618925b3c111051117fe13782888be70c5c2ff85f2968b2d141434b658a8211442b84b6384de0a1a5b0c5e70c1219d45804b5f8bce182433a855c96bb09c417b82de8cfb19fc33e8b468bab0f7c04f45cf840202242cc85ce8b8f199c2e345918cce164212ec5d504b92d6e33f85f296b3026c1884b57968a156a589c0331625164e33c859296172c2c12d461580d2011c0c78b5704021714309c6790b9d18460238b568b37028c10a825a8b0702242c185a08af3166c04445738112165c2cd85730af2163c309861100ad172e2e5863f0c292d5e0c781c28baf01d412c85930cf2175a5a9cb53011116ae33385aa96ab16ac333859a96a7167458880f88c23000c1b645a78cee169a2e1c6770b85172633b86108b3319e42cc432186420c322dac5b502f516b62d686570b91169633c85a48aff172c044857f0b3d04e603780d102712d4612c8b0b8112175433b85968be301bc09c430b8a6e2c2a184c30b01320c222c5c58b0be12cbe59785f2969f107c5a6c6290aba16262c4867296972cdc2c6c58d0cf92d2608182b0968f14dc2b84b27964e17ca5a2c66b0bbf19ec2ef4b438cd615722c2c66d0b0a180c18b458d8b1a19a42ae4b4184e60a5a59fc54d0586159259ec52305112cee29b855c8bff16342ff46278c4e107a59cc6490b12181418c4b378a8615c259ac17506312cce2ff85e98cfe17a22f0c5e1063216143014b318cfa2cbe33f85dc965b09b41444b2b81ee0a8a331c6630a49189e3378626965302fc19545f98c72192c2fc46338cfe18ca593c67f0cd12c962c285ed05452c8e21686230c5b19fc3164b218cde178258fc54701ee10ba58ec24904152c6e23284078cda19bc32343ff87fe023c2034b198a860bcc150496d8816107221dc33d087525ae164829492c7258c4b584bb098e25b24b5c96f097a25aa4b1c96712ca13044b148cb918e232c26388c8962f27f41c789f8962b096c2e186770ba92c4e02580b902460182588c6570b59065e13a8294812f025404b8024832b06540cb8532961f152c22d4b0d87d6027a294c5490acd11a6227846888bb0914283443b80e60f841de4435887614a421a445b88ba026c22d43a587b60e9420241998332082a585c55b161315bc583c669160b19fc33e4b038a761572580c53d0ab92bfe2ae851f050d2bf613882ef05b92bee0cc8247039525861f883f512c1) (q (ReplayFast.packedGroup 6 0x1a8e351839707322bc2351cae107362b922c1c38f0d4501de10a80768843189421043fd8b060ff22c4c5890abd1b3e27b82f3179d1b16298852b08791af61c8839315f11ac60c7857e8c2308d430846af8cfa2db22ffcb5f0bfd1aae33585df16591aa6577839b15e91a9e2bd86688d470e2c4f844b58a5a149c21c428d8bbe0a32258c4b50a4e12c2350c5370ad916c60c485b08d3f101c2af469d85e22d1a053c0a70abd158e08884668587153416185628d370374212467784da19da34bc2ed0569045e34b8115022e296a34bca5d02262992328c6510d091a561798b370d270c5c348c6070d0d1a3e58f868b8c5a190a344c0dd177916c6117857e8b2f09ec17345738312147e11e81c28a0300c405980608953140c23984ac891b0cdc0e54345868a14ca08dc11b020d11f60a980c7022216c2220c5dd0bce15ec33a847d0ab10f4e3b884bd0edd0f462a682c70ac90f1e28e851f0e2d0aee15d8b408493057c12443bf889e110216dc2f30631089603980711639067600c806d00e2098c0d88224824306c414d40198032067208ec62d085d006609080190d8a1aa200cc01917aa04742e4869e823b0efc35884270032047404a809301220c442308327030601c40378a83158e0bdc16d869101ee29aa1dfc3bf0e56114439a43bf8896115439e432389ae158a18fc05f02590bd62928629083904862e48120851713d42b7412180321a5434e853d0d46048420686a0824301cc036855d0cd619cc312863f024210740b7846b0d360f1c1df8a3c814f19ac2ef85fe8037029c34d401985a61a3c00c801b0d5e1a5416882c90d261a24138869d01ba2d84144425d81ba073e5af8288824301b4037814901b21adc35040a789de1a9a00dc0190d2e0b4c34786bd0d92068400d80d905261aac1368b610515006e036807100de0524191822680330b4c34780190d7a0b4416486ab04da1a2c580866b0bbe0a2406e86d880330b4c347811d00da01c403782d105920064191831f0dbe04840e782d105920064191831f0dbe024c039806d00c601c400d825d05ea029c1e88215140a0a7c51043d194d20a7c55240a783b6013c0ec80a685eb01b40388aab042a28a2053c48d02aa0bd417b83d1145a28145138a3313ca01142b980a7145612a451a850f07a50f462468215005229a44f48ab3155e011405083d1155a12a455a859707a6163c266804287a70f4c28085bd0b3d097616882c900320c8c18f86df0626024c039806d00e2006c3758a8f0d9e299c50d8a93151a055417a81db009e076402280a3152e12344f38573152212a454c850f0b2e0972375c20d001a006c0dc46df841a01b4006801b0dbe0b6c3a481b90dd51b7e106800d00361c7c0dc86de839f28345318a7914f60a7c10a8a77039e29ca3a4c213041e28da398c66b0bbe2d8a38fc06d00de084c1078a0e8dd728741088a9a8d9f2a3c533829f15151ade206841e8a8f151c595468f8dd61b3c13882d105921a3c35b871f0e62103406e8717883e1bfe144862b8bce18aa00cc06d0032003403780f102911b7e036807100de282c539821114e91b5e0368071044d1b26036807104511abe03680710d5d1b1627687568b9313b4278874887a30f442e446b182421a52357c263044d18560d88228878714f41e14591964a1a0a183c30705450f0e151855d060f162c33a412189e21b2202ac44f0885009e01380550b22185208ec6d700320244026811d02420f0c00c8091009a1b5c079809300da01bc17683070306052406c80eb0d5e1b1427786c88d5f01cc03882710a7a1b7c35786b1081a107c311857b08da139236fc53d04e20a2432982a28847060c193412180e201bc5408ab705b62b1208ec06d00de048408e814887870064048804d021a1b5c049807300da108c0c18b7f060e2f5438b86cf0dfe0bbc51d83c31585108e00c8091009a0434036806f02920364075811d17aa1c5c398871f0d6e10342ff85e50c52108c1a9874c8daf0064048804d021a1b5c08e86df17aa1baa36fc6d701b21b6435e853d169e1b7a374c589083d1b5e00c806d00de05245bf86e90dad2f562a585648dd301cc0368a3f07862b320cec69709da1ba20cdc19b033a14ca5e9c6350c8a119a5e8c4610116100a10fc0c1080502d605a821f00f92f3e29f856e979b057c04f4bcb95920e5c567421d847e08740c9c19303312bfe18c86010c06177c3368afe806b00d4030493b8996131c49d4b958982131425e89348cfb19f433445fd972a2c022e9c5fd0ba52f26254804e849301c4124809e978f090c18740d581aa17c25aac04516a900fe01f8024978b0f9c1c14bc39642180a5a5c2f716952f061f5845c977f05bc2334bbd8816107a5ddc467177318fc3424bb784c60caa5dac2d30ad12ece0758296976306c414a4baf84920c3a1b2c0b708050d6e1ad801306c92eb62278466975709d41754ba98816189420e4ba785e20b825d2c2cb05350abe2a982ae974711442334ba180be04ba5cfc26d05e60a8a5cec55302060aba5cdc20705d518de17682e6888b113c2224627881a189c31b42e38a460b8a5ccc17508d52e5e144851f0ab92e56310831897270bb418c4753840e13823a0c74109d21d4a5c8c20705c92e3e13782e296eb2dd431b8b8d8cda15725c5c40d088d165e03583d30b2d1726197839306da) (ReplayFast.packedGroup 6 0xf540c485ca97df0ee426f4ae9871a2ba25f6c11106312fae297852705612fa6137857a97cf135425946e98dd215625bcc27105de0a8255fc753040e2b0a557c111157d028e26a8aae80ef028c03b411b8196046a5a9c04516a5172e24b85cb0a3d2afe0a68b9e956300cc0304aa184f20a5a54ec05f020604aa54aca5f13d6044c5364a5d889e2cda048c0ff0561005603780710122024c5bc8014947302cc03e44a7894e14ca3b3c2f10ecd26ce2a884b29337102c5eb4993811a289a48ec99b132626ca457c8af123928be13d89e88637188418d4a1f85e229745b144198a9e1062108cab71576084451f4213943e2ac451c82131539287e50f820f042a28ba50fca1f04222a5252acaa114aa085455f47c185e60bc43e04be585de208211fc23f048a13825f1c163020d2f8613a82968be305942f842cb84ea0b2a5cfc0c301f50d0e1a181ca969305a408345e18bc20a1a21fc5f50cc210fc16f48eb8a862e7a457c8eb05de22ba530c2f106310ace0dc827305660aaa43acac515a215ac56a4653952e194c5cf43078a6e0c1c59d47978f2e2982433c86710e9216617888589613039c0124a6f84ee09e4012427d84fa09fc01248bd8a6e2c222c6c5370b1921d645e82f710e9264e228899293d3154c5a448b582060aaa42fc0eb05350b8617889e905c11e8e17882f310bd1e5e3cb8a6e8f432b1455d8315150d1df6177877c8f2f044c4f647958f2a1e8422a87968f3f1e8c225879e90db22d417b886c90cf0bcc1788866819f17b434140cd819a033c2994b81811e026c0c3446184fe0ab20b0c16108c105f60c0817c94c72d8c1788a628cf70fbc33d4823902a0bdc411467b869a2b9a17dc2fb0cf50c7e08182c5063d10ce21c8b810865215629b853d11590e0625e84c710a50cd619a8380906321542648830897f12fc4ee44118a8210425efcb2f0ab12f7607b8a6c97b72d1c14a4bd985e60c5a5ebc54116d215b25e8c2f30cb2299255ac40d15692f3e27787ee8e2f153c299869788ea1c5a17ac53d05e910463168b0508221154217857101e61a5a5e5c54101ee0aec5b4cb69085d2f2620686378cd619a431a8b050c6e110a33ec5370cf929d65b28a750d05047608e8668968f06b40da8024955f15440e4847506ea12ca220c553168d0bd6136857b05ea11043348287091215622d1c53d155d115e1a983511245022604485a308ad2eee13680dd05112ed65dd8570975f14742214991889e11444c84b9585762cc454b4795889e11443ca4b8f86a21b7a5c6cb3517860a225bfc4d70b652dde225846696eb037437f4b09961215725b7c53b16e91a3e347846485970b2c5d94b6188a2296a5afc3f307de249a58fc41108962c7a5a6c2eb175e0b9a552c0dd1549094e12a825301112d2e1a6896c968f0b145a44b458aa20de42594b4382ea0c7258dcb1b0ab9015620680548937150c24d4b3d83762c76136853d05410056037801516392cbe29b853d0a7222aa595c40307612c7617382e900e22c72592c06f00e20ba258ec28105060092328c4510ca21a82135c26b050d1a4e349856e962f134c2944ae5842e2a5a53bc44f14ed266e22a844f13352b861f78464958f11544ca4ac38a5e0b92203c4070ab918de5a381310c6d2ad620887f08b0b16142ad430f861e0b9233bc2f30ced107e06e841e95670d4420e4aaf84da19845a1475783921d5a556c0dd078d1bfe37f84248d7b11442b646318c7e18c431485410d792aae54b8217062d1af620584510d7928ce2058a3316592a065408b00954b1bfc3444a8b8a722a2a54dc4f514c92a660d28a9784da0a1a1a2c34306892a4e2df81a6952309ec17c82e68eaf15443ab4a8f81b20f1a4f3c25104450f1e1e389e6951b0d4c2124a8b897a156a541c35312d9196632c8686950309b45a2428d851a157253dc50b062d20be26384cb105d29e604d830e94ef11444c64a758a6e2e32539c2ef0bf929ae17985fc81e3008400980f094d32ddc2ae4a6781ba2d3a532c54305e615ba0bec17d013d298e59786789437130452d8a1b0d052976598856e93cf157433585df0c4a279a519c62b083d101605f84048c4f189c5194a5b8a7e13dc2b64a3b8a9610ca51bc54909590a36146866a946710341df46bd883a10b41c484648833106429946a98d521af24cbc455132d28b65e589ea944f02640c3467d8cfa1572510c2f111a92876131822a8d571aac5804a1b8cda2db2507c4f7179d282e26a84b093e31e64274879c93d32dbc2b749e7967a107a4f2c543169519960da866481a7032c06943dd87ba2f422e8c3d50ba110c629d84308e6b0fb439a4077805201da2c1c3930b0524ee25e893a8237057408d493d849a2f2215dc2f3166d03e602280f8848f059c06b41b981d60aea082c247020900e601c81b8926f019c0348b8e926714ec5a686888eaf09ec156474d89ae2ed23a4c52f09651cf613a82e68863102c2184117822e27aa261c4c9098613344e9473587221a8a354c6a9162d1af650186a98d7a1aa2395c4bb0992131c49e471f926e2e5449940fd8b5a03f238bc47700490df619a837c81af035c2f843e387c6117a290c2070445126e27b856f0d0617b431782a10a42126a375c0370756018228fc4970a3d1b7e206841c8b1b16342b646d9829a02ac5aa45b98b7206a212bc2570639))) (q (q (ReplayFast.packedGroup 6 0xcc621d8343087106ae0d581b300490cbe18c86010c06177c3368b9686430bcc178881285bb2f9441242a785de0b7a122c82f106108ee274883683ff244446f812513b107063c584e90f1d069e1538308830f1f443eb404385be0b7402185ad0c21009e1e0802682c70bdc59b41538a7a14dc44b4139923a2702092c1750c41034e11d81c0818f150435e40b7871e27d205ac2cd17c502ce08f8186814b090c19040878a9e0dea00ec3d906c9003600e800c80ef01943f1401582c604e2007c00f01a5003600680148087054c063403b80260084026810901160dcc0304009824a2402001c1890a3e170c2c785c70bb2173430786170b8a15f43098497047a0f540d081bb048a2b240048a3f007602cc1c3836d06de000c1998331008627ac1d580b700622b4c05a820d0a1a133c55b81a703fe14ec581826f0d4d002600481890a3e170c2c785c7092e08f41ea8029014a010c2bf89eb010e2b4c03b81ed157502ce0c4851f0b9a185c24b8245159202cc1af8acc816f2aec0f880af0a22129c01840b38312147c2e68617092e0914564803b0b8e176411e832f079215cc4f58abb0166192a004c1890a3e173430b849700ca01ac0048a3f159a172c1c380b7159e0914564835f80760cdc1af4573892e15cc2e686170b9618741c789eb03da2b4a043c0870caa17422c9c8630b262b8a310ca610c422cea2acc2ef0ab116762f682a08b3705d4233455984e2151a08ec11d0ab1165654985948b27167457740778b8a171c2c985d900ee13ac2cd4b3389ca137c598c24b0a0d173e03485ce841308240cf4b1596660a820c2c185139d146e1388660851711b428d828b09c11cc63988b3a9563149c2574a0b85e22d924a1c4c9098e250a22bc457124e0d3c4a649cf84ce0caa470c4e911c50d8627488e081e313a44ed403d807a03c41b048ef85de0bdc477486f80b204b238fc7a310dd13162278bd30885130e48e89ce897f1c7c26184bf099613144e844bf898612fc4eb49f980be13540fd44bf898612fa4dfc207045126c654b8b3114c926be5378298931f0de40e48a0a927f06c43f6493b92b613bc4db48e7889626a245cc98f08a226ba457c9b1132226fa2cec863072e27e2107c235041d03ee07d8a86840302ac58541338fde2d74100859d0265219e17b827101ee0c1a3bec9c709d227323bcc20709c9149e297852705591d9e1278bcc865b02ac196472b8ece1df417982f70ef11c7e38f893b0e5624fa358c50707ca13922eac2750531129e106825a80870e44021432d846615e2122c3cb07120cb2060c0c10489070614f81c08947128c2534245848a17520b4c47309b612ba054c169021900fe19d803e808702a402145d3847208042e984fe841f01a43584057841e015a0e1cb150385192e05785110c96096a431c86313e60e44573486387120e344fe47e789e22f3a3e9c7830fa613c43eb47e18fce239c17788aa8faf229c48a82ef11c51f4e27887d18fa221c417b88b88fa30bcc17888608f831f9c17982f110c51e0e3c187c30fa60bdc3f047838f821f4417787d68efb1d9c3be87828ecf1d9c3bb477590ce22ba1e9cb01114d08de1e98774814301a411b40278142009a3b4c2eb02ca0b923b3c7670ed1241e0d08520920302f4558485985e62162468c89111a20bbc48048d791ae225c177890693eb0e441c489f496a70e5457740118022008c1b04b27839207e230acb01164e2bf2036c06d00e218522edc5db057508de11b8b52833b01bc0ce46a38a5614bc256439389720e4c35147498a561d2204ac22501260254283807300e2138a5fdc07300e213925d5c1c9096614bc156406f80e201bc5d54be38362217a5d7c0b900692e0e25e87b4832306240c8828696af14f45ab8a9688031ecc27487ba816f02dc2004b6992e613a44bb4b5189d22612591c4e90ec92a760f6832a9473257c4ae84eb1389257e27784e912bd288627484eb12a5274e27489d2941b0b1454e47ab92fe12f44c2479f816e02cc1da47958f2a1e7c3d549e78aa20ad22ebc2ef15fa0c5c0fe89e6819b033401242d983e607d402f82d8862b0c5411885d69233113c35048bb881615045b2845116d100c60188a3890e725b42058b228fdf0bdc13882dc8fdb0ae45c147e7923222ec17b887287b70f6c1c145f395fa0bbc2f94691857e07240f9456d889e2c143198baf0ad9176e34882da8b0f241451089a8822b161c2ed40fb93d6045453640c7818e03ea0cdc19b033110061ec840087470304200437d87460df23ecc00f0fb10b7e13882de8fcb05ac08547e380d2019c50647d980420d7a3e2c069045a083c5a84187817205740c340d181a22f8a209c0b9030d0e161f0833d07090f3e1eb83cf08c90a96022804705490ef62d583bd08262e7a3dfc0cb021114a6081812c88eb14a423a87ec88ff102c2d1847f15011d6e1bd827d13d114a63f2852917f61efc16b82c705a61d6c3e287d904da1fbc1798b8d01ba1f8a294c7eb097214a43f484bb0fcd2ff627487e68acf152c2b34bfb897211d43f682cf0fce1fac25d85290fd10396537802501ca0a5a23ac7e7098e1faa1bdc47506f612ca5fcc5310a5610da15bc2b716812fde15b8b828ca7150c329432182be0c825facaa7053e2b125f9c4730ea516462a0859116c90fee1e7817707f52fc6057831c8b97) (ReplayFast.packedGroup 6 0x12e407f89d8801f02640dc84c1099a02542a08017127e1fb433287d7057209cc25c85510392003c05182ad010e0ac40928301020d0266260850d099a155c04c80e90fa211a449640e9897215b204cc1c901320afc08c84cd0aae12e407487d101fe24a2074c0e9134611a44c640e981d2140c42840ff8aa203fa074c1c90aa20afc25c80e911c603fe228858d0cfa13d41768ab081d314ec05181c90aa2025415f84b90aba19ac2ef8b6303421a440fb826300b609f415682ed14ea1f9201cc1c90aa2060c16084b900be2c9c0fb8263020214b429784770a4e0ac40ca803901fe03a42be41018582017c08040e38392154404a84b9020621bc38a40998132155c2758962813304642668099058a04940718469121214dc18d82f10a2a1dea071c4b9122a1ecc0ba875b0ada268a04cc119099a038c092809905da204c3cc831b065e2142092c5570a361f4447681250f0902660e482ab0aa20ab423084b917560254051837904fa041c02d809901162c9c0fb81ab04d1038e0e48551023208845bd82ab116a12e40e484cf09ea13342ab80e30a361f4447682f11179038e25c81c9099e13d407980950146017c13e81f70366038c3f288bd100a0bc446940e381c62452110c4cd0aae0bb405287d10b5e23b2052c1c9012a12e4051805f164e02940fb40e3920623f4228899a814b19bc12180a516e609a411080e30355046608c84c1101a14364ea89b508d314dc227858d0a1a2c6a08cc11909820b1428c8469121d14662668119058a146426685570ca21f443c285370a2b05d428a46518ca20db2197c175065e03744c14651839209ec25c831b05da0b9c4f380d10adb11cc284431b863605d43cc451991da072413d89150ca2204c33482ed05ce279c484813101a220942b6411989820464487869708d31eb44ea8175098214dc59d8a690ce6146431f846913691a5e260869705da16bc4ea469784f60b9c5ce89b502622dbc4cf45af967619d430388bd0a1e0c5a08cc4cd0aae1d5c176869702321f44476878502ea0c6a08cc55104f6072415880f30eae0bb440981c909721e640ba831b10a22cd457f8603034216bc0fb805302310c6e45e8b3b0a1e0c6a3ccc7b314ea22f43cc882589ea263a409c9151026263c3fcc4f511791a5e3ab82ed039213342ab8a2f0d2e1d5c17681c9145e154413d82b101fe025425c80a300be07dc0d587e514ea1fe2409c91514ea240a406c2f9057e1d5a34bc7d114ea24a2328cb3b1229003e0cb81b5127e09ec04a84b90aa20724158800f0c3a1a5c5c289b28a2709cc15b87e301960ac2284c1c91689040604a84b90201140e28985090ca104062a881c9164e12bc13082670a060404180809e9013276422789b68203025425c81f90556099c080809e900f24bc26689c4900b11442c647f989da1fe23f2c4ed10111f8e35e8bf68faf13b440147179442268220bc4170e2d19565678655123d164623984ae89031f94536447f881a1202138c0f70b21010e17b82710a6e15740e783070cd619a406e85f50bd211fc0218b1c841f0bdc1388537019a2c04539866b0cd219d44f281510bea17a430383d70fde0a845b880ab041d1f4649c894312811e2e2818505013d0f061e08869078223bc45847678a0612a41f08b8887830f04177885910f51d6e29d85158a2a29a23a2c25f04ca027a085c15d021517360fb81f30176018228dc51b118506ae2e681aa8e6b17344d746978b9a1a5a38bc5cd0e2d1c562e6875a807f173401f40c18b9a0302386c5cd0ecd03962e680e482fb17340be42fb8b9a0bea36cc5cd14dd09f62e6827c8d7b17345a342498b9a0922332c5cd0cc905b62e6816c8d4f17345be409f8b9a027a012c5cd0049196627484568a3722fc26388c08903146c24086de8cab2d7c492464b8c96248c27489208c9713ac27789348c57081c5618778894b1734252461d8b9a2f6a30bc07901f9184e59c846a8c2317340778b088aab12c42aa460f95962a9c24b8ad48bf303742ff4407889e101a151c26d0a860bcc53286810d062f442ef85ed16ce0a8a2e8c26d154917362e6874509de1c522e6c4e909d61c322e5c4d50765171e5fa8a6c8b8b20142798964830b0b440c240b7816e27fc5748af08497137c272824b033502de39a80b713f5005e01080170a8219943f6438b87162d4a2c0caeb15ea0e2457c435780ca01ac50a40a1818602820abc5a90b020d5a0a9c53b02a502860ab80a08b871de41f287528b6f094448345ad938a268422889d881fb081c11340d382ae0a7c07e80d282932b1c4e340cd96022c1c532404b809600cc06640e381c605222d5c4bf09b22b4a2d3cbe116820c222c7c80709d220322c4c9e113c612ec4ed457d8be20522001cad5153e2b3c5658003154d15ce03480651455150615c8b408a3f196450744cf8a5614bc257447589e213bc23a44a787ca12320cfc205033d11f629f844f0ae1113658a8318887313a448943d98c561ada1eac5f908890f2627488fc878713a449d42af82060b1415743c190b2231216fc88b09d2223a116c4cb0b122aca0bdc2ef04e22c042fe83c30cd619d4088815101862abc2fa86070b562bf416f83170b6e01a4116847d01561b64226817a86f7169c557436f87ca072a1b6c4eb09d225a21b2c8c909de237a1afc4ef11f10cce47b84eb1221)) (q (ReplayFast.packedGroup 6 0x9f4130826304de13541ba86a3076a14961ef821e8a37204440087ff0c4e1fd2137c1990a5e11720dbc48f01d500d601a806100660a6a0d7c27d035e06dc13744e7820a064c12684e6836706cc4bf441992f20d344ae4417869e0d444a34025844a00921ccc7af06a21e4a1aecadd072e2b5a12dc6a906ba096a012c47300490e561ff835b0729009620c841700490e5612d864a84e72ebc13940eb81d60b241ca829b03be0cac0c18bae81d70b241ca80eb01de2c4c4e78060872b0d6c28d425b84b60e641ca839714050e664fe839915f1146e1ff864b059228b209dc13b0e79064e0c984e48a3308741cd45138a56092a0e4c5130f520fc43c440998392026200cc06f003113263dc84c90f61144e1f783f50f1d075e0f681d70e910bee17d85128a2b093418041c78f16071c5c483bb013d144e1bf84e48a2325844b789890cf6272a22ec6b109c10e6e180845d0d6211e404b430189c2138c03984a484e72c4c14d425b95d62b9c1cd89f2813309cc2a882ad060209cc2a88098816f096c05b450d87fe164a285c50b0a190e361c68ac88a1b26644e68455115d142e4c888e7115d142604e8b58817f02fc20145038d162c7a1c6c9eb071a2b2a1a9c353102d11fe312847e899f29942858bd8896b1e9c1f9878c895f1f1c35b87c8891f14ac13f83730db112261fa895c890b2bec0f84477914613b43e542418482013a236c4d50a110d5e0338356877b03241de44698fe21f1c5ee875c88c31efc5508108888313a4453430f8ed20c3a218cae7157a144457642b1856223ea00fc2cd0db2007a072c8e5097a237a00fc0e5003e1872210c9d9097a277a208c0f711d504b648884bd122d032e5c187ae815304b406580a881db06d40768ba4876f0b3413181b113f10e4e00788a3097a22a2065c12f019604b21c0c7b30ede0bcc3bf416582ca195a1b3c4bd06090d8e5b18a9710c10cbe57d822286370ed41db837506c50c163e087e084bb14e412e42e781ba1dda15ac8b9089e265a158c79112aa156446642a984fa06d40d6826e84ff14c413c843284fb0a5414d80ef0db109be30886d9052d09ae2a78379096a12ca134c2d113f1097629d853d1125096e1c9858313de0e544fb42459372112c4d142438a6e15ba110c5dd0bd22c62100c8a30bae237a0e7cb010cea181c06683d714d62f640a88200829314f40a441b3869a25920cacb2d11d60444535414984da0972092c08d013a100a08dc21f1652100a08cc79515a1041e0b2865c820305244d640ff82360aaa04cc099056103a65d4868081470c0c182809e813309cc154810701960a5a01cc537089e2c6a00bc5d904b5003e00b800f0072155c25f84bd098e261426384bd01461ed45568098814728340dc80d9078e0e0200bc557001e072400b80e9048a003c26585570fa214dc01c84c7167619ac2ef89270996131c0518787090e09ac22040e981d200e2051c0dd0aba0a340e7866b0912148c210409189120a3201cc00f097a131c01c8091134902661c0893f09e2202a048c4c7097a2c0c33586250122261201cc00f098e132c01c892b01321e1c26384cb0aae005c1228933124d026600784c7099600e44988557039224ac3e884b9058a03fa048c48512d900e600780390122026426380a2814b03cc45d40a3812a0afc2a881c90146144c40684b90a6e029407f884b12f61ea42fc88da814b25dc422879d0bf2235204cc0910072005c0e4800f098e2cec339863f013220ac42588450eca11442cd4099801e131c59d866b0c4a02643c089050d1223fa04cc00f098e154425c809909ea164204cc8bd0b1a0bb4178809911b6114446a40918072003c26380171316215c55687ba8073003c263803902020b1425c8b3b0cd22c14052809112f625dc47f8a0b119d02960e485510eae11cc17687f9095d024659d86690c5a0b140e48551097202945bd8bab0556133c1b380f309ea10c42c388bc807315440e482c50122025405184b900be07dc35e880d0071040600784c70aa207241628091012a028c25c805f03ee06ac278880e81c72e141d9409184fe0242068cb6317862dc204cc27b01a20b9a007c4b9001e271440384c11386072400b884901321424297897908822ab43d24099801e271426089c3002e212440389950a760264485880d007223643d285f912f1034606882b48133003c4e28995138e13044e18b030cd215440e485af05e2236413d84111359003e0078099127e171200bc551037209cc04a84b90a82005c15c87ed0392199415682b1010e2d2204cc00f109e155c04c84bf13a214e407187af12fe299c4db40e380be0b1400781011222060c4ec880912fe038c29489a081c7060c08c80e311bd0466137853908160464079812701b22ef43118b0517d2123c350411997ae10bc247865a820304044d08a0d151e25fa080c5390aba19ac2ef805f058a12e407188df0bfe2d8c06c81a103f60944534816f025d038e13d80e305ce27641768a7481c704c45b789b68133003c4278099101a276446f853701c61ebc2fc897e81c7213c40688df04de276415f81c90aa212e40c1803901c624d44d0897f081618c43428525018e11b45b54099801e244404c87af13b205d459d86730c7e2eb44db40998392025425c82c50132268407188b513d20604267874907d21c3204cc2c50392) (ReplayFast.packedGroup 6 0xfa026c3ff006a0cdc0268197036202d405d404d816e192a01ac01308f2007c01d83370046135c0e481e710be00d405d80e28077134c51b401f866e0eec009801f007601341d683b3017a100a026c3370026007c01d83bb032e06c40908147045607b410f83ae807f11e4011803e80770ffc26c8031835a192a00fc337077611e4018801f09aa0a541a284b1039a0302018c03b006212b201dc3ff0c9600c425b81dd0b2500c629580950529004e009801b855201b400d4013809a004c1a0807307d22c5c5994013802602d4026807306820cfc2898bb28027023c0268023127a0d04009807307d200c40d8813b0b9900c6047804d068200c41ba819c80630134011893d067e004c00c83e90c9617340da8031007609cc2d580bf05221282047c04d068201cc1f4849f166501ce039833d05510236046808f0a0d013602681c701cd02561ff835b0129039e5d98531016a14bc289404d832e2ec429882790a5610cc09081b101f6039c092804d0287051c115404d83ae2f040264125876a14940fd40fb832e2ec429785310362071c07d80bb075607b41a386d7035d03ee00c8bb10a6209e4295843302421efc1068309024a0d6c1c383a90286051c07d872b004d049609281c881cf00641ff80e706b606b2092c3af07be04920e3c197038e04820e4c50d0c95071e0d884db028e08a20dbc1b711ad025604a864b0b26079c0d641258806049402e85cb0a0d039e18480e68383150c2b7859d0d0506de38f82f70f4622da078c0f113c506d612d83a303f106b62c0838b15ce0e3c571402794862b7456d802713d9067619e8371166504ee1ba8b328237046c09d89808337061c0a9856f114e24542f988e283330db44ec41939142283c45141858f56262204bc8d110da0bc4179885c812707ec12081f680e301c404980968037172400d413b869a0d444b3411b869e0d444a7409f813e1622026cad3009a2b4208cc08709d613a44b34117830e0d9c3ba40ff81fe1322082c77309d21dba080c1c109d613bc3d740ff899a132c3d740ed89de13a444240eb86ba27b205dc0350a0202ec11540e787822b12071c08d033102fe5f085a701c61cac05f40e3852e14ac2988be1022e00d40ef81d1011a1e842e3819b04221f0a05fc3ff0c96072456e401f86ea1354351401980320b2c00f409f8842130426389d4809b0404285401f803e012e49f8196803f0064076819d003e11e401180eb00be0b2402581b1030a0134192850902360bec19e8337075d013602f847904ce07340f0821d009a13941ba8337020a0ec2026c0210046098428c404b81d6006402f82c90096098c1db832f03e1012e0ce896b0a5614c400c80ed003e11e401180eb00be092c19e833707660ebc26a803f824a066200cc2c9007e0a5c0268be1056e1424075804b036200640da86d9035a0dfc04f865f04f9027e284852f06ea135435180990a0a0744188819301160cdc595404d859200fc15b809f08c203ac14b852b0646012c0d88019036a1b645f0804d064a073405f404d8a5e14ac1ba804c817f07840ef8a950b8e08dc569409f859200fc14b804b03620adc00c81b5036d0266297852b17cd013626a84b3095207340e884e706520cdc05f83b0807f013402582c901ce00fc17c8119013e0734159403f81d6013407182c9007e0264007807d88b601f204cc04b009a039c01f82c9013203fc0d881ad06fe0bfc0da8097036206b409d40ff85922b4c0f081d301fe0ca204ac3ad03ce0eba01fc0eb009606b40da804d01ce00fc17f809503620dfc04b813b86fe0bfc22e409588e611b201fc04d0aa6039c025829105920ab40e981d1012a00fa04bc4790602025c28340e389ae0b0a01fc1ad01d61f8c01f80e2809b0b240268143065503061ba84d501820eb402e840280fb01f456840c189aa07e425583b2813f04ec194408792de13bc4eb404d833a012c14881ad01d6077c0f0826104ce07340738665010e046404f804d06e21d341d983b5007e03042aa404d8232039c02680eb06e60ed4353843482ff131c260897d169e26d208cc13502fd021e02581df0592021c230814301f60462043c04b036a06b413080e7043a07340ce866503c2021c1cd4197832e13b42758bfc832f171427784f10fd505fe17e873c820304040bf84bb14ee09120bfc2b5137a112c4d3410182fe12ec080417f856a272209cc58f09da13c44eb410589620f7c201404b85920a6c0258147143901f648e84c30272112c4d5404b8592065c137807d03e60414075829517ee093402d827704f2012c28a804e80970b240f9829b052a14ac297827717ee067402580eb00ba071c0bf832a80fb03ac16482950a560c8c2478bf708c20674137829b0a5e09dc126804b00b601742988197097213540ee86eb074e0d1c06c845b04260dfc2e3807d04ba1f3c44a8899113e112c52a425d88b62f7c3358625095e2954276850a84270ee406c807d0426097428d448f81d60b2414a8bf7033a093402d848e88d30e1419b83bb08060eb2137c0eb05920a542958bf7033a093414d82630a5e09dc025826f032e09840ccc19908b909be1ba81d6849b03ac164829517ee09dc14d826f03f607c426a8afb009e03bc126827c84bb097423486e908162ad43fb427d84f20c0208cc45b023109be07582c9052a2fdc0ce819704ee)))) (q (q (ReplayFast.packedGroup 6 0x15a45ea8b3f030a060c54e80a8805b037406c8b3f005a1dcc0c2818305da0294094402d88a213dc07380e507e613a4016419f8012050a0cecb6302e501f62ab82c700f9039e1fa80e683370f64596413f8a8a04fa021c4bd008500d62398034832709c42918bca830b0b54211417f801e2db20bdc62102e503a605580e882ef212c274884882e7236427488da82e3140c5bb416996461d8a0abc109007d054e3c58bf2828f05dc5f8846a8287213c277883680b7103402d4073812a13ac2748073020104fe1b58471093104f617880ea827725ec274897882730fbc325412d84da08845964125801220ea090c27b055d04763408a64823721342748852822f215c00484e910a1042615f82f9064e04f454840cf8a860a840678b3681f309b41798b8c818f177c31282890a46107a05ecb9b0a5e1de2016c40b0a7e114406380bd17ae1a0434186850c4a186431f8bbd085a119c01680f906d6055a07fc4510816031c5eb86810d0a189431f85631779016e33586690c6a2c1402d40fb92d2220417988f681e32e040468a270a0d03be1a281ca80fb01f42a6856481d7003c18540e9831e08d42e740e788a203962328bb914b5038e1f78964819708fc1cd40c1881a1312037c27b17222e6c18180bf00de099430b40bf88f204dc25281ab00f626fa05ec0e9018d02ee13d8b90816f14fc1b4845110e5024618084e507ca1c32038c13705d500fe004803e80971144025403f817601c4263885500da00fc277855d0cd61894263878f016e024434d403f898e00fa05dc18300e2132c32580bb098e02d416881a11742215406c855d0cd618941468837151a20f205dc47500e102de3c780dd129901c603a8b6d0cd6065c13185f501da01b45ab81a10a4201c411140b585a2017c131822304d2121204fc4f517e5016e48c805b077d01c60fe8070811f0a0404740998bd6177c2438a96812b0024049c06d109e13ac41a407180e201d2047c47b0411022e00482d8810f01141de407589de13a44b84073955a2522038c0ed09d21fbc1b2406f840e1d4c3b4878b08b901b6277823a80bb105c20c405b89ea2fba026c4e911f1012e29d811c808313ac27488f6807f13bc4a6402989de13a4464401387e21222004c0090096004a013c4e109c611e40e540098572002200cc02709da0062013c7df09d21f7200fc1750c25006627889108013009c004801900260b3c00f81b1005200fc0788775010e283c34086870bea181c21c83610bae13a4452403f93a62772014c01f0362004c1678027001200645978029013e156c33586750bea181c01f88e91236175c456403f807e23842ad86750c0e19ac2fa85d7088100fe274891480530024597801f0362009c00c8013005206c400c803f0082016c25e804d0ab9016e02e855b0cd619d42fa860700b5017617882f310c9016e0d8820d059a0c2c27d84fd00b6175c5b88a610d961b343b9817302e22c2a02dc30b09fa1abc10688650dce1b940e7404d8cea181c33585f5040101061af8910807f2394454820f122d00a601484c109ee0c2c274818680530c140148b2f0ab619ac33a85f50c0e00fc27488a10bae237201fc4e9121d007e00982cf0272004c167802700120064166801f0fce00ce3f289d8805300a41c9812d041e0392014c4c70b5e243a00fcb2f003e045c014803f0066130406588df072604b4433817b0cf9007e597855b0cd22c1433587d30d5e0c2c00f84e909e21f343fe87f308fe1f5200fcb2f0066007c0c98a0f0f5e237c48889b710ce05ec5a7403f89d213c425e880a8067200c27689d0804f009c0cb402982fe06145a789bb097a26da013c275003200960d882070a42097c1874009802600240128197003200a40d88299059e0b3401980270eea061c04b81b702a6157433586690c4a17a4541803b0562221a013c013059a00940cb81b1053209e400480330212089400c8029061214ac26a876708e6009c39a8375096607540ec822b06361e7c201402783620a6426a852b041a0e1c03d805b008208ac11481d502d202641be8797004d00ce295837904fd00960cb8013052600940f48142804b00240cb822500260a3c14980330c220dd407780250052036423984d500320b3c1d9834906720cec19b853509ca137c0fe84f5094607d412881190aba19ac3348625160a066c274842511fe223c30a88ce806711cc0e2819e805309d40378473036214843a9820704ca1da43c5400980260b34167800909b212fc019850103d2078c0ec82851546295c5608aa9005201d410a81890b2900ce00982cf001213641ca400980260b341678019009a07bc0f481e303b200cc32583090a02002414c874904160d6c01f805d15be2a8c5608a57045608543c140098c960c242808b1300120d6c01f805d15be2a8c5448ac1062a295a019c2750baa00cc030808b027e2d3202ec0ff099a132c0ff89c4809b0e5400981e503d600641ff835b0c96164c24f804d0a42065a026c30901d6025c0c384ef06a200ec2188970807f144408d8ae6806b11ec01a403b80760bdc17988b28077216c178886a806b01c4252401b813a29e2009c01304ea2ec40cb40138026006a00fc97d130613dc4bf40138026007c039834109bd007e009847909be11e4009801f007600d40268567007e0174234403f866e008c1d880930362) (q (ReplayFast.packedGroup 6 0x2fcc54d875080cf13b400ec6cd00d619ac5808014800f0074376807700d2018c3688afd0bee2c8400a85f300d619ac29e855b0bd62de403f800701061d4454584c71532199a00ec06b0cd6005403c8b6d003a019c0348063002a14dc170806b0c022dc428786cc803b019c0348063002a14dc170806b0cd617ac003808501062de42f9801d16d901e6035866b002a018c35d8b6d0d0229943008bd90a1e1b9a032c0650d8501ae03c870300f201ac033863517161c1a03cc4ef0e3a01ac033863517161cb2031c07b002a01e40318747007e05fc3ac407b802a01e42ae84e9002a14dc3a8407980c619ac2fa8079002a1d1c0ab86e7126e067a03cc06300f2005401f84eb0e1d01e603184e90cd617d400486b5126e042437140638dfa024403d86fd002a02743348b050e0201e405d82ed01d6283c0314079813a19ac2fa8078813b005403d817f0e010246276869880f71bec00a86bf0a7a1bf4033806b098e156c33586350dea2e2c378407980121ab449b86d280ef002435c406589de1b1a00ac015014d018e04f8740802b03dc00a403581ba03e200ac015032d008606e813a803b19fc24981c2802b0074032806b149e02fc031801d00ca008404e809b07ca0f84186807900f6005406a80d709ba14cc065854d0a9204ac3a08afb01fa03fa010c0bf00c60074010807900ee01940348107145201a40328077002a2814518843b019615cc215803480f3007403b806300f22dcc113407980ca007403480bf00c628a405e875109d20242010c0bf00c6007403284db0042152c2a6854906121d041c28afb00f603fc00a807880f702fc031801d00ce01ac0328a171432284c2b587010dda1ccc39082ef17161b4431d85fb142224dc15e86b88043136c010407981fa04aa010c0bf00c600740328343087612340e580ef0042046c00a85f1019604ac07e8a4700f201ec37b4079822e190c2328079078a1c6203cc079025103f601a806501fa29342158a08825701945228a41140e10ac3928729089e1c8a08dc0bf00c600740338065142e286451d80fd1426069c50840fd8ad600d439d844b0e6502fe00e8b0f017e026c0b3816b06ae0cc422d40bf80c600741f18b0f06ae0354123853308be019403583eb07ce11cc5298a490e822e1c2488a2314a2076c51e40bd80ca01a451a8a310ad628a2031c01d017a018c10385c3017e01da05ec06301fa081c03b81350e89024637e875905e21b9a03dc73b05e205ca01ac6f30e520bc436d401d828204ac01a801d012201e6033806b00d213ac08d86ee803b0504095807900f60074048c4eb0e110076031806700d22e6c05e82070a5e0a0c00e830114fa0ba4048816d14e2118c53f412b80ce01ac39c86fd0eb21cbc0948445089e18e434282bb0d9a09ec5cd411b8daa046c383412980ce01ac03486fd0eb21b9c397811b87aa2e9a08bc06700d22d6c08b86f50e662e9c36e411796b618cc033806b00d2111422382e30dd900d601a87588197005421d854b0d8a10f4077809b01ad00d62748750804701e403d8135026e081c2908153004600d406540ff944a296424b8a4a81ef00b4053c74b09d21d5202dc2070c5602f40b284e280ab13bc01d864b008608b420684e912b5010e27784e9129900ee277803f09e2015447d88f510d623c459d8669160a016c459803b02c6297422980430012209a021cb3b0cd217a433585f5008619e439880a706162c740c7823909060bd4062813280b723cc227805b0a5e2f2202ac95f070e13c407b807500aa252c43e84bd05e61abc227894480ab2cec33586690ce618d4582863f01fe220c36086c310fe113c48c805500722eb423e8a1b09fa05541fd40ff819a2cec3348b050576114c339863f079e0bcc52e86750c0e13a40a38bd904661c1c3828b0a81ef11cc4af84e900ea253459d805b12b5039e263819e804b09d40124023804611ec10284e106de1392016c2d3005902a627584ef114500b6016856909ae0d6a052c3ff159d00b63a68b1717aa00b4325838d07b628b2016c56903da00b41958b1314bd00b601685650a56036414b8b17023602940168b170152252c06e878c815300b458b80a917aa03dc3db87b50f4e12d407340f781ba261c4c2813b07e6039e2288acf07ba2b42054c02d162e2f544ba85650a56036414b8bd5162e00b442180dd014a1e6a016cbd5015200b45b440a9805a15a426b83ff0276195405480e701cb260c05bc4ef12a102a64a684ef12fd00b605480dd005a029420040a9805a159429580d9052e045a016c5650a56036414b802d01522f5442284e9108102a60168bd501ba02944f8402d815200b406e80a50e9a192c3d48399016d00b601685650a56036414b8bd5167e05dc22880e502d203dc2408ad081cb1144205802d0aca036429a856901ca22ec21782ed0c32191c233816f064d03960798129025605bc5da829f03ba2a9a054c40b0aca14ac06c829709ee02a40bb80ff08a22d840b48bd70d0a03cc31f8bbf025102a62b480dd014a135c32584e901ce1e92016c18501522f5459f802d1112223c09d80e70e9a21e2016c0a5030a03940548bd5167e03743b5802d0ed906160728b17167e223406e80a50ee1039659f85650a56036414b881f167e1594295829709d22072054c5650a56036414b8b3f104202941738890814b) (ReplayFast.packedGroup 6 0x74339863f02de060c009801d0ce618fc0cb8025078a11ac39b806f0145004e012896900522572006c03900320074339863f0cd6189416280250c960d6c009816f001a01545648b4b00ba2e8c4b4401380720064325803b034200cc06c801d0ce2186c33482c5001e065c01286c9025e014c01f8013069a015c29b89688027192c01283a10026016c4e24057804a0d3402b88c680b700941d083f501c5015e04a80df01b6065c106802506960d3420d870b17d20634033405586b6192c0128953069a2b2201fc06f032d00ee00e866b0c4a177c0cb8095004a0a1c5b18523083a0d34463871100dd00660878019004a04543348675160a17a401d803f009b00940cc403f812a009403583328077009405440198032065c0048025016a068406a4039804a25fc01280d680670f1c04a40299746254a012c197041a155c0148019007e13bc02180250972131c25e80e712c62154442897111f20524239878f00be00cc465805b0ea610ec25383b280670bcc13680d100ae0944045402589de00a40cb803f041a13a442a888512e21c4c47c855b05e619ac334867506161abc2fa85e90c0e0f5c01288c9054e2de45308afd16e2052c0744025804a00cc0a140298072010c03a8029032e0074335863504f602ec1038b9b05da04c407584f509c60ee45c58128807300e4021803b001201b4556810080770b040cb8183176d00e603a84ef003a19d43038669160a065c106804d0d3a29845b8813d09d20f5c055815104661c4c0314027863e003603b852f004e003400c803b0306061c0b7812900aa00e2013c183001a009c0cb407780ee2fec0be8197028a03da03bc183001a006401d816f025200e402a81870b86065a02ac01900760c64301866d022900e601c890b080e2452006c077003a19ac312813b001a015405b812906ee029c32540b78276040c0c1816f0252103405b84490869029e5c780a6816f09ec00e86750c0e19ac31a84430c6e04c44868b930b2d00360c18181001a01560dc813b003a19ac31280a709de015436f895680ab177c24580ca801b003402a40a780ee05bc0c1801d0cea181c051890b026e0c6203bc16f030602dc00e86750c0e19cc31f866b0c4a003c213846b0d3e0f3405380bd0e9e245418e8319015e08c40ad80770c16116436f83c512d102f60b780cc814f0074339863f02de029c03a40b7803a19cc31f813b017a02dc066c01d0ce618fc05340bd9306029e5d681288147242c0bd89c6813f0d3432540878b260ebc3254083920a13a448140558146048200cc055003100e629b853d10ed00ce5ab85b70b09006601c864b017a00240878033017e1be44388829122a09b408a86ab0cd619a406d80df0bbe18942f48019030e2c7433e8307032205640414019822a19a4582866b020e0062041c1290dbe11541a580068067043c01986b3103a21441798b010bfa19f445e867502a20f5c3038bd9015608cc0a9809e8067043c05381150cd219d458285e908ee00cc035c6ab150200ac136853d054a181c53580cd05e619f4183808317b22c641eb823302a212540de80ab00d6021c2d140a7841a04240c381150cd619a433a85df0bea2c142f4860706c60c5c0d08251044607f433c88610dc2238c04180ef163a19f40df80a68213083408a866b0cd219d458285e90c0e041c445871b130609b4475808317b2299453582bb01de2c640ac81bf09f6046a083c6250252081c206864f12d2220407d828b0b4502f601c80bd021200e405e8107007202f408b80390c9602f408a866b0c4a0bcc09481250dbe04ac0d940bd822a19a42f4866b0bbe055405e820d02c6055c4458195017d058e08a86750c0e19a42f48b050ede1a341c0877f057603bc58e8bd9045e029a05ec155022a19ac2ef86750c0e02f43b783810ebe2aac3bf40bd822a19d430386690bd219ac2ef8157017a222c47582db02222cb20abc115002a19aa0aac8a70f6605244c1411596760f4a01cc197007e0664325803f022a13344e2896507de00e4094411587fe192c01f8b6d0ce618fc08a89c512ca054c57041158c96098c01f820d002601cc189810f03060b441948a8515720bb405586af0616054427c8179022a09620a9c44f0251009e10382e5061e006c1278026828f09b417985e0828302ac044413785da0482094c3c3025104d61a8864a825719a433a8b050c0e29ec121412992b213ac49d411b8156018a08bc009105104260048850820f002440e40ff81560544031408b8aae19e453185f7034217b459e808a80af07f427084f5143e015c0e040d18a6e1a4c06885f30d2a0f5c0c585d281fb1eec06e898a81ef080c11f822681df1b3c04140678b72019a06bc4eb129103560498a81015302a444040cb833a05da041ca6505760f5c179826d0c0e179c2c5831706322a5c58c80ab02a2020a063c99f09d2269205fc3c911fd02f647f84ed0fb5001e0038574814f001c0e7409f800e16d204ec007065902260038088810f001c0434091800e1662042c00704a5020e00385b080ff001c1fe407b800e2d52005c007001501e600383a480ef001c2d0406b800e15e2034c0070b3d019e003857680cb001c2bf4063800e2c2a00ac0dd018d001e00a806b0cd6001c00ec00f0abd001e033801d002a018c032806b0cd614f42ad84c10e82131c00386810d4a))) (q (q (ReplayFast.packedGroup 6 0x5da01cc06f107d005e00b8094806702fc445804d12e5005e00b801e8037038c00d8601002a01ca00dc0e305be005400d4013802a191430080130ef9005e00b80318082031c27780ba802f005c01880f9027500c600b8b2d0bbe18042f2863f1316004c09d402f965a177c30085dd0bd22c14475812d0576299417980f507ae08f418b81410631005e59685e50c52177c300863f0bba2c1434480db002e2d0c01a8b990a2e26a200bc29d133a133c0184007813e2dd2000c01f000213dc0cf4001802e00bc0238007000211bc13684fb09ee13f429f82f3009223ac0798055009e11243008661081210a402880d1086d00be003800104da13ec27b84fd002e2c6404c803c802f000427b800b89de031a003c4f1000313dc05d800104da13ec27b84fd0a7e014c0238495037a124c24b801711d600bc59086090c822a5c59681a300661a5400381110015001e214815901922e7c00385a9081e1694070400b85e60c5c302869502b22a5c0d180c9165a2eec0898153025210540488079001613cc10d80b10c3e17041ac803f007100ce0008053005e2c84572402f8a7e13f427d8001008e12540de801711d6125c24982f304da13dc301868306320c5c15d815104aa021404e8b110c1a13cc10b8219050e178c2ee861b0af610a4064807b155e192459a807f011200cc2068415007600bc048401785e6005a029c2f304da2c6400bc5eb0bda177c3018aaa800b148455f8753040e03dc2978768800313dc05d826d09ee13f429f82f300a60114000800501020a9432985ed0352180c2df8017062d014e27b805313420344179826d09f613f429f8049163223ac24a80f300aa112402786010cc2102421b404f8632013c18b405384da13ec27b84fd0a7e014a02ac5db009e1a52029c00305e61d0c3d780490a8d0146136808305e613ec27b84fd0a7e13c4028849305421c9c024405181060bcc13684f700a20c5c30085df0512000c3ce80dd12ed0146041853f09fa13dc27d82f309e200f4023804911d606f4237826d04a2013c18c85db028e18040ac81a10bbe17d43308289018a1fec29088d5087e04ca027c14d023501262c585ed0d0e180c2b8831901fe0c5a01ec46f04da0bcc29f80550542033c0a885ef0bda18f4301849d062e012408d403784da1a0434186870bbe17b4303828917da23aa014c057005100c644e85d1133100a606680d4804b04c40608128800701d4001401d803a032a00fc00300da012a00ec3f30169006e32280139686145c5cc400d906620e440b804d0195000e006800280232d444be4003814a037c001400f8036197a001c003001b01ac06c4003801a007c0088335150e02b407183ed1596012401483cb001e2b4c0f6803703ce077455d8a9f00062a9c0c4808d00c2043c3ec80130cbe2cc456287a1156e053c3e2401381360fac00d810d15a22b14536842b01a50046071800d003e2b24543803115960e0c5e283e900362b4443a84630ef9003607180d900d60ffc56780d900d60044009800d003619640778ac48027027c09c813a80230364035835b1591003e01289ea801b036403584050026003408780d900d6007c56780110172016408f812303da079c0ee8aa715762a7c5368a5f015e062400e838300a2109c0688b8501a62fe45628b0d001d00765368acf003e000c565865f16620f2c56285c701422ada007c0bd0492003c180401381b201ac00f8405159e004405c80b303ba0aac5f582490cbe1382006c0df001900464f5801d004a2b243318aca801b0364035801f0706004c078807d02c200f40af815d001a004402785c715a2183c02e403d81b201ac00480e7010e014c006803d02162a543ca401381b201ac20240118022004a02fc07105ba02a2009c0870026079c0f781dd011e02f404b805f1591025e56c8add00622b5a02fc097026a03a2016c02d00bd01f60168992801b01f400640f7805a2f1a078c02d01e103be01680fa81db00b41c04041805a010200dc02d003503ae5bf800c81d300b40c34097805a025a059c02d0165039e016841281c70f4400640df97aa003206dc5b3001903662b4800c81ab158400640d18a960032066c5490019020e0168082817f00b405f40cb805a209a063c02d11f102f60168308817700b448840b7805a1dfa05ac02d105502a6016882c814f00b448740a3805a245a045c02d102901de016891480eb0b5c006407389d2222a038c02d0642208a037c02d017e0bcc40c401f962e003200cc019003d01b6163800c80d7135c0064063826a1bfa010c02102ed00b6016800c80472c9410389bf00460ba202fc8451056215c026881e80bb031c44d84511155016e00684d104d5015e269800c80ab09b42a1844c80a72bcc57b80251401013622882f30325012e07680a8807f0e1c1fc403b870e0d5201cc39d0c9500ce1cf864a80630e243254029871e192a013c3f70c9500961c8864a803b0e5c325401987ea192a003c045000d004e1d68030801f0a0c038400d82320034012800f00e61eba007c095155a00e2006c039003200743358625004a0034013800f12da1c5a007c04d0032003401c803301b2004c162805f024e009451c80f30836009c0078029078a012c4a940298032003400e8a39004e19cc31f846508a2288400c801d0ce618fc01285ad08c9004e00c800d004e) (ReplayFast.packedGroup 4 0x29a005c0dd04da018a000c00d01c6004c00088a309de2212000c09304da006c009806b000225fc00389648003004c005809300d6004c22b826d0036000c000898b01fa1bfa000c0010545004e0718003002a041400a8013000212e40718003012613a405b80ed002d005600a804301ad00560098001012600c40718015023a012a009c4e900ee024c4c1801300061eca00bc4ed0a3e005c4d8401b8006040200cc06b0019005e17980010936283c02381890d021a0c2ef85ed0c5e2cb4475802b018606a403385bb027e0dea006c003020200240718017001a0374072800d002e037405f801b0032223c136803714ca150c59b800107ae261400e88eb08220a84079811101ea25dc0dd823d028e016c0c4802100ca009c309401d802e003406e80bf0bda180c59a80208033006c006801701ba02fc00e801900410076006801701ba008427480eb0065006e006801701ba02fc179888f01ba02fc00d8020801b036c00680e302ee0bb402f8039005a009400e884705e6020a00ec177081600ec0548451003a1a3a01dc03d02ed0096410808b103605d4228802508ce0ba432682070c0e095c3de400d81b600ec0bb829d005a13ac006403d82ea05c4094403b81c605dc410808b103205d401d8bb508ce14743228625083a0d4c40e403b82a6)) (q (ReplayFast.packedGroup 2 0x2c049800d000200145ca86771362051c329815107ae08cc055804500d216f427484fe800b024c13680030002069400287e9000e1d82002c1a1002a008c0078004802b0d6c006800b05e604d405e8ad68017000c049800113aa22ac00587b6802728cc017400d802613a4000800d00ae028a009c0010052) (ReplayFast.packedGroup 1 0x32002401480010022038c0018093001a000400580050e7e1eb445080dd006a066c0094005803e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15228 : (runProg 6 (evenMask 217) (s15228,get4 s15228 0) p15228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h108 h110 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have good : Claims4 f s15228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5296 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1046 u53 53),(R (R Z6878 u44 44) u108 108),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R Z2079 u102 102) u120 120),Z3615⟩,⟨⟨(R u7 Z303 7),(R (R Z5458 u102 102) u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u54 Z2566 54),Z3882⟩,⟨⟨Z525,(R (R Z5616 u106 106) u127 127),Z525,Z525⟩,Z1585,Z2850,(R Z4467 u127 127)⟩,⟨⟨(R u78 Z795 78),(R (R Z5777 u106 106) u114 114),(R u78 Z795 78),(R u78 Z795 78)⟩,Z1815,Z3327,(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5326 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6959,Z1114,Z1114⟩,(R (R Z2160 u44 44) u58 58),Z3696⟩,⟨⟨(R u7 Z335 7),(R Z5494 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z7561 u44 44) u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2651,(R Z4224 u109 109)⟩,⟨⟨Z578,(R (R Z5657 u102 102) u114 114),Z578,Z578⟩,Z1640,(R u57 Z2946 57),(R (R Z4587 u106 106) u127 127)⟩,⟨⟨Z864,(R (R Z5804 u114 114) u120 120),Z864,Z864⟩,(R Z1844 u44 44),Z3390,(R (R Z4876 u109 109) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5384 u114 114),Z87,Z87⟩,⟨(R u71 Z1161 71),Z7002,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2316 u46 46) u61 61),Z3757⟩,⟨⟨(R u71 Z370 71),(R Z5529 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1426,(R (R Z7728 u44 44) u108 108),Z1426,Z1426⟩,Z2671,(R Z4325 u102 102)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5706 u120 120) u127 127),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,(R u65 Z1701 65),(R u57 Z3030 57),(R Z4675 u114 114)⟩,⟨⟨(R Z938 u20 20),(R (R Z5837 u109 109) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1928,Z3495,Z5208⟩⟩,⟨⟨⟨Z189,(R Z5425 u114 114),Z189,Z189⟩,⟨(R u84 Z1213 84),(R (R Z7141 u44 44) u108 108),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2452 u112 112) u127 127),Z3835⟩,⟨⟨(R Z462 u14 14),(R Z5575 u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7798,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4397 u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z5736 u102 102) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1762 u106 106) u114 114),(R (R (R Z3118 u108 108) u122 122) u128 128),Z4779⟩,⟨⟨(R u84 Z1009 84),(R Z5868 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u71 Z2016 71),Z3566,(R Z5246 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5302 u114 114) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),Z6916,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2083,Z3620⟩,⟨⟨(R u7 Z317 7),(R Z5464 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z7484 u44 44) u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2576,Z3984⟩,⟨⟨Z543,(R (R Z5626 u109 109) u114 114),Z543,Z543⟩,(R Z1601 u127 127),(R u54 Z2879 54),(R (R Z4527 u102 102) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z5786 u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1819,Z3337,(R (R Z4852 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5346 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6973,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2202,Z3713⟩,⟨⟨(R u7 Z341 7),(R Z5500 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R (R Z7628 u44 44) u108 108),Z1373,Z1373⟩,Z2658,Z4248⟩,⟨⟨(R Z595 u108 108),(R Z5674 u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,(R Z1657 u128 128),(R u121 Z2956 121),(R Z4619 u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5815 u120 120) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1856,Z3424,(R (R Z4886 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5397 u112 112) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z7016,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,Z3762⟩,⟨⟨(R u1 Z402 1),(R (R Z5539 u102 102) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1431 84),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2678,(R Z4348 u114 114)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5711 u102 102) u106 106) u114 114),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1712,(R u121 Z3046 121),(R (R Z4684 u114 114) u120 120)⟩,⟨⟨(R u84 Z952 84),(R (R Z5846 u112 112) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1981 7),Z3503,(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5431,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1232 u120 120),Z7227,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2478 u46 46) u64 64),Z3858⟩,⟨⟨(R u78 Z477 78),(R (R Z5585 u120 120) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7810,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u62 (R u54 Z2783 54) 62),(R Z4412 u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5742 u102 102) u114 114) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1773,(R (R (R Z3123 u108 108) u122 122) u128 128),Z4800⟩,⟨⟨(R u84 Z1013 84),Z6818,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2022 71),Z3572,(R Z5263 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5312 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z6922 u28 28),Z1079,Z1079⟩,(R u57 Z2095 57),Z3642⟩,⟨⟨(R u71 Z324 71),(R (R Z5472 u106 106) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1322,Z7505,Z1322,Z1322⟩,Z2619,(R Z4048 u127 127)⟩,⟨⟨Z547,(R (R Z5640 u114 114) u120 120),Z547,Z547⟩,(R Z1605 u127 127),Z2888,(R (R Z4532 u102 102) u114 114)⟩,⟨⟨(R u1 Z825 1),(R (R Z5793 u109 109) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1825,Z3353,(R (R Z4858 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5361,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),Z6979,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2213 u44 44),Z3722⟩,⟨⟨Z360,Z5509,Z360,Z360⟩,⟨Z1391,(R (R Z7639 u44 44) u108 108),Z1391,Z1391⟩,Z2662,(R Z4284 u109 109)⟩,⟨⟨Z599,(R (R Z5690 u112 112) u120 120),Z599,Z599⟩,(R u1 Z1674 1),(R u121 Z2963 121),(R Z4644 u109 109)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5820 u109 109) u112 112) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1867,Z3445,(R Z4892 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5407 u114 114) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z7025,Z1182,Z1182⟩,Z2407,Z3789⟩,⟨⟨(R u65 Z424 65),(R (R Z5550 u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1437 84),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2700,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1726,(R u121 Z3059 121),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R Z5854 u114 114) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1990 7),Z3522,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5437 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),Z7295,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2521 57),Z3862⟩,⟨⟨(R Z490 u106 106),(R (R Z5598 u102 102) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1557,Z7825,Z1557,Z1557⟩,(R u62 (R u54 Z2790 54) 62),(R Z4431 u106 106)⟩,⟨⟨Z764,(R (R (R Z5751 u102 102) u120 120) u127 127),Z764,Z764⟩,Z1792,(R (R Z3234 u61 61) u64 64),Z4808⟩,⟨⟨(R u84 Z1017 84),Z6858,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2042,Z3579,(R Z5268 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5317 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 Z1092 54),Z6931,(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R u121 Z2125 121),Z3654⟩,⟨⟨(R u71 Z330 71),(R Z5486 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7511,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2634,Z4203⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5646 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2897,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5799 u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1834,Z3384,(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5372 u102 102) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R Z6988 u44 44) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2239 u108 108),Z3739⟩,⟨⟨(R u71 Z365 71),(R Z5515 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1422 84),(R Z7692 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2666,(R Z4311 u127 127)⟩,⟨⟨(R Z651 u109 109),(R (R Z5697 u114 114) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,(R u65 Z1694 65),(R u57 Z3020 57),(R (R Z4663 u112 112) u120 120)⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5827 u109 109) u114 114) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,Z1871,Z3472,(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5419,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1203 u20 20),Z7035,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2427,Z3824⟩,⟨⟨Z440,(R (R Z5566 u112 112) u114 114),Z440,Z440⟩,⟨Z1443,(R (R Z7778 u44 44) u108 108),Z1443,Z1443⟩,(R (R Z2713 u114 114) u120 120),(R Z4384 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5726 u102 102) u109 109) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1737,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2007 71),Z3547,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5444 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 Z1271 121),Z7332,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3868⟩,⟨⟨Z514,(R (R Z5605 u102 102) u120 120),Z514,Z514⟩,⟨Z1580,(R (R Z7844 u44 44) u108 108),Z1580,Z1580⟩,Z2834,(R Z4445 u114 114)⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5768 u106 106) u112 112) u114 114),(R Z779 u14 14),(R Z779 u14 14)⟩,Z1799,Z3322,Z4813⟩,⟨⟨(R u84 Z1021 84),(R (R Z6865 u44 44) u108 108),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2051,Z3595,(R Z5279 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5298 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1053 117),(R (R Z6879 u44 44) u108 108),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3616⟩,⟨⟨(R u7 Z309 7),(R Z5459 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R Z7359 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u54 Z2567 54),Z3883⟩,⟨⟨Z529,(R Z5619 u114 114),Z529,Z529⟩,Z1590,(R u117 Z2863 117),(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R u78 Z796 78),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,Z1816,Z3328,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6965,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2161 u46 46) u58 58),Z3707⟩,⟨⟨(R u7 Z337 7),(R (R Z5496 u114 114) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z7562 u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2652,(R Z4228 u112 112)⟩,⟨⟨Z583,(R (R Z5660 u102 102) u120 120),Z583,Z583⟩,Z1649,(R u57 Z2947 57),(R Z4591 u109 109)⟩,⟨⟨Z881,(R (R Z5806 u114 114) u127 127),Z881,Z881⟩,Z1845,Z3397,(R (R Z4882 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z7005 u44 44) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2318 u46 46) u61 61),Z3758⟩,⟨⟨(R u1 Z389 1),Z5530,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R Z7735 u28 28),Z1427,Z1427⟩,Z2672,(R Z4327 u102 102)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5707 u127 127),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,(R u65 Z1703 65),(R u57 Z3031 57),(R (R Z4681 u114 114) u120 120)⟩,⟨⟨(R Z940 u20 20),(R (R Z5838 u112 112) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u54 Z1934 54),Z3498,Z5209⟩⟩,⟨⟨⟨Z194,Z5426,Z194,Z194⟩,⟨(R u84 Z1219 84),Z7176,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2463,Z3837⟩,⟨⟨(R u78 Z467 78),(R (R Z5576 u114 114) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7799 u44 44) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4399 u114 114)⟩,⟨⟨(R u71 Z742 71),(R (R Z5738 u102 102) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R Z3119 u122 122) u128 128),(R Z4793 u114 114)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5872 u120 120) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2018 71),Z3568,(R (R Z5258 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5304 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z6918,Z1070,Z1070⟩,(R u57 Z2086 57),Z3633⟩,⟨⟨(R u71 Z320 71),(R (R Z5467 u106 106) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7489,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u54 Z2579 54),Z3996⟩,⟨⟨Z544,(R (R Z5632 u112 112) u114 114),Z544,Z544⟩,(R Z1602 u127 127),(R u54 Z2882 54),(R (R Z4529 u102 102) u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5787 u106 106) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1821,Z3339,(R (R Z4853 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5349 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6975,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2207,Z3715⟩,⟨⟨(R u7 Z342 7),(R Z5502 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z7634,Z1388,Z1388⟩,Z2659,Z4260⟩,⟨⟨(R Z596 u108 108),(R Z5677 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2957 121),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u84 Z891 84),(R Z5816 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1860,Z3425,(R (R Z4888 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5400 u112 112) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z7019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2402,Z3763⟩,⟨⟨(R u65 Z415 65),(R Z5540 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1432,(R (R (R Z7750 u28 28) u44 44) u108 108),Z1432,Z1432⟩,Z2680,(R Z4357 u120 120)⟩,⟨⟨(R u7 Z707 7),(R (R Z5712 u102 102) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1714,(R u121 Z3047 121),(R Z4687 u114 114)⟩,⟨⟨Z969,(R (R Z5850 u112 112) u120 120),Z969,Z969⟩,(R u7 Z1984 7),Z3505,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5432 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z7235,Z1235,Z1235⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3859⟩,⟨⟨(R u78 Z478 78),(R Z5586 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7813 u44 44) u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 (R u54 Z2786 54) 62),Z4416⟩,⟨⟨(R u71 Z749 71),(R (R Z5744 u102 102) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1779,Z3231,Z4804⟩,⟨⟨(R u84 Z1014 84),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u71 Z2023 71),Z3574,(R (R Z5265 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5313,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6923,Z1082,Z1082⟩,(R u57 Z2097 57),Z3645⟩,⟨⟨(R u71 Z325 71),Z5476,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1328,Z7506,Z1328,Z1328⟩,Z2620,Z4192⟩,⟨⟨Z548,(R Z5641 u114 114),Z548,Z548⟩,Z1606,(R u54 Z2890 54),(R (R Z4541 u102 102) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z5794 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1828,Z3373,(R (R Z4865 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5364 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z6980,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2236 u108 108),Z3733⟩,⟨⟨(R u71 Z361 71),(R Z5510 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z7641,Z1392,Z1392⟩,Z2663,(R Z4289 u114 114)⟩,⟨⟨(R Z621 u14 14),(R Z5693 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u1 Z1675 1),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5821 u109 109) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1868 u108 108),Z3446,(R (R Z4893 u114 114) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5409 u120 120),Z141,Z141⟩,⟨Z1184,Z7026,Z1184,Z1184⟩,Z2411,Z3800⟩,⟨⟨(R u65 Z427 65),(R Z5553 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1438 84),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u84 Z2701 84),Z4371⟩,⟨⟨(R u7 Z716 7),(R (R Z5719 u102 102) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1729,(R u121 Z3060 121),(R Z4699 u120 120)⟩,⟨⟨(R u84 Z1000 84),(R Z5855 u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1993 7),Z3525,Z5222⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5438,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),Z7308,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3863⟩,⟨⟨Z493,(R (R Z5600 u102 102) u109 109),Z493,Z493⟩,⟨Z1560,(R (R Z7827 u44 44) u108 108),Z1560,Z1560⟩,(R u62 (R u54 Z2792 54) 62),Z4435⟩,⟨⟨Z775,(R (R Z5755 u106 106) u114 114),Z775,Z775⟩,Z1793,Z3318,(R Z4810 u120 120)⟩,⟨⟨(R u84 Z1018 84),(R (R Z6859 u44 44) u108 108),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2044,Z3589,(R (R Z5274 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u54 Z1095 54),Z6947,(R u54 Z1095 54),(R u54 Z1095 54)⟩,Z2145,Z3656⟩,⟨⟨(R u71 Z331 71),(R Z5489 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7513,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2635,(R Z4212 u102 102)⟩,⟨⟨Z573,(R (R Z5651 u120 120) u127 127),Z573,Z573⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2939 57),(R (R Z4565 u106 106) u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z5800 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1837,Z3385,Z4871⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5376 u106 106) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z6992 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2240 u108 108),Z3741⟩,⟨⟨(R u71 Z366 71),Z5516,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1423,(R (R (R Z7693 u28 28) u44 44) u108 108),Z1423,Z1423⟩,Z2667,Z4315⟩,⟨⟨(R u78 Z679 78),(R Z5699 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u65 Z1695 65),(R u57 Z3021 57),(R (R Z4671 u112 112) u127 127)⟩,⟨⟨Z917,(R (R Z5829 u109 109) u120 120),Z917,Z917⟩,(R u117 Z1909 117),Z3488,(R (R Z4902 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5420 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1205 u20 20),(R Z7043 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2448 u109 109) u112 112) u127 127),Z3825⟩,⟨⟨Z450,(R (R Z5569 u112 112) u120 120),Z450,Z450⟩,⟨Z1461,(R (R Z7783 u44 44) u108 108),Z1461,Z1461⟩,(R u117 Z2761 117),Z4387⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5729 u102 102) u109 109) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4773 u102 102)⟩,⟨⟨(R u84 Z1005 84),(R (R Z5862 u114 114) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u71 Z2010 71),Z3548,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5453 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1274 121),Z7334,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3875⟩,⟨⟨Z515,(R (R Z5607 u102 102) u127 127),Z515,Z515⟩,Z1581,Z2842,(R Z4447 u114 114)⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5771 u106 106) u112 112) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1805,Z3323,(R Z4820 u114 114)⟩,⟨⟨(R u84 Z1022 84),Z6867,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2053,Z3596,(R Z5282 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5300 u114 114) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1056 117),Z6905,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2081 u112 112) u120 120),Z3618⟩,⟨⟨(R u7 Z310 7),(R (R Z5461 u102 102) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1288,(R Z7448 u28 28),Z1288,Z1288⟩,(R u54 Z2572 54),Z3885⟩,⟨⟨Z540,(R Z5622 u120 120),Z540,Z540⟩,Z1591,(R u117 Z2864 117),(R (R Z4521 u102 102) u109 109)⟩,⟨⟨Z801,(R (R Z5780 u106 106) u120 120),Z801,Z801⟩,Z1817,Z3333,(R Z4843 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5339 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u118 118),Z6968,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3708⟩,⟨⟨(R u7 Z338 7),(R Z5497 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z7567,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2656,(R Z4231 u114 114)⟩,⟨⟨Z586,(R (R Z5665 u106 106) u112 112),Z586,Z586⟩,(R (R Z1654 u94 94) u128 128),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4595 u112 112)⟩,⟨⟨Z882,(R Z5808 u120 120),Z882,Z882⟩,Z1851,Z3413,(R (R Z4883 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5387 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z7006,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2319 u46 46) u61 61),Z3759⟩,⟨⟨(R u1 Z396 1),(R Z5531 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1428 84),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2674,(R Z4328 u102 102)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z5709 u102 102) u106 106) u109 109),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,(R u65 Z1704 65),(R u57 Z3032 57),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5840 u112 112) u114 114) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u54 Z1936 54),Z3500,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5428 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1220 84),(R Z7192 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3840⟩,⟨⟨Z469,(R Z5578 u120 120),Z469,Z469⟩,⟨(R (R Z1495 u94 94) u125 125),Z7801,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4409 u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5740 u102 102) u114 114) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4796 u120 120)⟩,⟨⟨(R u84 Z1011 84),Z6719,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u71 Z2019 71),Z3569,(R (R Z5261 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5310 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z6920,Z1076,Z1076⟩,(R u57 Z2089 57),Z3635⟩,⟨⟨(R u71 Z321 71),(R Z5468 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7501,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2613,(R Z4025 u114 114)⟩,⟨⟨Z545,(R (R Z5637 u112 112) u127 127),Z545,Z545⟩,(R Z1603 u127 127),Z2884,(R (R Z4530 u102 102) u114 114)⟩,⟨⟨(R u1 Z821 1),(R (R Z5790 u109 109) u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1822,Z3341,(R Z4854 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5351 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z6976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2210 u44 44),Z3716⟩,⟨⟨(R u7 Z343 7),(R (R Z5507 u120 120) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z7636,Z1389,Z1389⟩,Z2660,Z4263⟩,⟨⟨(R Z597 u108 108),(R (R Z5681 u109 109) u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,(R u1 Z1663 1),(R u121 Z2961 121),(R (R Z4627 u109 109) u114 114)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5817 u109 109) u112 112) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1865 u108 108),Z3427,(R Z4889 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5403 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z7021,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2403,Z3764⟩,⟨⟨(R u65 Z421 65),(R (R Z5541 u102 102) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1434 84),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2683,(R Z4359 u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5714 u102 102) u106 106) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1723,(R u121 Z3048 121),(R Z4688 u114 114)⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5851 u112 112) u120 120) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1986 7),Z3506,(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5433 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2507,Z3860⟩,⟨⟨Z480,(R Z5592 u114 114),Z480,Z480⟩,⟨Z1553,(R (R Z7814 u44 44) u108 108),Z1553,Z1553⟩,(R u62 (R u54 Z2787 54) 62),(R Z4419 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5745 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1788,(R (R Z3232 u61 61) u64 64),(R Z4806 u112 112)⟩,⟨⟨(R u84 Z1015 84),(R (R Z6852 u44 44) u108 108),(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2030,Z3575,(R Z5266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5314,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z6926,Z1088,Z1088⟩,(R u57 Z2100 57),Z3649⟩,⟨⟨(R u71 Z326 71),Z5479,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z7508 u44 44) u108 108),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2626,Z4196⟩,⟨⟨Z551,(R (R Z5642 u114 114) u127 127),Z551,Z551⟩,Z1614,(R u54 Z2891 54),(R (R Z4542 u102 102) u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R Z5796 u112 112) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1830,Z3375,(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5367 u102 102) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z6981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2237 u108 108),Z3735⟩,⟨⟨(R u71 Z363 71),(R Z5511 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z7642,Z1393,Z1393⟩,Z2664,(R Z4291 u114 114)⟩,⟨⟨(R u78 Z628 78),(R (R Z5695 u114 114) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u65 Z1689 65),Z3018,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z5823 u109 109) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1869 u108 108),Z3469,(R Z4895 u120 120)⟩⟩,⟨⟨⟨Z163,(R Z5415 u120 120),Z163,Z163⟩,⟨Z1196,(R (R Z7031 u44 44) u108 108),Z1196,Z1196⟩,Z2413,Z3821⟩,⟨⟨(R u65 Z430 65),(R Z5556 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1439,(R (R (R Z7765 u28 28) u44 44) u108 108),Z1439,Z1439⟩,(R u84 Z2702 84),(R Z4379 u102 102)⟩,⟨⟨(R u7 Z719 7),(R (R Z5724 u102 102) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1733,(R Z3069 u127 127),(R Z4723 u120 120)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5856 u114 114) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1996 7),Z3545,(R Z5232 u120 120)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5441,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1268 121),Z7309,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2547 121),Z3864⟩,⟨⟨Z499,(R (R Z5601 u102 102) u112 112),Z499,Z499⟩,⟨Z1564,(R (R Z7828 u44 44) u108 108),Z1564,Z1564⟩,Z2825,(R Z4439 u109 109)⟩,⟨⟨Z777,(R Z5756 u106 106),Z777,Z777⟩,Z1794,Z3319,Z4811⟩,⟨⟨(R u84 Z1019 84),Z6861,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2047,Z3591,(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5321 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z6950,Z1103,Z1103⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3689⟩,⟨⟨(R u71 Z332 71),(R (R Z5491 u112 112) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z7518 u44 44) u108 108),Z1341,Z1341⟩,Z2637,(R Z4216 u106 106)⟩,⟨⟨Z575,(R Z5652 u127 127),Z575,Z575⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2940 57),(R (R Z4567 u106 106) u114 114)⟩,⟨⟨(R u65 Z856 65),(R (R Z5801 u112 112) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1842 u44 44),Z3386,(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5379 u106 106) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z6995 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2241,Z3754⟩,⟨⟨(R u71 Z367 71),Z5519,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1424,(R (R Z7708 u44 44) u108 108),Z1424,Z1424⟩,Z2668,Z4316⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z5700,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,(R u65 Z1698 65),(R u57 Z3022 57),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨Z932,(R (R Z5831 u109 109) u127 127),Z932,Z932⟩,(R (R Z1919 u102 102) u109 109),Z3489,Z5193⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5421 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1207 u20 20),(R Z7072 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2450 u109 109) u112 112) u127 127),Z3830⟩,⟨⟨Z456,(R Z5572 u114 114),Z456,Z456⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7787 u44 44) u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u117 Z2764 117),(R Z4391 u109 109)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5732 u102 102) u112 112) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1760 u102 102) u106 106),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4774 u106 106)⟩,⟨⟨(R u84 Z1006 84),(R Z5866 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u71 Z2012 71),Z3563,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z5454 u102 102) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1276 121),Z7338,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2563,Z3880⟩,⟨⟨Z518,(R (R Z5611 u106 106) u114 114),Z518,Z518⟩,Z1582,Z2843,(R Z4459 u120 120)⟩,⟨⟨(R u78 Z785 78),(R (R Z5774 u106 106) u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,Z1813,Z3325,(R Z4825 u127 127)⟩,⟨⟨Z1023,(R (R Z6874 u44 44) u108 108),Z1023,Z1023⟩,Z2054,Z3613,(R (R Z5289 u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5301 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),Z6908,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3619⟩,⟨⟨(R u7 Z314 7),(R (R Z5463 u102 102) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u54 Z2573 54),Z3886⟩,⟨⟨Z541,(R Z5624 u127 127),Z541,Z541⟩,Z1600,(R (R Z2876 u120 120) u127 127),(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R Z809 u112 112),(R (R Z5782 u106 106) u127 127),(R Z809 u112 112),(R Z809 u112 112)⟩,Z1818,Z3334,(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5341 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6971,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2189,Z3710⟩,⟨⟨(R u7 Z340 7),(R (R Z5498 u114 114) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1368,Z1368⟩,Z2657,(R Z4232 u114 114)⟩,⟨⟨Z593,(R (R Z5669 u106 106) u120 120),Z593,Z593⟩,(R (R Z1655 u94 94) u128 128),(R u121 Z2955 121),(R Z4609 u120 120)⟩,⟨⟨(R Z885 u20 20),(R Z5810 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1854,Z3422,(R Z4884 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5389 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z7013,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2320 u46 46) u61 61),Z3760⟩,⟨⟨(R u1 Z398 1),(R (R Z5536 u102 102) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1429 84),(R Z7738 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2677,(R Z4347 u114 114)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z5710 u102 102) u106 106) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,Z1706,(R u57 Z3034 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5842 u112 112) u114 114) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1937,Z3501,(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5429,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1225 84),Z7203,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3854⟩,⟨⟨(R u78 Z472 78),(R Z5580 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7808 u44 44) u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R u117 Z2771 117) u125 125),(R Z4411 u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z5741 u102 102) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1765,(R (R Z3121 u108 108) u122 122),Z4799⟩,⟨⟨(R u84 Z1012 84),Z6794,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u71 Z2021 71),Z3570,(R (R Z5262 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5311 u120 120) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z6921,Z1077,Z1077⟩,(R u57 Z2091 57),Z3641⟩,⟨⟨(R u71 Z322 71),(R (R Z5470 u106 106) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1317,Z7503,Z1317,Z1317⟩,Z2614,Z4044⟩,⟨⟨Z546,(R Z5638 u114 114),Z546,Z546⟩,(R Z1604 u127 127),Z2885,(R (R Z4531 u102 102) u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z5791 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1824,Z3351,(R (R Z4856 u102 102) u120 120)⟩⟩,⟨⟨⟨Z61,(R Z5360 u120 120),Z61,Z61⟩,⟨(R u7 Z1135 7),(R (R Z6978 u44 44) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2212 u44 44),Z3719⟩,⟨⟨(R u7 Z344 7),(R Z5508 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,Z7637,Z1390,Z1390⟩,Z2661,(R Z4276 u106 106)⟩,⟨⟨(R Z598 u108 108),(R (R Z5687 u112 112) u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u1 Z1672 1),(R u121 Z2962 121),(R (R Z4639 u109 109) u120 120)⟩,⟨⟨Z895,(R (R Z5818 u109 109) u112 112),Z895,Z895⟩,(R Z1866 u108 108),Z3434,(R (R Z4891 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5405 u114 114) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z7023 u44 44) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2404,Z3787⟩,⟨⟨(R u65 Z422 65),(R (R Z5548 u106 106) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2691 u20 20),Z4364⟩,⟨⟨(R u7 Z713 7),(R (R Z5715 u102 102) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1724,(R u121 Z3058 121),(R (R Z4689 u114 114) u127 127)⟩,⟨⟨(R u84 Z998 84),(R (R Z5852 u112 112) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1987 7),Z3519,Z5220⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5434,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z7261 u44 44) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨(R u78 Z483 78),(R Z5597 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1554,(R (R Z7823 u44 44) u108 108),Z1554,Z1554⟩,(R u62 (R u54 Z2789 54) 62),(R Z4427 u102 102)⟩,⟨⟨Z758,(R (R Z5750 u102 102) u120 120),Z758,Z758⟩,Z1790,(R (R Z3233 u61 61) u64 64),(R Z4807 u114 114)⟩,⟨⟨(R u84 Z1016 84),Z6856,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2041,Z3577,(R (R Z5267 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5316 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1089 54),Z6929,(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u121 Z2123 121),Z3651⟩,⟨⟨(R u71 Z329 71),(R Z5480 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7510,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2632,Z4200⟩,⟨⟨Z557,(R Z5644 u120 120),Z557,Z557⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u54 Z2894 54),(R Z4548 u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z5797 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1831,Z3382,(R Z4869 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5370 u102 102) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z6983,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2238 u108 108),Z3737⟩,⟨⟨(R u71 Z364 71),Z5512,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1421,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1421,Z1421⟩,Z2665,Z4308⟩,⟨⟨(R u78 Z631 78),(R Z5696 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u65 Z1692 65),(R u57 Z3019 57),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨Z907,(R (R (R Z5825 u109 109) u114 114) u120 120),Z907,Z907⟩,(R Z1870 u108 108),Z3471,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5416 u120 120) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1197,(R (R Z7032 u44 44) u108 108),Z1197,Z1197⟩,Z2423,Z3823⟩,⟨⟨(R u65 Z431 65),(R Z5558 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1440 84),(R (R Z7772 u44 44) u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u84 Z2712 84),(R Z4380 u102 102)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5725 u102 102) u109 109) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1735,Z3071,(R Z4724 u120 120)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5860 u114 114) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1997 7),Z3546,(R Z5234 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5442 u127 127),Z270,Z270⟩,⟨(R u121 Z1270 121),Z7320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨Z503,(R (R Z5602 u102 102) u114 114),Z503,Z503⟩,⟨Z1566,(R (R Z7843 u44 44) u108 108),Z1566,Z1566⟩,Z2830,(R Z4443 u112 112)⟩,⟨⟨Z778,(R (R Z5758 u106 106) u120 120),Z778,Z778⟩,Z1796,Z3321,(R Z4812 u127 127)⟩,⟨⟨(R u84 Z1020 84),Z6864,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2048,Z3593,(R Z5277 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5324 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z6955 u44 44) u108 108),Z1105,Z1105⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3690⟩,⟨⟨(R u71 Z333 71),(R Z5492 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R (R (R Z7527 u28 28) u44 44) u108 108),Z1358,Z1358⟩,Z2645,Z4220⟩,⟨⟨Z577,(R (R Z5653 u102 102) u106 106),Z577,Z577⟩,Z1638,(R u57 Z2941 57),(R Z4584 u106 106)⟩,⟨⟨Z859,(R Z5802 u114 114),Z859,Z859⟩,(R Z1843 u44 44),Z3388,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5381 u106 106) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2308,Z3756⟩,⟨⟨(R u71 Z369 71),(R Z5526 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1425 84),(R (R Z7727 u44 44) u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2669,Z4319⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5705 u120 120),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,(R u65 Z1700 65),(R u57 Z3029 57),(R Z4673 u114 114)⟩,⟨⟨Z935,(R (R (R Z5836 u109 109) u120 120) u127 127),Z935,Z935⟩,Z1925,Z3491,(R Z5197 u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5422,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1209 84),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),Z3833⟩,⟨⟨Z460,(R (R Z5574 u114 114) u120 120),Z460,Z460⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7792 u44 44) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4392 u109 109)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5735 u102 102) u112 112) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1761 u102 102) u114 114),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4778 u114 114)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5867 u120 120) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2013 71),Z3564,(R Z5244 u120 120)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5456 u102 102) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),Z7340,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2564,Z3881⟩,⟨⟨Z522,(R (R Z5614 u106 106) u120 120),Z522,Z522⟩,Z1584,(R Z2848 u53 53),Z4464⟩,⟨⟨(R u78 Z787 78),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,Z1814,Z3326,(R Z4832 u114 114)⟩,⟨⟨Z1044,Z6876,Z1044,Z1044⟩,(R (R (R Z2077 u102 102) u112 112) u120 120),Z3614,(R Z5290 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15228 ok15228)
