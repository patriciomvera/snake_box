import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29680 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6711476235) (lf 7674737338654227218470) (lf 155653)) (node (lf 10847144912192639614982) (lf 963862685005971496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990906280989769868) (lf 981886981804605498) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192074449) (lf 1130525566220091472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552835717) (lf 8633832914803465977880) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511405016791359471638) (lf 1053958868151599188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 8560172030501967134728) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957885309060) (lf 8855401009271242670104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 918833285130944564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 1130517864806744072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 7969885229540465754124) (lf 3342667) (lf 3342667))) (node (node (lf 1279039888305635340) (lf 8855392004271011168284) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687899719) (lf 963870381587365942) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 138003608223776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1008889885857349643) (lf 7010510430214329516058) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 1089541) (lf 116556688949259) (lf 8781505959779352690736) (lf 1089541)) (node (lf 3288670245) (lf 8265096200508301541416) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418185) (lf 116554944118856) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 675614713043927048) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 6715425574329711493144) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 1008923972731666518) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 675616912067182604) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 1080947481909264408) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 8855355988668131672116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1130525561656688652) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 882786895388737556) (lf 3359067) (lf 3359067))) (node (node (lf 4228112411) (lf 6715389554328785485864) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 954863183272247350) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 1130525563401519142) (lf 7449960523) (lf 7449960523)) (node (lf 85770362912779) (lf 8781650062872800903194) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 11074183301) (lf 1053965465221333003) (lf 8191327250706466537534) (lf 11074183301)) (node (lf 128104447385737) (lf 8634058103580927934504) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 8456536136) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 972852292208558088) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 7822239225953552613400) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 8486511174787770613804) (lf 3959840787) (lf 3959840787)) (node (lf 14564368537) (lf 1035947769519194202) (lf 14564368537) (lf 14564368537)) (node (lf 3506473) (lf 8559982881516640485388) (lf 3506473) (lf 3506473))) (node (node (lf 5972893705) (lf 8633850931400998748188) (lf 5972893705) (lf 5972893705)) (node (lf 516129) (lf 963869284760207412) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 999881586956828694) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 7896017203845363302440) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527523827993837576) (lf 8855419040162426601526) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 925803) (lf 1130514568956166192) (lf 925803) (lf 925803)) (node (lf 94566456066059) (lf 891820483057057824) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 10201669764) (lf 6641530511643681980440) (lf 8560289158177139441734) (lf 10201669764)) (node (lf 15772000427) (lf 1053934680238014504) (lf 15772000427) (lf 15772000427)) (node (lf 1531272257522515988) (lf 1035940071327170636) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2048220) (lf 8781397851398063046664) (lf 2048220) (lf 2048220))) (node (node (lf 117108525670547) (lf 83569595187224) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 7896026217641687826484) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 131949851967588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 7305676342096147333132) (lf 3506491) (lf 3506491))) (node (node (lf 85232590831888008332066826) (lf 8043600157037493141532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 1035926878798266420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 7969876227838769135638) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499043) (lf 8486322021404397453352) (lf 99517413499043) (lf 99517413499043)) (node (lf 128656552321218) (lf 981886979388538938) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076833871) (lf 1130517868833275972) (lf 61030076833871) (lf 61030076833871)) (node (lf 100062269456395) (lf 7969876235535350530084) (lf 100062269456395) (lf 100062269456395))))) (node (node (node (node (lf 286731) (lf 981896874993221643) (lf 8560226090190170095654) (lf 286731)) (node (lf 15503532199) (lf 1035920280117641256) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 1053944574500438074) (lf 5436465223) (lf 5436465223)) (node (lf 132507124957360) (lf 1130534362850115672) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 112161729912964) (lf 6715389545532692463640) (lf 112161729912964) (lf 112161729912964)) (node (lf 96768634421388) (lf 819749696892747820) (lf 96768634421388) (lf 96768634421388)) (node (lf 122610110881943) (lf 8855473099850629562452) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 8560181037701221892104) (lf 3195149) (lf 3195149))) (node (node (lf 84023517438318590189256710) (lf 8855419023669752184856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421737) (lf 98962757976116) (lf 3691421737) (lf 3691421737)) (node (lf 69825364451415) (lf 1130534357481406472) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244369) (lf 8781559983183671934988) (lf 3244369) (lf 3244369))) (node (node (lf 121506572230797) (lf 8634058096983858167836) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848774) (lf 1053942375476953142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1130507971080994852) (lf 57731273498697) (lf 57731273498697)) (node (lf 756690501989793803) (lf 7674611231267590848538) (lf 756690501989793803) (lf 756690501989793803)))) (node (node (node (lf 4630585349) (lf 1053959967663112203) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 3288670217) (lf 8855392010868080934952) (lf 3288670217) (lf 3288670217)) (node (lf 101553310987325458780586000) (lf 117654455763016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 7231799291609604079624) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 7822230218754297856024) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 8855355984270085161004) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332425) (lf 117656200708182) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 7453160222693544607756) (lf 3375389) (lf 3375389))) (node (node (lf 2214797335) (lf 7822176177757792567324) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 8265096207105371308084) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 137998641659924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490139) (lf 1071938082556870676) (lf 3490139) (lf 3490139))) (node (node (lf 6375858207) (lf 7895981175048344272936) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 954863185017077814) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1130507971483648042) (lf 61030076801067) (lf 61030076801067)) (node (lf 954855485616750603) (lf 972868784883023904) (lf 954855485616750603) (lf 954855485616750603)))) (node (node (node (lf 188423) (lf 128649974808587) (lf 8191246189211708604484) (lf 188423)) (node (lf 8560081976655523119240) (lf 8486511172588747358248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430150867) (lf 1080992560946430024) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 819738701776470040) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1053936877919043628) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 1035951066443448416) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 792710503452639244) (lf 3260715) (lf 3260715))) (node (node (lf 119307280490633) (lf 7896017197248293535772) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 981883683269722164) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 1130512368188047382) (lf 6913024035) (lf 6913024035)) (node (lf 3424615) (lf 7305658333195195957270) (lf 3424615) (lf 3424615))) (node (node (lf 15235113123) (lf 8486313014205142695976) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 8855446061760190873654) (lf 58829979639883) (lf 58829979639883)) (node (lf 925797) (lf 1130531061630828592) (lf 925797) (lf 925797)) (node (lf 918833285130780683) (lf 972891874627551264) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 106507) (lf 6346436649659320827928) (lf 8781623070961850581072) (lf 106507)) (node (lf 129205167022243) (lf 7527082324569524437036) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311307415701) (lf 8855473095452583051340) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563509310) (lf 7969786148149640167432) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516071190661) (lf 918817893578801176) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148048020) (lf 8486322028001467220020) (lf 12148048020) (lf 12148048020)) (node (lf 15101305051) (lf 1130480481410842632) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 7453277316283856453644) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 8855256896282189807644) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 837769591081353270) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 1130522264061280282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359103) (lf 8781541974282720559126) (lf 3359103) (lf 3359103))) (node (node (lf 99517413499013) (lf 837761894499958824) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 102263037689914) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541540430) (lf 1130534361507938372) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 102259413696523) (lf 8191327236412815376420) (lf 102259413696523) (lf 102259413696523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053954470104891403) (lf 8560289140584953397286) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 7822338313941447966760) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 1035930177333149754) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 5460866824533992112136) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 7822194189957278826520) (lf 253969) (lf 253969)) (node (lf 1958065) (lf 837764093523214380) (lf 1958065) (lf 1958065)) (node (lf 122609976533143) (lf 1080980467258097748) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 8560226073697495678984) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 1008889887871205400) (lf 118209782161559) (lf 118209782161559)) (node (lf 434217) (lf 98964502806580) (lf 434217) (lf 434217)) (node (lf 105785658228184424664121374) (lf 137998104789004) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424597) (lf 8781695091172493295628) (lf 3424597) (lf 3424597))) (node (node (lf 120956816408716) (lf 1080949679992897564) (lf 120956816408716) (lf 120956816408716)) (node (lf 126458200121538) (lf 7896125297933001785398) (lf 126458200121538) (lf 126458200121538)) (node (lf 57731139051561) (lf 1130496976098770982) (lf 57731139051561) (lf 57731139051561)) (node (lf 918820090991050763) (lf 8191147086930162090010) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 2483200005) (lf 119853479051275) (lf 7305793463174249873470) (lf 2483200005)) (node (lf 89464347790445215167578120) (lf 963862685945610280) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 132506252353741) (lf 1008926169741606984) (lf 132506252353741) (lf 132506252353741)) (node (lf 1126035161941164210) (lf 8191029983444245594120) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1812111379) (lf 810731502521712664) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 8855392013067104190508) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509781) (lf 1080981566769725526) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522845) (lf 6125012663782550487052) (lf 3522845) (lf 3522845))) (node (node (lf 5972893719) (lf 8633832917002489233436) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 8855392017465150701620) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401054597152) (lf 1130507970007253012) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375457) (lf 693636808134836246) (lf 3375457) (lf 3375457))) (node (node (lf 6509830173) (lf 8633850937998068514856) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745221) (lf 8486466144289054965814) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962059) (lf 1130517867088445482) (lf 131407411962059) (lf 131407411962059)) (node (lf 810742494416699403) (lf 891809487940616224) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 40134926016521) (lf 1053968763756265483) (lf 8191291225207982391364) (lf 40134926016521)) (node (lf 1400875) (lf 1035920280117870632) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 954875277900152908) (lf 14698602707) (lf 14698602707)) (node (lf 2015464) (lf 8191093033839028895752) (lf 2015464) (lf 2015464))) (node (node (lf 46731190542357) (lf 819738703521300504) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 8855473106447699329120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 909804095509102604) (lf 3391797) (lf 3391797))) (node (node (lf 118757524668552) (lf 8486313007608072929308) (lf 118757524668552) (lf 118757524668552)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 7010555464011580047382) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 6863008542915004121128) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 1080963973644058678) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 827437) (lf 1130514569895690302) (lf 827437) (lf 827437)) (node (lf 98962757812235) (lf 1044957166320730144) (lf 98962757812235) (lf 98962757812235)))) (node (node (node (lf 1155085) (lf 756688305114120216) (lf 8781695136252470034526) (lf 1155085)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 972894631594852500) (lf 963886875201421396) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3219847) (lf 7305766411889671651336) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 8043735262827291246616) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 837768491569725492) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 1130493675550572552) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 7305766414088694906892) (lf 3293511) (lf 3293511))) (node (node (lf 981886983818403986) (lf 8043618171436002656284) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289283) (lf 8264979114614571089974) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118569510) (lf 137999849668640) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473791) (lf 8781623039076013375510) (lf 3473791) (lf 3473791))) (node (node (lf 810742502000967812) (lf 8264979106917989695528) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 8855392020763685584954) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 1130525565549002822) (lf 131957436268774) (lf 131957436268774)) (node (lf 981886979388424203) (lf 8560081975002093977638) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 1335443) (lf 963886874261880843) (lf 8191210146121038413866) (lf 1335443)) (node (lf 26940786663433) (lf 8633995053186144632872) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 112156897542216) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 5682263782215928414216) (lf 679987) (lf 679987))) (node (node (lf 9961593097067841011718) (lf 8486276976612030644248) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1564839) (lf 8633913990591875072044) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 981902374967394390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 963870386017198226) (lf 83571340247064) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405152774043533336) (lf 8265060178308352278580) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123160269373654) (lf 1130500272888872972) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359063) (lf 7305604288900155785236) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 1035913684658733084) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 918834387998048310) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257833) (lf 1130512369261789222) (lf 15638257833) (lf 15638257833)) (node (lf 1008892084880637963) (lf 8781505947684724785178) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 13221568645) (lf 1080983764853276683) (lf 7674737351848366751806) (lf 13221568645)) (node (lf 128104984289447) (lf 963862687690440744) (lf 128104984289447) (lf 128104984289447)) (node (lf 131956429430988) (lf 1080987063388209224) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523800631) (lf 855758700152094728) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 810731504266543128) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8486484153190006341676) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 1053962166686482522) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211559) (lf 7231817308207136849932) (lf 3211559) (lf 3211559))) (node (node (lf 5972893717) (lf 774704902646890524) (lf 5972893717) (lf 5972893717)) (node (lf 11732696719070832541726) (lf 963869283015376948) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709958095064) (lf 1130534358286712852) (lf 123709958095064) (lf 123709958095064)) (node (lf 3514795) (lf 855766396733489174) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 6862999535715749363752) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 8265123229802647207990) (lf 48933703852041) (lf 48933703852041)) (node (lf 1126030764498763946) (lf 1130534359763107882) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 918828887084204043) (lf 936853181466918944) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 79791760605864921497911300) (lf 128651317035019) (lf 8191291226307494019142) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 8634112146776456478760) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569875) (lf 963882478899740748) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 7305658325498614562824) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 918817891968155672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187621) (lf 1080958477025542188) (lf 3557187621) (lf 3557187621)) (node (lf 121510733373595) (lf 1080990361923141732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277113) (lf 6272640659568023879692) (lf 3277113) (lf 3277113))) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1080962874132430900) (lf 14161600707) (lf 14161600707)) (node (lf 6778806341) (lf 1130494776270176282) (lf 6778806341) (lf 6778806341)) (node (lf 3391859) (lf 8191210135125922136086) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275589) (lf 7896026211044618059816) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314784459) (lf 1035927978309894198) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 1130531062570352702) (lf 69826572574827) (lf 69826572574827)) (node (lf 837769590141796363) (lf 8191147092427720228900) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 81000833945388945089052676) (lf 8043537104443686584344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703013) (lf 8855247897879028072492) (lf 3288703013) (lf 3288703013)) (node (lf 48934106488855) (lf 981901275455766612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 7822122132367603810436) (lf 954846692342661144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 8264979113515059462196) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 1130507969201946632) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 8191210129628363997196) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236557) (lf 981870486714122268) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561454579844) (lf 8855274924974350483510) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288199) (lf 138001997414432) (lf 135805324288199) (lf 135805324288199)) (node (lf 756688302966505483) (lf 891797393312579610) (lf 756688302966505483) (lf 756688302966505483))) (node (node (lf 56628540137507) (lf 8855274917277769089064) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301325) (lf 8265123232001670463546) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 1130522267282505802) (lf 62129856913457) (lf 62129856913457)) (node (lf 1080966172666970123) (lf 8191210143922015158310) (lf 1080966172666970123) (lf 1080966172666970123)))))) (node (node (node (node (node (lf 286725) (lf 126450682888203) (lf 8191246172719034187814) (lf 286725)) (node (lf 11342766243) (lf 981877083783888936) (lf 11342766243) (lf 11342766243)) (node (lf 990904631520952460) (lf 1008908577824047162) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507191877809) (lf 1130531063778312272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552966797) (lf 8855193843688383250456) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470564) (lf 7896026213243641315372) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311441748167) (lf 1080980466318475348) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 963853891597418520) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 954862082686779444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 1130522262853320712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440973) (lf 8191246158425383026700) (lf 3440973) (lf 3440973))) (node (node (lf 1279038238836817932) (lf 963856088875843612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687883331) (lf 981884780365283382) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 138004682096672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1035911484024225803) (lf 7674593216869081333786) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 872488965) (lf 981902372551442443) (lf 7305793455477668479024) (lf 872488965)) (node (lf 26940786647049) (lf 954855486690852904) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 1080980466318344264) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 6124994647185017716744) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 6862999526919656341528) (lf 3288473609) (lf 3288473609)) (node (lf 3288703017) (lf 8265060173910305767468) (lf 3288703017) (lf 3288703017)) (node (lf 53332287348809) (lf 1035945568885309526) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 6346436651858344083484) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814563866) (lf 918833288486420532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018385) (lf 1130534357749841932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391835) (lf 891794094777696276) (lf 3391835) (lf 3391835))) (node (node (lf 6375596059) (lf 774711499716657192) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 8486457137089800208438) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 1130531060959739942) (lf 7449960491) (lf 7449960491)) (node (lf 774711497837576203) (lf 855775192826560544) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 13221666949) (lf 1080987063388209163) (lf 8781650082664010203198) (lf 13221666949)) (node (lf 128104984289417) (lf 8855419032465845207080) (lf 128104984289417) (lf 128104984289417)) (node (lf 5704933443) (lf 1053968763756265544) (lf 5704933443) (lf 5704933443)) (node (lf 2023639) (lf 999873890375434248) (lf 2023639) (lf 2023639))) (node (node (lf 12013723795) (lf 7896026202248525037592) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8634085127377715462188) (lf 12282405043) (lf 12282405043)) (node (lf 15101272217) (lf 8855491117547673960538) (lf 15101272217) (lf 15101272217)) (node (lf 3162411) (lf 8781343810401557757964) (lf 3162411) (lf 3162411))) (node (node (lf 84122774184073) (lf 6715425576528734748700) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228259873) (lf 981883681524891700) (lf 4228259873) (lf 4228259873)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 1044917583901622294) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 8043591156435308150824) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 981884782781349942) (lf 1663051) (lf 1663051)) (node (lf 876645) (lf 1130517867491098672) (lf 876645) (lf 876645)) (node (lf 819754091852234763) (lf 1044942872669356064) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 11275411588) (lf 6715317487938654404632) (lf 8781650087062056714310) (lf 11275411588)) (node (lf 129204227498147) (lf 1080956278002286632) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522401300) (lf 1053954470105088076) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438225983) (lf 7231916385199915925512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283283) (lf 1080947480969412632) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148162724) (lf 8043600170231632674868) (lf 12148162724) (lf 12148162724)) (node (lf 9224371956933029675162) (lf 8855491124144743727206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522875) (lf 7453250294686092181516) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897477251082) (lf 8264961085922410414108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 8855491096656953032756) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1130512368456482842) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 8191237156723686408214) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 8633895973994342301736) (lf 99517413531813) (lf 99517413531813)) (node (lf 128657491853515) (lf 1008908577555415098) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826438324303) (lf 1130522266879852612) (lf 69826438324303) (lf 69826438324303)) (node (lf 1035927976698888203) (lf 7969885242734605287460) (lf 1035927976698888203) (lf 1035927976698888203))))) (node (node (node (node (lf 286739) (lf 1008918473160097803) (lf 8781587019075087368230) (lf 286739)) (node (lf 127005875314855) (lf 1053934678895558696) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 102263037919290) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 1130531064717836382) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 112161730035853) (lf 6862963498122637312024) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450155) (lf 8633895976193365557292) (lf 1450155) (lf 1450155)) (node (lf 135804250415303) (lf 1035944470984310868) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 8781541966586139164680) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546404981246148614) (lf 981868290106933272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421721) (lf 1035926877187407924) (lf 3691421721) (lf 3691421721)) (node (lf 69825364451407) (lf 1130484879725854732) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342673) (lf 8191291194421656813580) (lf 3342673) (lf 3342673))) (node (node (lf 121506572181645) (lf 1008892085149630492) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 1080963973643829302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 1130512369127571492) (lf 57731273498665) (lf 57731273498665)) (node (lf 810733698323546123) (lf 8191120065332397817882) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1409392645) (lf 1080981565829988363) (lf 7969885249331675054128) (lf 1409392645)) (node (lf 7046832169) (lf 954855488435683368) (lf 7046832169) (lf 7046832169)) (node (lf 101553901283135817486237712) (lf 1035945568885194824) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 7896017195049270280216) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 918828890439909420) (lf 7583703081) (lf 7583703081)) (node (lf 53332287332377) (lf 8855473100950141190230) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391773) (lf 8191029985643268849676) (lf 3391773) (lf 3391773))) (node (node (lf 48930482233367) (lf 7895963154052764991516) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078618) (lf 954862083760619572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 1130494775867523092) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539291) (lf 7010528441314304147476) (lf 3539291) (lf 3539291))) (node (node (lf 53328528793629) (lf 8264916056523206393896) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852101) (lf 8043744286519220420662) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130511270018580522) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008898681950502923) (lf 1071947978161569824) (lf 1008898681950502923) (lf 1008898681950502923)))) (node (node (node (lf 319495) (lf 131948912345099) (lf 8560181070686570725444) (lf 319495)) (node (lf 1044928033423917192) (lf 8634085125178692206632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698586323) (lf 128651317035080) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7305649318299359805448) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 8486322012608304431128) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 1080958476085919788) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 1053965465221365856) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 855760899175350284) (lf 3178801) (lf 3178801))) (node (node (lf 84122707067016) (lf 8043591149838238384156) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033730115) (lf 1008905279289163828) (lf 5033730115) (lf 5033730115)) (node (lf 106993846205060452603936802) (lf 1130514567211335702) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3457383) (lf 7969741119849947774998) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 8633886966795087544360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1008906380545622070) (lf 58829979607107) (lf 58829979607107)) (node (lf 925773) (lf 1130534360165761072) (lf 925773) (lf 925773)) (node (lf 954862082686615563) (lf 1044949469739221024) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 221195) (lf 6641584554839210524696) (lf 8560289163674697580624) (lf 221195)) (node (lf 1053944578930204834) (lf 7822230229749414133804) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510330671253) (lf 8855491109851092566092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 8191147077034557440008) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235077) (lf 8633995044390051610648) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8633895980591412068404) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130485978969063432) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 7674638245168773726220) (lf 3178821) (lf 3178821))) (node (node (lf 102265051635858) (lf 819740902544556060) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042054213) (lf 7822257256844736544822) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1130525562596212762) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 8560226081394077073430) (lf 3383707) (lf 3383707))) (node (node (lf 810742502202319010) (lf 7822257249148155150376) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12248998395249496195084) (lf 8633995063081749282874) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192090855) (lf 1130514570432561222) (lf 132507192090855) (lf 132507192090855)) (node (lf 918836583665713163) (lf 7231916401692590342182) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 1204357) (lf 1080976068271767559) (lf 8781650069469870669862) (lf 1204357)) (node (lf 2751782949) (lf 7896125290236420390952) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 8855491099955487916090) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 5682227753418909384712) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 8043555118842196099096) (lf 253963) (lf 253963)) (node (lf 1400999) (lf 8043618180232095678508) (lf 1400999) (lf 1400999)) (node (lf 9076798002144061571270) (lf 981902373222563926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260687) (lf 8191327221019652587528) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 1035911484024848408) (lf 118209782145171) (lf 118209782145171)) (node (lf 434201) (lf 7822338320538517733428) (lf 434201) (lf 434201)) (node (lf 105785658228184424395685918) (lf 1130493675819008012) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473749) (lf 675621310113693716) (lf 3473749) (lf 3473749))) (node (node (lf 990878240020267148) (lf 85770363502620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15436792007) (lf 8043699250522946633782) (lf 15436792007) (lf 15436792007)) (node (lf 62129453998121) (lf 1130500274633703462) (lf 62129453998121) (lf 62129453998121)) (node (lf 954848888546885643) (lf 7305766421785276301338) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 9463472261) (lf 1035947767908483083) (lf 7674728344649111994430) (lf 9463472261)) (node (lf 97318121824421) (lf 8486466136592473571368) (lf 97318121824421) (lf 97318121824421)) (node (lf 131956429430988) (lf 1053962166686400584) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023543) (lf 8559964864919107715080) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 8486313005409049673752) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 963864884968865836) (lf 16174686377) (lf 16174686377)) (node (lf 14564384981) (lf 1008926170010091610) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 8855193845887406506012) (lf 18143619751945) (lf 18143619751945)) (node (lf 8523341883) (lf 954862085505450036) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212121) (lf 1130512368053829652) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408225) (lf 7010456384819777716246) (lf 3408225) (lf 3408225))) (node (node (lf 6509830169) (lf 8855211866882985787432) (lf 6509830169) (lf 6509830169)) (node (lf 48933166948361) (lf 8634040096878999814198) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 1130522265135022122) (lf 131407411765419) (lf 131407411765419)) (node (lf 819749693805658123) (lf 972874282441244704) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 40134926082057) (lf 126452293746699) (lf 8560226106682844512324) (lf 40134926082057)) (node (lf 58827831877675) (lf 1053934678895788072) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 8855392030659290234956) (lf 14430134467) (lf 14430134467)) (node (lf 2015448) (lf 6494001586253917896712) (lf 2015448) (lf 2015448))) (node (node (lf 46732801155093) (lf 837753098406936600) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 1035922480751755308) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287405265141786) (lf 1035951068054077536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 999876089398689804) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 8633886960198017777692) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1008905281033994292) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130534358420930582) (lf 15772442819) (lf 15772442819)) (node (lf 3309935) (lf 7305703369191469744150) (lf 3309935) (lf 3309935))) (node (node (lf 55528357437477) (lf 819747495990444072) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 100064014663734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 630829) (lf 1130517868430622782) (lf 630829) (lf 630829)) (node (lf 1080962874132037643) (lf 6494001601647080685604) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 24740152582149) (lf 7527028270378879615000) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288703019) (lf 810742497637990444) (lf 3288703019) (lf 3288703019)) (node (lf 990909030104334484) (lf 8486466160781729382484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3252619) (lf 7674701293364533772296) (lf 3252619) (lf 3252619))) (node (node (lf 117110136348821) (lf 8265096191712208519192) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 7527109350565335220276) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 1130494775062216712) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 7453340366678639755276) (lf 3342663) (lf 3342663))) (node (node (lf 119859250946194) (lf 8633913981795782049820) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289221) (lf 837769592960401462) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643271) (lf 138000118136864) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506559) (lf 765696601867157530) (lf 3506559) (lf 3506559))) (node (node (lf 810742502202318980) (lf 837761896379007016) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713566560397) (lf 954865384040333370) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385)) (node (lf 102261292744715) (lf 7231979452087373643814) (lf 102261292744715) (lf 102261292744715))))) (node (node (node (node (lf 1597587) (lf 116554944118795) (lf 7231979457584931782704) (lf 1597587)) (node (lf 2751782921) (lf 8855355982071061905448) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 1080976068271767624) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 666607513789169672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 8633850929201975492632) (lf 1140957193) (lf 1140957193)) (node (lf 1958055) (lf 837764097147093036) (lf 1958055) (lf 1958055)) (node (lf 1777753) (lf 1008923970986836054) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 117659959230615) (lf 8634112137980363456536) (lf 117659959230615) (lf 117659959230615)) (node (lf 1531963) (lf 918833286741590068) (lf 1531963) (lf 1531963)) (node (lf 15034212570) (lf 1130507969470382092) (lf 15034212570) (lf 15034212570)) (node (lf 3408215) (lf 8559982885914686996500) (lf 3408215) (lf 3408215))) (node (node (lf 4228128799) (lf 1053928083168247836) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 7896161326730020814902) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145129) (lf 1130514568285077542) (lf 16175145129) (lf 16175145129)) (node (lf 85768618082315) (lf 8560172040397571784730) (lf 85768618082315) (lf 85768618082315)))) (node (node (node (lf 10000375941) (lf 119855223881739) (lf 8560181067388035842110) (lf 10000375941)) (node (lf 128104447402121) (lf 8265123222106065813544) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107962577) (lf 123153758814280) (lf 16107962577) (lf 16107962577)) (node (lf 7986798679) (lf 882780298318970888) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 6863008534118911098904) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8634058105779951190060) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 119855223963738) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 2214797321) (lf 7527046286976412385308) (lf 2214797321) (lf 2214797321)) (node (lf 12819325111) (lf 8486466143189543338036) (lf 12819325111) (lf 12819325111)) (node (lf 123709958095056) (lf 1130488178931875862) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539297) (lf 882787994900365334) (lf 3539297) (lf 3539297))) (node (node (lf 2885984291) (lf 810740296735686696) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 981884781036519478) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498567338) (lf 1130507971886301232) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 954857684640038923) (lf 972881979022753824) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 79791760605869320014209030) (lf 131949851967499) (lf 8560226107782356140102) (lf 79791760605869320014209030)) (node (lf 10994736881380184383498) (lf 8855473075661373751336) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1744981) (lf 981896875664425036) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 7674593206973476683784) (lf 2056411) (lf 2056411))) (node (node (lf 99516071190675) (lf 954846689523990552) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187605) (lf 819754093060210740) (lf 3557187605) (lf 3557187605)) (node (lf 122610245066907) (lf 126452293746788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 8191102043237306908684) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 819740898920677404) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 98964503035956) (lf 15235342531) (lf 15235342531)) (node (lf 7047258181) (lf 1130496975293464602) (lf 7047258181) (lf 7047258181)) (node (lf 3506547) (lf 8560145016600784257046) (lf 3506547) (lf 3506547))) (node (node (lf 88253503491431971867082756) (lf 8043600163634562908200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314768067) (lf 8855491097756464660534) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 1130534361105285182) (lf 62129856929871) (lf 62129856929871)) (node (lf 918834384642424843) (lf 8560081973902582349860) (lf 918834384642424843) (lf 918834384642424843)))) (node (node (node (lf 81000834017446539126980612) (lf 8264898033328603856920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 810742499382820908) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 1008922871475208276) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309074) (lf 8043744270026546003992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 837768493448773684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 7305793435686459179020) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 85768618442780) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561924366468) (lf 837769594705231926) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608413863) (lf 138002265882656) (lf 128108608413863) (lf 128108608413863)) (node (lf 774702701744422923) (lf 936833390257373210) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 10846928731713944436742) (lf 837761898123837480) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121509793800333) (lf 8486484160886587736122) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 1130525565817438282) (lf 62129856716849) (lf 62129856716849)) (node (lf 102263037575179) (lf 8560145025396877279270) (lf 102263037575179) (lf 102263037575179)))))) (node (node (node (node (node (lf 548869) (lf 8456306699) (lf 8560181054193896308774) (lf 548869)) (node (lf 100616656707747) (lf 1008898681950765096) (lf 100616656707747) (lf 100616656707747)) (node (lf 990906280989720716) (lf 1008908579568877626) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506789224625) (lf 1130534362313244752) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 94568470126724) (lf 756688308737998872) (lf 94568470126724) (lf 94568470126724)) (node (lf 96768634470540) (lf 8043600165833586163756) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311441748119) (lf 116556689080404) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 7969885227341442498568) (lf 3326217) (lf 3326217))) (node (node (lf 47832447000599) (lf 8265123213309972791320) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 963869282075738164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1130525561388253192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457357) (lf 8781541968785162420236) (lf 3457357) (lf 3457357))) (node (node (lf 86322065875085) (lf 8855401011470265925660) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1008906378532159542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1130494776941264932) (lf 1908841) (lf 1908841)) (node (lf 1080947480969019403) (lf 8191102050933888303130) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 1409359877) (lf 1008923970718318603) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 2751766537) (lf 8486457129393218813992) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192777) (lf 981902372551442504) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 6493929528659879837704) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 810731500642664472) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 918828888695078956) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348761) (lf 1053959967663226966) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 7010438364923710062604) (lf 3195163) (lf 3195163))) (node (node (lf 1677910037) (lf 6715371533333206204444) (lf 1677910037) (lf 1677910037)) (node (lf 1414162721943142426) (lf 7896161325630509187124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 1130485979774369812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440987) (lf 936830091722489876) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 7527046293573482151976) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 8634031089679745056822) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181459499) (lf 1130534359494672422) (lf 7181459499) (lf 7181459499)) (node (lf 819747494782369803) (lf 882796790993436704) (lf 819747494782369803) (lf 819747494782369803)))) (node (node (node (lf 13221798021) (lf 123153758814219) (lf 7674737355146901635140) (lf 13221798021)) (node (lf 792726454291169416) (lf 981877086199955496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5704933395) (lf 1080990361923141704) (lf 5704933395) (lf 5704933395)) (node (lf 2023607) (lf 1044909887320227848) (lf 2023607) (lf 2023607))) (node (node (lf 14161207443) (lf 8043600154838469885976) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 8855446056262632734764) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905638552) (lf 1053962168028708954) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195179) (lf 747674506507845644) (lf 3195179) (lf 3195179))) (node (node (lf 119307280507029) (lf 810733699665920028) (lf 119307280507029) (lf 119307280507029)) (node (lf 401441) (lf 8634058110177997701172) (lf 401441) (lf 401441)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 7010510428015306260502) (lf 3359079) (lf 3359079))) (node (node (lf 12013838499) (lf 8264952085320225423400) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1008906378800791606) (lf 50033081294923) (lf 50033081294923)) (node (lf 876621) (lf 1130522265537675312) (lf 876621) (lf 876621)) (node (lf 837768490630152203) (lf 936857579513495584) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 92369178402948) (lf 8043483061248158040088) (lf 8191327260602071187536) (lf 92369178402948)) (node (lf 129205167038635) (lf 6715425585324827770924) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330785989) (lf 1080976068271964236) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720444884563640414) (lf 7305703361494888349704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516339658901) (lf 83571340017688) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148162708) (lf 8264961099116549947444) (lf 12148162708) (lf 12148162708)) (node (lf 9224371956933029609626) (lf 1053968765098475622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277119) (lf 8191120057635816423436) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 819740900799725596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 1053941277307781172) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 1130514567479771162) (lf 61029942616103) (lf 61029942616103)) (node (lf 3219847) (lf 7674737329858134196246) (lf 3219847) (lf 3219847))) (node (node (lf 95119098552453) (lf 8855256902879259574312) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053962173263995074) (lf 1035930175722291258) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13503521126143666995278) (lf 1130525565414785092) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 1080963973643681803) (lf 8191246171619522560036) (lf 1080963973643681803) (lf 1080963973643681803))))) (node (node (node (node (lf 548883) (lf 112156897542155) (lf 8191327237512327004198) (lf 548883)) (node (lf 15503646887) (lf 1080956277062434856) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 8634112156672061128762) (lf 7449747535) (lf 7449747535)) (node (lf 132506722107568) (lf 1130534363252768862) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 918828892453707908) (lf 774702703623634968) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450151) (lf 8855256905078282829868) (lf 1450151) (lf 1450151)) (node (lf 119311441649815) (lf 8855491114249139077204) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 7969930263337716285448) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279848181766) (lf 1008889886126374936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 450601) (lf 1053941275965325364) (lf 450601) (lf 450601)) (node (lf 69825364451359) (lf 1130485979237498892) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375445) (lf 8781587004781436207116) (lf 3375445) (lf 3375445))) (node (node (lf 86321998758028) (lf 1035913683048103964) (lf 86321998758028) (lf 86321998758028)) (node (lf 14362927298) (lf 100064014434358) (lf 14362927298) (lf 14362927298)) (node (lf 62129454243913) (lf 1130525563267301412) (lf 62129454243913) (lf 62129454243913)) (node (lf 819740897712504843) (lf 8781415875692177211418) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 2483134469) (lf 117656200593419) (lf 7969930285327948841008) (lf 2483134469)) (node (lf 57727649128457) (lf 8043744278822639026216) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553901350691461298487312) (lf 1080981565829988424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 8043591147639215128600) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 954857685714108460) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972287513) (lf 1035945570495938646) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 8781325796003048243212) (lf 3440925) (lf 3440925))) (node (node (lf 1677910025) (lf 8264898035527627112476) (lf 1677910025) (lf 1677910025)) (node (lf 1126002723126591642) (lf 8486457135990288580660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315872) (lf 1130496974890811412) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277151) (lf 7305793440084505690132) (lf 3277151) (lf 3277151))) (node (node (lf 2214830105) (lf 774711501595705384) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 1130512369530224682) (lf 58830516477995) (lf 58830516477995)) (node (lf 92365687947275) (lf 855777391849848864) (lf 92365687947275) (lf 92365687947275)))) (node (node (node (lf 581639) (lf 8456536075) (lf 8781541999571487998020) (lf 581639)) (node (lf 1044931881915957384) (lf 8855446054063609479208) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295916739) (lf 131949851967560) (lf 14295916739) (lf 14295916739)) (node (lf 16577798361) (lf 7674584199774221926408) (lf 16577798361) (lf 16577798361))) (node (node (lf 46732801122323) (lf 8633895965198249279512) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 94566456524844) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 1080987063388242016) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 882782497342226444) (lf 3211569) (lf 3211569))) (node (node (lf 118757524684948) (lf 8264952078723155656732) (lf 118757524684948) (lf 118757524684948)) (node (lf 5033746499) (lf 8486511179185817124916) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1130517865746268182) (lf 15772475619) (lf 15772475619)) (node (lf 3506539) (lf 8191102048734865047574) (lf 3506539) (lf 3506539))) (node (node (lf 1351717) (lf 8855247895680004816936) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1035927976699265078) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925741) (lf 1130511271360757822) (lf 925741) (lf 925741)) (node (lf 963869282075574283) (lf 999917870841004064) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 352267) (lf 6715371531134182948888) (lf 8560289168072744091736) (lf 352267)) (node (lf 1417261) (lf 7896017206044386557996) (lf 1417261) (lf 1417261)) (node (lf 990910679573217476) (lf 1080976069211586636) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3187075) (lf 8560081958509419560968) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 8855355973274968883224) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405351) (lf 8855256909476329340980) (lf 3691405351) (lf 3691405351)) (node (lf 14832853197) (lf 1130488177992351752) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 8191147079233580695564) (lf 3162439) (lf 3162439))) (node (node (lf 119857237680274) (lf 837755297430192156) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042086981) (lf 7896044233139708969014) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1130531060154433562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408255) (lf 8191327228716233981974) (lf 3408255) (lf 3408255))) (node (node (lf 774711505958748292) (lf 7896044225443127574568) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082885) (lf 8855355991966666555450) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194347) (lf 1130517868967493702) (lf 16175194347) (lf 16175194347)) (node (lf 954865381221548043) (lf 7305703377987562766374) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 1335429) (lf 1080976068271767563) (lf 7674701312056231444522) (lf 1335429)) (node (lf 22542605918217) (lf 8043699242826365239336) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1053944575842664506) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 630578716770140168) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 8264916047727113371672) (lf 647179) (lf 647179)) (node (lf 1564843) (lf 837764095402262572) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571222) (lf 8486484176279750525014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 8560262102494514708488) (lf 3293455) (lf 3293455))) (node (node (lf 100065759912082) (lf 1053925882802765848) (lf 100065759912082) (lf 100065759912082)) (node (lf 3557105689) (lf 7896125296833490157620) (lf 3557105689) (lf 3557105689)) (node (lf 105785658223678075989245982) (lf 1130494775330652172) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490133) (lf 7010438369321756573716) (lf 3490133) (lf 3490133))) (node (node (lf 120956816359564) (lf 8634112140179386712092) (lf 120956816359564) (lf 120956816359564)) (node (lf 126458200121538) (lf 918834386253217846) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175145191) (lf 1130507971215212582) (lf 16175145191) (lf 16175145191)) (node (lf 963856087935844363) (lf 7453340374375221149722) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 10000343173) (lf 1053962166686400519) (lf 7969876249829001691198) (lf 10000343173)) (node (lf 92919941079177) (lf 8634040089182418419752) (lf 92919941079177) (lf 92919941079177)) (node (lf 15034097868) (lf 119855223881800) (lf 15034097868) (lf 15034097868)) (node (lf 8523800679) (lf 693629111553441800) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 8633886957998994522136) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833321) (lf 8855401020266358947884) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441764505) (lf 8486511200076538052698) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309861) (lf 6493947545257412608012) (lf 3309861) (lf 3309861))) (node (node (lf 2214797333) (lf 756690507761254428) (lf 2214797333) (lf 2214797333)) (node (lf 8523341879) (lf 8043744285419708792884) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179345) (lf 1130514567077117972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440993) (lf 747680004065984534) (lf 3440993) (lf 3440993))) (node (node (lf 87046200935750735069642768) (lf 774711503340535848) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 8855401025763917086774) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 1130525563669954602) (lf 129207851638955) (lf 129207851638955)) (node (lf 837764092583575563) (lf 882809985133166624) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 79790579942186610048679940) (lf 1080992560946429959) (lf 8560262135479863541828) (lf 79790579942186610048679940)) (node (lf 58827831861283) (lf 1080956277062664232) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430134419) (lf 963882477154910284) (lf 14430134419) (lf 14430134419)) (node (lf 16510681304) (lf 7010510420318724866056) (lf 16510681304) (lf 16510681304))) (node (node (lf 46732801187861) (lf 8855274908481676066840) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 8855491092258906521644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610379350171) (lf 1080987064327864416) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522869) (lf 1044912086343483404) (lf 3522869) (lf 3522869))) (node (node (lf 32437673631771) (lf 8855247889082935050268) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 1035926877187637300) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 137999044313114) (lf 15772442787) (lf 15772442787)) (node (lf 3482023) (lf 7305766419586253045782) (lf 3482023) (lf 3482023))) (node (node (lf 55528894308389) (lf 7527091329569755938856) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410282221763) (lf 8634112154473037873206) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1130522266477199422) (lf 1957999) (lf 1957999)) (node (lf 98964502642699) (lf 8560036937906308562980) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 42334217805837) (lf 7822176175558769311768) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 8486313016404165951532) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573102740) (lf 8855401042256591503444) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260675) (lf 7969849198544423469064) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283269) (lf 954846690597830680) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 7822257255745224917044) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 1130496974085505032) (lf 15101304989) (lf 15101304989)) (node (lf 3375433) (lf 7674701295563557027852) (lf 3375433) (lf 3375433))) (node (node (lf 1286173) (lf 8855274910680699322396) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 8486340043499488362550) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643239) (lf 138000520839200) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539327) (lf 855768595756744730) (lf 3539327) (lf 3539327))) (node (node (lf 1368103) (lf 8486340035802906968104) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 8855401027962940342330) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211049) (lf 1130534361642156102) (lf 7584211049) (lf 7584211049)) (node (lf 1035930175722176523) (lf 7305766428382346068006) (lf 1035930175722176523) (lf 1035930175722176523))))) (node (node (node (node (lf 1597603) (lf 1035944469373550603) (lf 7305766433879904206896) (lf 1597603)) (node (lf 7046766631) (lf 7896161319033439420456) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412361) (lf 963886874261880904) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 7010429355525432049672) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 8855211858086892765208) (lf 2214731789) (lf 2214731789)) (node (lf 1958079) (lf 94564711465004) (lf 1958079) (lf 1958079)) (node (lf 53332287348821) (lf 8486511197877514797142) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 117659959222418) (lf 8855473066865280729112) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 8486421107193269551156) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212566) (lf 1130512367516958732) (lf 15034212566) (lf 15034212566)) (node (lf 3424599) (lf 792714901499150356) (lf 3424599) (lf 3424599))) (node (node (lf 6375612447) (lf 1080949680932519964) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 8043735279319965663286) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582760) (lf 1130517866820010022) (lf 131957033582760) (lf 131957033582760)) (node (lf 1035913683047514123) (lf 8191246166121964421146) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 11074117765) (lf 123152013983755) (lf 7969930293024530235454) (lf 11074117765)) (node (lf 97318121808009) (lf 981877084455125032) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728595) (lf 126450683117640) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 891787497707929608) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 819738699897421848) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 981879285223211052) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 8634112174264247173210) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233353) (lf 774704904525938716) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819316918) (lf 8634040095779488186420) (lf 12819316918) (lf 12819316918)) (node (lf 123709958062288) (lf 137998775877654) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309923) (lf 891795194289324054) (lf 3309923) (lf 3309923))) (node (node (lf 6644080675) (lf 7527082322370501181480) (lf 6644080675) (lf 6644080675)) (node (lf 57730333745161) (lf 8486484158687564480566) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126029114627145898) (lf 1130511270421233712) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 981879282806915083) (lf 999903577189629984) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 92919001325701) (lf 6198808653873847435288) (lf 8191327255104513048646) (lf 92919001325701)) (node (lf 10994736881380117200906) (lf 1035920281728499752) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 1008918473428697164) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 7969741112153366380552) (lf 2056379) (lf 2056379))) (node (node (lf 117108257235091) (lf 963853888912949272) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 7527091336166825705524) (lf 3557072917) (lf 3557072917)) (node (lf 122610245001371) (lf 1080992560946430052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 8781397853597086302220) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 7822239228152575868956) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 8634112153373526245428) (lf 14161633475) (lf 14161633475)) (node (lf 6778560549) (lf 1130500273828397082) (lf 6778560549) (lf 6778560549)) (node (lf 3539315) (lf 7305793441184017317910) (lf 3539315) (lf 3539315))) (node (node (lf 95119098552483) (lf 8264961092519480180776) (lf 95119098552483) (lf 95119098552483)) (node (lf 1053962173263995074) (lf 1053942376819408950) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826572574823) (lf 1130512371275055172) (lf 69826572574823) (lf 69826572574823)) (node (lf 981884780365135883) (lf 7969849213937586257956) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 81000834017453136398098442) (lf 756688306993168408) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 819749695013699628) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 8855446078252865290324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 7969876220142187741192) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 8265105198911463276568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 8633913994989921583156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8265136760400524181660) (lf 1130512367248523272) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195211) (lf 7969876222341210996748) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 8043735265026314502172) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 918834384642572342) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 138002668584992) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 819738698689216523) (lf 1044919782924877850) (lf 819738698689216523) (lf 819738698689216523))) (node (node (lf 10847144904496058220550) (lf 918826688061177896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 990906280989769924) (lf 8634058113476532584506) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584161873) (lf 1130531063375659082) (lf 7584161873) (lf 7584161873)) (node (lf 123151745351691) (lf 7305793449980110340134) (lf 123151745351691) (lf 123151745351691)))))) (node (node (node (node (node (lf 155659) (lf 954875276826345483) (lf 8781541983078813581350) (lf 155659)) (node (lf 12282306727) (lf 92365688209448) (lf 12282306727) (lf 12282306727)) (node (lf 5436465227) (lf 1035930175722520634) (lf 5436465227) (lf 5436465227)) (node (lf 132507124957392) (lf 1130531064315183192) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 112160656171140) (lf 6641602569237720039448) (lf 112160656171140) (lf 112160656171140)) (node (lf 95119165653132) (lf 8264961094718503436332) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610110881991) (lf 8634112170965712289876) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178765) (lf 8191246156226359771144) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 981868288362102808) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450613) (lf 1008905279020531764) (lf 450613) (lf 450613)) (node (lf 53332690001951) (lf 1130531058946473992) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178833) (lf 8191264172823892541452) (lf 3178833) (lf 3178833))) (node (node (lf 121506572230805) (lf 8486484144393913319452) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 100062269603894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1130496975964553252) (lf 62129454243941) (lf 62129454243941)) (node (lf 83571339624459) (lf 7010528444612839030810) (lf 83571339624459) (lf 83571339624459)))) (node (node (node (lf 2483101701) (lf 1035945568885194763) (lf 7969876242132420296752) (lf 2483101701)) (node (lf 7046766629) (lf 8634031081983163662376) (lf 7046766629) (lf 7046766629)) (node (lf 53331750363153) (lf 1008923970718318664) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056403) (lf 7010438362724686807048) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 7527082313574408159256) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 8633995055385167888428) (lf 7583703085) (lf 7583703085)) (node (lf 48934106505241) (lf 1080981565830103126) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 7231799293808627335180) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 756690504137375772) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8043735278220454035508) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1130488178797658132) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473755) (lf 1044916484389994516) (lf 3473755) (lf 3473755))) (node (node (lf 6375596055) (lf 7822194198753371848744) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 8855392018564662329398) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 1130500274902138922) (lf 7181262891) (lf 7181262891)) (node (lf 837761893560287243) (lf 891803990382395424) (lf 837761893560287243) (lf 837761893560287243)))) (node (node (node (lf 73735) (lf 126450683117579) (lf 7969885260326791331908) (lf 73735)) (node (lf 1044931881915957412) (lf 1008898682219397160) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6107619411) (lf 126452293746760) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 1071931485487104008) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 8264961083723387158552) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1035922479141126188) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 1080983765792981082) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 765688905285763084) (lf 3244331) (lf 3244331))) (node (node (lf 119307280507017) (lf 7822230220953321111580) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 8855419039062914973748) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 1130507970141470742) (lf 6913024067) (lf 6913024067)) (node (lf 3408231) (lf 7231871356900223533078) (lf 3408231) (lf 3408231))) (node (node (lf 15235063971) (lf 810740298614734888) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8486511180285328752694) (lf 58829979623499) (lf 58829979623499)) (node (lf 876589) (lf 1130525564072607792) (lf 876589) (lf 876589)) (node (lf 98960878764043) (lf 1044943972181000224) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 11275534473) (lf 702645111464624152) (lf 8560262142076933308496) (lf 11275534473)) (node (lf 15772115115) (lf 810742495758942252) (lf 15772115115) (lf 15772115115)) (node (lf 121510599237781) (lf 8634112166567665778764) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640382) (lf 7674638242969750470664) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108525703317) (lf 7822338305145354944536) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517749035156) (lf 819754094939258932) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224362949183415074970) (lf 1080990362862747750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 8781415867995595816972) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 8633895967397272535068) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1080962875072053300) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1130517866014703642) (lf 57731273252903) (lf 57731273252903)) (node (lf 3416479) (lf 8560181045397803286550) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063557) (lf 819747499614322728) (lf 99517145063557) (lf 99517145063557)) (node (lf 128657491845314) (lf 1080966172667084858) (lf 128657491845314) (lf 128657491845314)) (node (lf 13503584177088541573198) (lf 1130531062973005892) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 100064014286859) (lf 8191291207615796346916) (lf 100064014286859) (lf 100064014286859))))) (node (node (node (node (lf 548899) (lf 1035940071326973963) (lf 8781623047872106397734) (lf 548899)) (node (lf 1035927981128999074) (lf 92367433039912) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302214727) (lf 8855473085556978401338) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130534363923857512) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 7527046284777389129752) (lf 139275) (lf 139275)) (node (lf 1564849) (lf 819749698637578284) (lf 1564849) (lf 1564849)) (node (lf 135804653068487) (lf 1053958869493825620) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 8191291192222633558024) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 8855446045267516456984) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450585) (lf 1080962874132201524) (lf 450585) (lf 450585)) (node (lf 105784551419033653416149022) (lf 1130488178260787212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391829) (lf 8781650055176219508748) (lf 3391829) (lf 3391829))) (node (node (lf 120956816408724) (lf 1053928081826021404) (lf 120956816408724) (lf 120956816408724)) (node (lf 15436669122) (lf 7822338321638029361206) (lf 15436669122) (lf 15436669122)) (node (lf 57731273269289) (lf 1130534359360454692) (lf 57731273269289) (lf 57731273269289)) (node (lf 837755296490422283) (lf 7674638252865355120666) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 4630618117) (lf 1008926169741606923) (lf 8191291214212866113584) (lf 4630618117)) (node (lf 7046766601) (lf 8265105207707556298792) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298454544) (lf 117656200593480) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 7969669054559328321544) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 8264952076524132401176) (lf 1543675923) (lf 1543675923)) (node (lf 11879686313) (lf 8634031084182186917932) (lf 11879686313) (lf 11879686313)) (node (lf 53332287234073) (lf 8855491115348650704982) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 693631310576697356) (lf 3490077) (lf 3490077))) (node (node (lf 48929945346057) (lf 756690506016423964) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 8634031088580233429044) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 1130500273425743892) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3318163) (lf 8560172037099036901396) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 8486276985408123666472) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 963870382527004726) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 1130514568553513002) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 92367432777739) (lf 855780690384781344) (lf 92367432777739) (lf 92367432777739)))) (node (node (node (lf 1122313) (lf 1053968763756265479) (lf 7969930296323065118788) (lf 1122313)) (node (lf 1044931881915941000) (lf 1008898683964227624) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14295916691) (lf 7896161338824648720460) (lf 14295916691) (lf 14295916691)) (node (lf 16510681304) (lf 7969732104954111623176) (lf 16510681304) (lf 16510681304))) (node (node (lf 29139004497941) (lf 8855256894083166552088) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 8634112148975479734316) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 123153758847072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 891789696731185164) (lf 3375413) (lf 3375413))) (node (node (lf 118757524684936) (lf 810733701544968220) (lf 118757524684936) (lf 118757524684936)) (node (lf 13356277955) (lf 8634085131775761973300) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130522263792844822) (lf 15504007363) (lf 15504007363)) (node (lf 3244399) (lf 8560036930209727168534) (lf 3244399) (lf 3244399))) (node (node (lf 55528894275619) (lf 810740300359565352) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1053942375477182518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827469) (lf 1130512370872401982) (lf 827469) (lf 827469)) (node (lf 981883680853491723) (lf 1044953867785797664) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 614411) (lf 6862945483724127797272) (lf 8781650096957661364312) (lf 614411)) (node (lf 26941055131685) (lf 8043591158634331406380) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573217428) (lf 8265105231896812109908) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 7896161310237346398232) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405335) (lf 819754096684089396) (lf 3691405335) (lf 3691405335)) (node (lf 14832853149) (lf 137997836353544) (lf 14832853149) (lf 14832853149)) (node (lf 3227975) (lf 8781442889593360089100) (lf 3227975) (lf 3227975))) (node (node (lf 119859250954395) (lf 7527109337371195686940) (lf 119859250954395) (lf 119859250954395)) (node (lf 97926681079912863791333380) (lf 8043618185729653817398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 1130534358689366042) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3441023) (lf 8560262110191096102934) (lf 3441023) (lf 3441023))) (node (node (lf 810740302977712260) (lf 8043618178033072422952) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 954865382295502906) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194343) (lf 1130522267014070342) (lf 16175194343) (lf 16175194343)) (node (lf 963872580610506763) (lf 7969786164642314584102) (lf 963872580610506763) (lf 963872580610506763))))) (node (node (node (node (lf 1597573) (lf 112158642372619) (lf 7969849217236121141290) (lf 1597573)) (node (lf 3288670247) (lf 918826689671823400) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 1080966173606936634) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 5534689829625983565832) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 774702705502683160) (lf 647199) (lf 647199)) (node (lf 1958059) (lf 8486340038001930223660) (lf 1958059) (lf 1958059)) (node (lf 9076770979996205891734) (lf 8855419057754612645974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 666609712812425228) (lf 3326223) (lf 3326223))) (node (node (lf 117657945956498) (lf 1080947480969642008) (lf 117657945956498) (lf 117657945956498)) (node (lf 335897) (lf 8043699249423435006004) (lf 335897) (lf 335897)) (node (lf 123160269373654) (lf 1130496974353940492) (lf 123160269373654) (lf 123160269373654)) (node (lf 3539285) (lf 7231817312605183361044) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 8855473069064303984668) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 8855355989767643299894) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 1130511269750145062) (lf 132506789404841) (lf 132506789404841)) (node (lf 981870486713761803) (lf 7969849208440028119066) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 11074084997) (lf 1053962166686400523) (lf 8560172060188781084734) (lf 11074084997)) (node (lf 128104447402149) (lf 8855401018067335692328) (lf 128104447402149) (lf 128104447402149)) (node (lf 16107839692) (lf 123152013983816) (lf 16107839692) (lf 16107839692)) (node (lf 8523800663) (lf 747672307484590088) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570256915) (lf 8855247886883911794712) (lf 5570256915) (lf 5570256915)) (node (lf 131953275011240) (lf 981879283478380588) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272279) (lf 8855446081551400173658) (lf 15101272279) (lf 15101272279)) (node (lf 3162407) (lf 7010456379322219577356) (lf 3162407) (lf 3162407))) (node (node (lf 1677893641) (lf 6862963500321660567580) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705591) (lf 8265105214304626065460) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 1130525562193559572) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490145) (lf 792716001010778134) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 6715425583125804515368) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 963870384271835190) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126030764498763978) (lf 1130531061228175402) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 94562832187403) (lf 891817184522125344) (lf 94562832187403) (lf 94562832187403)))) (node (node (node (lf 79791760533807327459983364) (lf 1080992560946429963) (lf 7969930297422576746566) (lf 79791760533807327459983364)) (node (lf 10994520700901422022666) (lf 92367433269288) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698569923) (lf 8855401037858544992332) (lf 14698569923) (lf 14698569923)) (node (lf 1900760) (lf 7231871349203642138632) (lf 1900760) (lf 1900760))) (node (node (lf 46732801122309) (lf 837753102030815256) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 1053936879261270060) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 1053968763756265572) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178809) (lf 1071933684510359564) (lf 3178809) (lf 3178809))) (node (node (lf 50029725442067) (lf 810733703289798684) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 1053941275965554740) (lf 13624729795) (lf 13624729795)) (node (lf 1053968771877191842) (lf 1130493676758532122) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3359091) (lf 7969849206241004863510) (lf 3359091) (lf 3359091))) (node (node (lf 55528894341157) (lf 7822239234749645635624) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206375243971) (lf 8855473083357955145782) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 1130525565012131902) (lf 62129856929895) (lf 62129856929895)) (node (lf 837769590141796359) (lf 7969786163542802956324) (lf 837769590141796359) (lf 837769590141796359)))) (node (node (node (lf 80999653353768227677749252) (lf 7895963151853741735960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8633886968994110799916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 8634058127770183745620) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8560145008904202862600) (lf 3318163) (lf 3318163))) (node (node (lf 6641530511650192507012) (lf 8855392002071987912728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7986405399) (lf 7896044232040197341236) (lf 7986405399) (lf 7986405399)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3408201) (lf 7969849200743446724620) (lf 3408201) (lf 3408201))) (node (node (lf 18143888236565) (lf 837755301054070812) (lf 18143888236565) (lf 18143888236565)) (node (lf 112163408068740) (lf 8633913996089433210934) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 138001460477984) (lf 131407277777095) (lf 131407277777095)) (node (lf 702645106632753163) (lf 882790193923620890) (lf 702645106632753163) (lf 702645106632753163))) (node (node (lf 56628540153895) (lf 8633913988392851816488) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 963872583295090746) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210993) (lf 1130517869235929162) (lf 7584210993) (lf 7584210993)) (node (lf 1053944574500093959) (lf 7969849215037097885734) (lf 1053944574500093959) (lf 1053944574500093959))))) (node (node (node (node (lf 106663500726404) (lf 1053958868151468043) (lf 7969849220534656024624) (lf 106663500726404)) (node (lf 57727112241161) (lf 8043735271623384268840) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 1008922871206674504) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 7969660047360073564168) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 774702707247513624) (lf 3288473613) (lf 3288473613)) (node (lf 1071961176731369638) (lf 1080958476085690412) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48934106603593) (lf 8855446079352376918102) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 8559955859918876213260) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 8855491081263790243864) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629418) (lf 8633995059783214399540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967062742) (lf 1130514566540247052) (lf 14967062742) (lf 14967062742)) (node (lf 3490135) (lf 855765297221861396) (lf 3490135) (lf 3490135))) (node (node (lf 2080595991) (lf 6641602578033813061672) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 8265096208204882935862) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 1130522264866586662) (lf 1925227) (lf 1925227)) (node (lf 1053928081825431563) (lf 8191291202118238208026) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 13221601413) (lf 1035951066443415563) (lf 8191291221909447508030) (lf 13221601413)) (node (lf 128104984289445) (lf 8486484150990983086120) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 131948912345160) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 936823494652723208) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 7527091320773662916632) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1008900881242652716) (lf 3959873587) (lf 3959873587)) (node (lf 123709622493337) (lf 8855473103149164445786) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309863) (lf 8191048000041778364428) (lf 3309863) (lf 3309863))) (node (node (lf 5972959257) (lf 8486276978811053899804) (lf 5972959257) (lf 5972959257)) (node (lf 516145) (lf 8855401024664405458996) (lf 516145) (lf 516145)) (node (lf 123709823844560) (lf 1130493676490096662) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391845) (lf 972859988789952534) (lf 3391845) (lf 3391845))) (node (node (lf 2886000675) (lf 7822230227550390878248) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485877828) (lf 8634058111277509328950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444022773874507946) (lf 1130512369932877872) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1008900880973791243) (lf 1071961172301299744) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 92369178402948) (lf 6346382606463792283672) (lf 8560262136579375169606) (lf 92369178402948)) (node (lf 12550774955) (lf 8855491090059883266088) (lf 12550774955) (lf 12550774955)) (node (lf 1531272257522516036) (lf 8855446073854818779212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413))) (node (node (lf 99516339626131) (lf 1008889885857742872) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 7822239241346715402292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 128651317035108) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 7010528436916257636364) (lf 3440955) (lf 3440955))) (node (node (lf 85231410240267290920763402) (lf 7896026204447548293148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 8855473082258443518004) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 1130507970409906202) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063587) (lf 819747497869492264) (lf 99517145063587) (lf 99517145063587)) (node (lf 119860459299010) (lf 1080963974583681078) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438324327) (lf 1130514570298343492) (lf 69826438324327) (lf 69826438324327)) (node (lf 1008906378532012043) (lf 7305793448880598712356) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 112710479093893) (lf 8486258962213521129496) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1035944469373681748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 8191237149027105013768) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 963853889852588056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 8855274923874838855732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 8560172032700990390284) (lf 3293515) (lf 3293515))) (node (node (lf 1279039888305635348) (lf 954848889621086236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 47833655337027) (lf 954863182198407222) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 138003205521440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 918817891967762443) (lf 6494001596149522546714) (lf 918817891967762443) (lf 918817891967762443))) (node (node (lf 10847144912192706764806) (lf 954855485617012776) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 936861435992506508) (lf 8855419042361449857082) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7583965233) (lf 1130534361910591562) (lf 7583965233) (lf 7583965233)) (node (lf 6711476231) (lf 7674728331454972461094) (lf 6711476231) (lf 6711476231)))))))
set_option maxRecDepth 524288 in
private def p29680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a40c8914b22d209c404f8ab9152e2b3c4c3893f04aa182c0ac91651ab2355456081ab225d45a60368d151a1e344405480a7032e442a8b2c65d0cb6196455c8a97159e261c49f85ab086205641f18d64a297196c32c840d0832105c89f8d1d1bda37c41f182710a3610c44c3c659159e2b4c2ec914a82ab0a6487b861d0c4a160c0f99123011e084432d8155052a36446d68cf5082e028c8b28d17004645a41d1839d1b6236ac8418daf1a2e356c89e865f0cb619640c88d7302f245c44ca83c7130d45c60cb817922df026403c868d0ec61a1a8b2d16f02aa0a5467a8dad22ca0e8c1ce8db11b560fdc01f8088a2df055414a8cf51b5a07cc32f91290506459401e83a3074e0e746d88db31b560fdc1bd808708d2063a0aac295053243dc30e86250b0607cc891808f042244f46c88d5b1b5a105c8908155132e182412082831b0e06e40fe86b70cda1b2c1548d1722db027c13b82ac855300cc04241558422196c32c85f91b6e09041418d87037207f435d86730d2245ac0aa89950bb226620aac15502b202641548ab8a2d7197432c8c110bb230324cbc65d0cb632fc6078159132d448632f91210327197c0198035032545a6011867700b207f433d800f0cda1bb41c3513f8826105c6f546f38de6026433c86968cef1adc35f866d0cee19ec378913ea2cb0a6414a90f70c3a18942c181f32246023c1088d911b5a33d420b80a322ca45846d7834d070e1bb4378866d0cee19ec35f8059000607f28b3c6730d2202628b2c60b2276197432d913d1ab636b46d88cf5082e17ec65f8c0f02b6457e04c868d0d2219b4339867b0dde44fe89f8058a2b71afc39786f0a2ab197432c8ce3181e094c15650f7809601346cc40a9837e07f2047c2110532448c6c990f722aa023c88f82951b4e457c8ad8dc3015235d28adc033037e07cc6ae915b0d721afc338867722ca1bc46e3914f0096196c8b08dc10a3e458c23b8dbf0ad20d341c5515ba2b60bac88c5165a29e1b1437e91611b8216ac264825907a209b41f48088a2c3196c32c910ea2bf33dc8aec0a11ae9455e32e86290c3a0c0419e51558532364c891915f052a369c8aa915722b945560df914f0096084432d865903e635748b081fd0ac215a46df90ab22aa370404c85ab0d1e19c437e91631b8e13241e98347071d458e32d9152a2c3453c02586bb0ce61a448ab8098a2bf01b48ac515d9a8a453c025821101321a4433986bb05ea456e025910922b30a546d350f7a1ee44628abcd75032e06646ae81f31a89455632d81f31aba068c6e391538922147a8a8c03900c143de14c91231b260a546d381bf0422012c17581fb0d7619cc3488d1900d2453c87b8099013a35d28a7c65b0cb2104c20b914d9b8242ac6df50f7a1ee07cc6ae81971ae9452e32c8ad115aa177c56c5149a15637c28a0c0b32281423e02a8001020d1b3601b908e8d131a243b286cca283450404c5147868a35e28a2c69f22871d7c34851418d26429c083513f800a0e1a89ec06b00da356a89dc0ab0146340289ccd5d033e351289bcd5b033e350a89ac7630d3944ce02a91038132440c33d51318cba094c4fd85df13e944be025865d01321a44339833d0d760bac0fd512d833e041a895c28f22530a54142508d87d2196c32c90ab07e60fc46fa8de91c0a01342048349072e4494706851b0a3e148423b908ca24f1d8c3765125881201340d180990d1a1a4433686730e0e1bbc21485010709448e6c18345051e372a890c18f0286018288fd119223b18a430e910ca237197432d816ea233197419e51178cda19ec02a511581720452889c6a10ea21af2888c10700aa1a743b1867aa21f0fc41f1510d85320c02885c6bf013219dc34a41f38cba196c88341eb83d600540f95109837e07ea883c0c102e5441604c86cb22071d8c34651018076021287fc65b0cb2105420890fd9bea42ac6ff50fb8072018a87cc65d0cb605ca87bc6290c3a0c0287ac4f708d943ce2598652a1e3166432850ef835e14b2876c111060143ae0ac817e8da31d9c36850e981ca4392873c63b070211f2872c2c305c9438e1888a72a1c3191432950df8b2a194286ec4b50a59436e0e3801ea1b31c4423050d78c86435625d8652a1a718e433450d181ca433e16282e4a19b14ac25ac70f0ece1cca224c449096a13e4073846ea19703b417250c988821182863c4ed0cc1431635687118ec21c42390c7210ed61aa2861c5952183190432850bf8e521ce437050bd8e1a42ee3b58720a173165432750b788fa42d638687198ed61c622abc0190036155a859c4ed07b20ff2858c49f204f10fc22f4efd9dfa09dc81341c5838a070c19650af86560a5419650ad86ae0f7a855c35707cd42a615686b70ec61b2a196c65d0659429e3a886a08ae70e3c2b985790c61429616282e2838f07140e38630a14719641f350a18c86146284fc6070522183284ec4f30801426e3208654885b101c216452f8a0614ba84cc0b901f1425e32c865d182942562ce90938c82194a848c23d00c5423e1208062a11b0e14214908b8dda1d8c383508981b6078400f508799fe1324682508386a2420a842c34f071d420e1f683dea103189c83fc4fb0cc11cfe3b3873ea0fb13cc33047698ed61da283dc0c902d9113e226844f003d41e615f8331063d41de2809075888e132a839c381077d) (ReplayFast.packedGroup 6 0x1ba439584cc85431964150913b1362170c4d651439ab616ac6b2513b85320a8410b822104523614679912f806e018a843d08719d914360ad850d1ad50a86150829d005d019601a8064a23f10542088700a20b088c6c250f7817643e2685d0f7220a342c0bb8d0ea20b05f40bc8d26a1ef34a46aa817b1a2142a66bd81991a952af66b981970332356c0f98d4282ab2af40aa8d169c0700cc0314d138cb619646d790ab1b59338e0df912e98ef196c32c83e303560fa40118078959f012c88481ff0ad236b2560c123020d2af613b82711b0d19fe3af867e932f196c32c8cff215633f2055c04b043202aa427c5ab1b3520d632d86590826105c380cd9b2156366237dc0490132451408746b98cb611dc23d851f1b411a163b586da8ce315942b48df28b2f028c04f913b22c233a20ddc2f517a906ae32d865921560f8c68e83f11bd9029e05380a319dd05561378d12805f00bc88f40ab804a0152017c295005d023e6cd85691bd500be0aa81f32246023c10882990cb6196489e81ab0ce219e42cb8d9b215643dc6cc8417015606ec2eb85df0d0a182c8b090831a2a0f8c6cb8271005e0fa4156868900f51a1632e865b198e305c129815b0ce7441415641bb8532023c05591230cb2196c8558d990ac6368c33981ba815702ac04f866d9b3a458468a41bba2460a6432c865b2156366420b90f7011e084434282ad0d9619b40dd8abb198644a48b0860a8d0b196432d90ab1b3209bc1388d851a2a09048b08cf30c1636741d18c488ce719642fd85dd1b3a45848948d1504e22b5a2cbd123053207cc0aa86710cf206ac89e808f0422165c8918569037e012c108865d1bd619cc35c91230ad2023c108865d0cb617842eb85df0df645848948d1d157a2a6c04f86848df7023c108865d0cb6182c6f68cc7182e02ac342c15b225d19ce89185690aca37cc04782110cba09bc1388d8b1a3a09048b0860b1bda44ec20685fb0ce6177c1298c168ce7012c32e865b0cb2330c609815b01321a4433986bb132d19e632d86591ab235942b490ab1ac519c60d581f3227a05542b0808f04220a6489184130b5619c46ac804b0aca15a46b68d630df609b413782711aae343c120803d19da028c842838f072602246b08347091a0fa40148d69079e0ecc38080590cf21a1237dc1bf00962b02338d123035616ac20981f3227a0554047821105322b3c3388da122c643dc6cc8563069a368c13985f718ee0ab4365866d0df606ec1e946718826158432f865b0cb2189c0d184c9197230cc3388d99210a0e4c6cb848d06d6213a338c65b0cb220d41a683d30dfa19c4347809918ef029c6b841bb8d1a1b0c12c825b0376056c6c280990482028c6794acfa24606ac0f9913d011e09cc5674ad39bda458c7004acf837e012c2d58ac18422197435cc2590d8a19c435c899795824422427c46d18ed06ae0f9913d02aa448c04782110532197432d86591b22356c02585691b5a42ac8b1884f1b5e36d420981a30992026434786910ce219cc35286fd0d7606ac4cb81fb15830bac19e4a978bba175c662499784da196432d85691b5a42ac6d784130016003c0dc8161079a361c0ba80751a2e24fe01e80848357012c20980990d1e19c437e868d0cda1b2c89782ad001e175c1e9415583e6448c04782110532196c32c81552156458c0d582951b2236d46ad8daf08322156037884f0096458c6da865d034602643488673067a1aec17581fe909f029c6b9474f84da01bc025868f0d2219c433986a50dfa1aec0fe800b001e05841e6817507d201d40458d16835705548b181f32246023c10882990356165c2d5884f1ab21d3c6d0484f80da012c0df80a904b21ae43b286c48e9f448c14c8211011e05542cb85ab0cb61964312861d099232f42cc857e8b2f01b48b186590cb642ac0f98d651b3637ec0d181bf08322b020d5c2a7035509568a186ba8357458c0f982110356104c2d585e50e9e19cc35d82551b42012c05442558422196c32c88550c12165c42782551979215632d865910aa330c12ac0a9099235620d5c06d0cb2196c8558d9b009602a435d86730d22196432d90ab03e635948b18dfb0832068c49f809882ab023c0aa827303560554036829921ee1874312858303e6448c047821104aa35640df80a90d6e1ae433686710d961b1412c85ab1aca45843058d67015617ec8aa425582aa094412a8283035601b414c90f70c3a18942c19123011e084432d8a970c162b3c56989970bf617e48b58d9d1bda380c0df80a9082e090435c913b0ce244bc362815b04b2319e2ec8cc0932f196c32c899701060f8a569c06d0cba196c6fb913f1b3602ac2fd81bf225e32fc0ad8c0e952f05541288255050606ac036829921ee1874312858303e6448c047821122c244fc54b8acf1b3606fc05486b90ce21b1412c825715a6265c890898695a7084432d85f90bb237f4660824102b633fc051912e959f19642d58ce30b92335a54bc2510506084432e865b0cb217cc3048241130e16ac6068cbd19ae05644ca80830b9e319a4c3cd9b19fe02a405190a884ab06ac0aa806d05321874312858303e6023c10891230cba196c32c8ab9152e2b3c569898704aa16ac2f1860b22c2366c6b2815b158344bc49fc0a71af506ae0aa806d053243dc30e86250b0607cc891808f0422197c32e865b0cb2)) (q (ReplayFast.packedGroup 6 0x36ba8eecd531bb602cc18e8164a3b737d46bc913f081a05e40d551d99a8e352c8ebd1b92379475634987510e5a1a3c3b286fd1b52344c6b98db51b720f3433183e90a22148429384351b61465e3319196a3a736a46b98db51b72198c0d88510a3a30c748ddc5ab237246ea8e7cd510992352a8e6ce0d099243f28e5cd530826352a8e4cd13082636e287ec65b0cb243f28e3c65b0cb2373c6eb90ab099237428e2cd13099236d28e1c3e907c547061f48428a37f048c0844127808e049c0845143a2aa450c6b751bd8b560f4a4b6c17912d946ee12d85d3079d46e618e800d001e05941e5825ca36f08b41d4915f808e457a8dad0ab1bf544fe89f8df5081e37fa8d9d1611ba146c689e8d5b037e442a6e4cdc90aee36fa8d7c31d17f146b632d8659082210546e891aba156373a8a4d1491bf546a66d88393087618142bf51958ad246528d1c5ab2345469e32c865d0cc60c742d18c14a34b16ac5fe510ba21607f28d1c2590ba60f428c7c65b0cb2104c20b918ea3431d9c3acc7590c35467e19989d0a323196c32e919106620cd4600519d808e08540138054a207440c02d519b88ee148428c5199824e028410c9110a32f16ac6fd51698046009468a91691a55447e32d8659223d46561ce8386a327149c2175111808e423c39786bf03f6002c0019110a11f011c34186a3211d43fe20c90fe84ab09540ff51918cb619745e1833316dd463e6bd90ab1af146366dd82f91a89462e0cc911b0cb619740b980ad02ea06fc03681070d3a1a843b187510d661a4c35e81b501320804290865b0bc2146c14890ff1c1946268c48d6e84f7070c13d5189863a36e28c3c1ef03860a128c2c28b1b21460e6d3831d1b7509ee32c865d04f609aa6a7c12b1a9d1a2e33f868aa30343e405d8194a2ff0a248b9c28b050d45963b686dd8ece1b728a5d0f9017607cc8a58d25026634f28aad0d503e600c4314861d223b443417f50d5a1aa35741a28d54a23300d403150f78c52187417e50d5851e00c4314861d051a0bf2140c281127d35fe0098033032a05c2095c12b1a7a04f4675412b825e04ac6774d4f9a9e35fc0938d02806308fc0184d29899a1c8e3b686db8ece1c8a018c0310cba0cf432d861d0cb20c3418b8bdd177e233432984bb09862ecc28c85091bad0b0634a8098840f357c0f98d468063196432e803113ee298419986590cba00c44fb8629040e35540f990f721f234f469480130db60b04172876d13961d9c15e86dd06411b6e32c888100be048c6774207840e1964018911d11021b6c32e89f70c520b0488c876d0ece1b7439190d501960b9413a89caa1ab196c32c80311482298486a8111146a111c28484cca23b1b6c018811f026a04ec86a81f31a4e019467650d59a7643dc69249e38e3e1ce43b9470f8ece1c3a36dc2070cba0cf4081911c85831964530861d0ca612ec2618a3501b2292a103c2071aed09d615e8320840f357c0f986590cba00c44fb8a610c521874103915505fe278a103c65914c2351c32d8a410c52187437186e90eea04a417f888113c6434c28490d5146900c60189165040e45ec0f986290c3a0bfc11fc6590cba08fa103d1650cb219746af8207047f0b048bf9096840f4594314861d040e0bf2018c03122ca0abc11f8d5f04ea19641998ad685830cc432c833317b908fe0f986290c3a0bfc13a8659047e0ccc1988bdc847f18a430e82ff04ea351c160823f0cb619645df86290c3a0b8c6c48aeb05ba0b641898321119a1b6c32984c10ed6126c5d2870d21910b0630e82f50d36365213ac6590cba0abc54c4031a2ca09d401882c122e545fe19a8b76a2e7357c84b86290c3a196432e833522e62dda160d0970c52187432c865d03e60bfc5bb83351a8e0c1c17a8afd1b2a45d417142758062459413a81f3212e18a430e86590cba0bfc5bb833522f509d68b286991abd08ce12e86c70ebe1aec0d3c335221100c68b2803081b318dc282866880630b046af90f9058203646af81f31a8e012413691791b5208cc6ca91090d7e1cbc351827500621b8c3748775015a02ec6988125020e042c0d386370cd108ce0f986290c3a0bfc119917b9b760d146bb42338c5219641198d8905c62bac0eb8bce81b30b0406c917b22ca07cc17a8d46a2fb37442098ddaa2f3196432e9178a2f7459430e8d9522f645d46c4517ba1f24594136861d0cb2197400c826b1b5209bc34d8dba81b30b0406c517984d6006487c467d836e09aa018c03105830b0419883330cf945de1da802900b145d611b8650a2e70bf434dc2390ca119f632c8bdd0cfa0cbc314861d05fa08cc34cc33f1ab919f631486591aae0b8c5b281d719bd0b0619882c0847f08fc32842c183e60cbc19982758c52187432c82ff17b900c6190832305820afc15e803081b345946af40318cfa45946af8cf903e6351c13a8d1b22d234c46bb812103e6351c6bb819922d234c402481070d3a1a843b187510d321af406c91090062365411a8d8884eb09d41388d89047a36ea33ed1651abe35dc0f98d470142049c8b9804700aa19ec33e87630eca1adc34d91091b2a036468d827504e236241198dba81b3196c32e91691a6203640ba816ea2d3196c32e9168a2e7196c32e8023004a346c6989169817606140b85165853a0a3c0175155857e0cdc190514b824e048c694513b8dc6) (ReplayFast.packedGroup 6 0xd441a390ab21fe068c035804701321a3434887630ebe19ec377866d051e377c8b385691b26365c014839d04520162336c23319ca011c8e38d95232a37320fcc65b0cb20f9c1a8834707c60fa430e90ab0c4a160c12890ff034601ac023865d065e0c7414f81f90132026c05281ab23c2198c60885690cd907e630e86250b06068c32c865d0d261d4437281f90cc60ce46088c150bae305c8fc82b313f607dc6cc8d9d0ac618146d141f98d261d4437286910ebe1bbc87f80471b4a37d46f481f9073a14241c24ddf9b9e366433f8dbe8d8f011c1d1865b0cb21424281838508520d1c1f483e480fb01f43638293053236a2363c23300fa33940ae90ff034601ac32d86590d8e0a5414583e7238e36546dd83510ad2028c10c91f71b99376e32c85d90bba45ac0ac899499cb448c6ed46c780fa36a48e2815d0cb6196414783e307ce0fa41a38351224a37f203ec15d046643fc0d1806b008e196c32c83e307ce0fa400e8017068e0d4403e8293051a47146d58da7224a00a41ce80a323be0264038868d050a1d8c343867b00f601640aa821103d901f60ae865b0cb20f9c00e865d0d8e0a2c135807d180b028c0528999a3ea45846e1407d84da08cc30e86590cb6057485586250b060f9c1a8801b07c643fc0d1806b02a6011c32f865d0c4e026434686930ec61d4433d86e5133a198c4cc841b22c201f460a833918220bac2eb8c17086230142808bf70932124c08a81450322342c4bb407d80d6011c04c868d0ec61a1c32c865b07c60fa40ac807d18ee345468c85691c15266632f86590cba101430580831332056460a8c110bae305a4ccc659133126760238da51bea372c6f4821900520e7402c46c782ba196c32c83e7068e0f8c1f48233238a36e489286c70136477a4cdc02300f526664ce899b0bae2662363c663046643fc03581a3008e026434a872f0ea6187432c865b02ba42ac3128583238a36442b48ce50b8217a20aec4c9046643fc0d1806b02ba36bc6ef8dd105320a3c6f986c69bbf13246ef916f851a425e19f8dc09bbf08cc2648dff0cc605746d7831d1b360bc419786290c3a197417e8b7a82bb08cc2648dff21fe068c0358047052a0a4c1458dd11b36370433180a301321a4c3a886e502ba07e6178833882bb08cc87f806b0346011c264828b1b82028c04c868f0eca19bc34687630cf60a4c6cd82191bfe0a546e8866302ba382c2b0808f210a377c0148393071e016423b8347076600446fc81f9091a1bec8e74e0b81321a5439787530bee17a26f9c0a11af5142e6ff86250c3a197428546c79b36370433fc21919c5142e2c1808f182109ce8f78256846701ac023865b0cb245bc285823321560a5c1f38df11b6a0d446f28029073a09cc70091611a42026c148829b1b8e368413881bf0432095c02c867f0d8d09ce0358047014a1024148829b053a371c6d08dd7043206848f342338a1645bc03580471bf609cc148829b053a0a5c6e38da11bae36d405181bf043206846f98df11c160f2411990969c17011c32c809922161a342b087630be2421433d86011bca45dc7054df38cb2103c88585610ace17c43008e0a84e7142c6fd806b008e196470080a5080e0a4414d829d052e371c6d08dd71b6a08640df81a1221615842f885f304e619ca5f1c407008e0d345f14de7808e2f8e1d183868bdf065c6c0450ba2e2106c14b829b052213240d1916f00d6196c32c85ef21560f8c8b083ed07ce0d1c6fe91f50a1618042188be31bce37741da8df29bcf0ea41ce8de68a17011c32c85f10ac2459c6cc8dbf0432142a8b3c047082a459c8db51f58146026c68c51b7808e1bbc35d8387073a365c6de81bf043207f26fec4c9034601ac02391df1b4e344c6c88dab0136008c20a821923f517be14b829b0522011c6d78dc11b36028c0df82190a1617bc3008dfd236e37ac8428ddf00520ed402c867b0ec61b0c8f8c27304ad46de05184150ace46da285c1bf0cb219742f8856103fa442c35d850b0ebe305c36382a704ad45c614d82910992068c8b7806b008e196c32c917123e242ac1f183e707d20d1c1a891f50ac217c42f991f91b3a370c6f68de10432028c20a802923f70e748f3d1e7013147e60d1806b008e029420591250132377434683af0ec61c1c21551f5834601ac8fa8d9d1b8637b46f08219014610548fbc39d22bd47d60d1806b008e029420591251b3236fc0df91f38432442a8f8c0470cb237dc6e08d9b014a102c0df82190132442c346868f0ac21d8c3b285f10d961b142f982ad23df171c12e5171852e13248b84be38cba2fa42818be2a3db0e1402b91eb88ee047c08b5171a2e2344a8b7d16f23d60a746eb51eb863a0a5c6da516fa3d645bc14e91c6a2df47ac264815902b601ac023865b0cb210548f6841b053a46cc6e8809b00460f8c1f4916ea3db13248f5865f0cb619648f683e307ce0fa41a38351080a01c414e9125236547b614e8dd0a3d70c748f58297238947ae18e9171882a132403580470cb619648f5841b052e36bc6b991df07c6028401183e922e147ae264865f0cb619648f483e307ce0fa41a38351080a01c4892829723bd449603580a5074644928f4c2971b5d479e348867f00b14796706847b1aa5478e69091611c01478669191611c0946ce6eb8dd31a3613248d951df9b6a345c6d884c922c2))) (q (q (ReplayFast.packedGroup 6 0x1a443af86ef0d1e1d9436286a500fa196c8dc829b0a3e146c23b8385074e0e8c54d429f9b2e08fc03581a1008e0264348875f0d760a7c6cd8dc1043227de1789108853f08fc03581a1008e0264348875f0dde1a3c3b286c50d4a0944197807d0cb619648dc89f70a3e146c14f8477070a0e2c1d483a70ac217c46fe85350c02381a6cbcd97052237fa6cbc23f00d6068402380990d221d7c377868f0eca1b14352807d0cb646e44fb851f0a360a4423b8e05070a14d460bc3a71c1127de023865b074627da54dce050a6a382213cc0470cb60e8c1c2919b085108fe0d0807d00d6196c32c865d047e42ac1f183e707d200741a8827913320a4c14b826b051609b46f286590cb642ac20b84091bd247844ce80290d1601ea4ccc3c31a26105c6dc82910de735cc1a18da684f3196c28f84770cb20f9c1a883472156011c13c8293052e0a2c04c868d0d221d8c3af867b0dde26746f28047070a0e2c1ce85691b2d09e632d865907ce0d1c1e180471a261bcc13c423f834201f41f28a9b047e105c89f84132392458c14991cb106a0be46bd91990516370211fc1a100fa01ac023865b01321a443af86ef0d3e08fc1498daf133236b48b18d430a3e02cc23b8487021204bc6d9499985260d3413cc0470cb6147c28d8477070a0e9c1d18278847f2a6c03e8c170516266403e81a100d6011c04c86910ebe1a7c11f8d9f808e196c6cc91631a82147c0598477090e04240978d9e847f011c04c86910ebe1a7c34687630d960cbc32d86290c3a196432e851f08ee37948b18487060a043410c915f04d609b4156823f0bae1764705515f8d221d7c35d8047003a06dc0fe91258ac20e3a086c047231a37146a2812f021937966df83431af1266603581a1008e0264348875f0d761bbc34687630cf60df46f28d9b011e370410c81fd03fe003c00182eb05f20e2c02a8d4b08ee26626f2c06b008e0264348875f0dde196c1a68d8d0a3e146c23b8385074e0e8c6efcd9f0a6a36726c6c34d008e0264348875f0dde196c6c64c1780d6068402380990d221d7c377865b1b5e36446ef8dad22c6305c6a14ddf808e196c1a68d8d8ad2266e4cd838a953701f41f2832f0c5218746dc8dff05262a6c89f83c919c7458c182823e953736e41498da5034201ac023865b01321a443af86ef153637d48b18d53182f147c05982f908ee1bea54dc65b069a2a6c1d383a31c123814602c5350a352a6e023865b13ef0e144cdc4770a3d1b1e1458db887cb0a6c32d851f03420a441f286c722c6121c14b8d911b66369c6a1812f04320be488846c78a1a17be20791e887cb0684035804701321a443af86ef07ca143432d851f08ee06840359163052e36440ae8d428a1b0a5c6d643e58cb6147c23b851b008e47a41a68385074e0e8c14b82799b6214d46d94233890e14fa0aec0b305f21bea03ec65b0cb208cc03e815d215637c436383e50446375c2f78e0d04f2105c0358047037e0a3c2b4850d2215088e1f2806b03420c7411143e5813602948f142239c1a0f9432c865b215637c420b804701321a3434887630ebe1a1c33d86ef0d76266c4fb8dc704460d2470091610cda34821a4c6590cba106c2fd860b182e177c6094223808e0264348875f0dde1a3c3b286c522be0e1c1088223001e0d246c682571bca0704022826d03d927de32c865b21560f947068df1082e011c04c868d0ec619ec348875f0dde1aec146899b9c1a37c420b80471b4206fc2b48201070e0e2417582f9000a11dc6a880571333047c08d46c7846601f470686590cb605748558df1082e01ac6da82931b4215a44cc82951bae0684363499980fa36d4051828b1b8d1b1e1498da107ca196432d90ab1be20a2c8af850d8432371a1f2c6590cb642ac6f8839d074637948418e0082bb01f40ae80a11b010ce66d08e0d0c4a187432c865d1be2160c0fcc56918190576119807d1c1a37ec209815d1bae0a546da85ab03f209e614c8da083f308cc03e82951b6a01ac0a986590cba0a3c6e3802f04322984671850d13ed0576119807d1c1a104c03580470342026434787650d4a1b1437e815d052647446da415d846601f4706841300d6068402380990d1e1d943628da102ba36d42d5831d037e09720aec07d1b4208cc706841300d60684023828b1b8e08642fb86590cba19cc136826b038609e46c6407d8466057403e81f906720f9404d80a5053246ca1f2c07d046605740fc833919ca43fc0d1806b008e196c32c80990d1a1a4434a87630ebe1cbc34387070dde1d4c4cc82991b76471c1f2866d23650f9636385fb07ca179a4ccc28d03f10f96023865b0cb20e8c4cc85d707c926661d180470cb619644cd43e5885e10ac28083e9070a0d1c1f246e58bae312a19cc1a300d60c741468c050cb619641f38351068e00741468251215643fc023865d0132266434686910d261a5433187630ebe1d4439787070dde1b943a98ddf067237f48b082851536459c2f49125054e36fa8b3c65d05d6196460a85610bae083c60b859b0c11449602385e9070e0a9c1ce8dbc9bfb0cfc6e14ddf8cb2197460a865b215643fc023841b0c16305c2eb85fb1b7e0e8c4cdcde707120d1c28091c107c9266619f8dca8cdb09c48e1899a83f301f40ae823303f219b4051809b014a46cc14789988cdb08cc0ae807d03f2339432d865907ce) (ReplayFast.packedGroup 6 0x1c403580471b2a373c6dd821922c6121c6a38dd5033e04bc1dc9102869301f432d851f08ee146c038806b008e0d241ee829b19ca0a6420b86971aee0e9c0cb813d01321a3434887630ebe19ec3778057000a0e121eec34914b20df4038807d00d6011c312861d0cba0f746728583082e296c377875f0d2202640cb815b1aea35dc0178d710ad208644fa43dd8692196c03e851b00e21b0c52c834907ba103c03881530cbe0a7414b8dd31b7637446d491611a360a140c88d7702f209c449c43dd869201f432d851b00e20f74361c3a7053a1a5e6e985351ba90f7652c807d0cb6147c23b806b008e0f7404c868d0d221d8c3af867b0dde0e141a38005069a2f8c02c8dc10432366a1eec071032e0a746bb434994b2196c03e851b0a42147c23b807100d6011c20483a307ba0a6c67282991b7617ec21787090e161d7c37386ef0d2e0e2404c815b06910f761d1840914b2196c03e851b0a42147c23b807100d6011c5f58ce50d86056c04c893707b91b0e30e837d0c4a160c3618a9a97d70e8c2048047053a0a5c6d48d951b7606fc10c8beb070a0d1c1a68be31ba12fae32c86ed0de21d8c39787070d7e10bc0fe85f30ac217c252cc28d14b12a462b08a9094b301c403e806b008e0a44672841714b2296c377875f0d2202640cb828f1aed296e20b837d0cb6147c23b851b008e296c1a3834d17c6023c6fe838897c7196c8514a5b882e196c28f84770a36011c1c2838b074e15a46ef4a5980e20a4467284170cb601f428d85210a3e11dc0358047074629641ee8a5b0ad202640cb8d7094b7011c03e865b0a3e11dc28d852100e20df41488ce5074629641ee84170c3a18942c1806b14b62a6e20b916b15230e24845842e87bb105c1be865b0cb21a3434887630ebe1c1c3778429070a0e241f4834707ba023a52cc3a300e20df41488ce5082e187431285830cb601f428d85210a3e11dc0358047069a0e1437686ef0ec61d7c3838691085e10a41e38a5914b7056c04c4a598be6196432e8c150bba09e24fbca5b14be177c531497594b2296c2ec8a5c926f1a443af86ef0d1a1d8c38383a3008e196c1a68be3070a15a423b8d930a3217ec6cb46c38ad20d246c942798cba45ac607407180fa18a430e86590cba0cbc03880a10146026c0528d7504b60c7413c828d035635ec6bc8d7122c60a441828d3d1b060f1617c85ab16ed09e603880a10136029468880a31aea096c18e828d04f245846be427986fa189430e86590cba0a442c18d7b1b0635c42d581f884b70a2c6b9423f851636c20abc6a50d8a1bf454d40718cb6196411f831d04b642ac0ab827900e20a346f24273881a0a6c87e40718cb6196403e83e706a242ac6ee851b04a201ac0a9865f0cba36641e282911b7e09cc0d5807104e20a146bc819102f224da139c219037e00a402383af00b219ec3b186c304e525b62e38256878b196432d83e321560f0c0a9865f0c4a187432e90fd0b0610340d58ded00e210c48ed819112ea376c4bb427982ae01f412d823f063a105c204827905360a7e32d865907ce0d4428d83e3063a094432e8291053e458429a8431050a0f142d18be7054e2a422d1c3a7073a378a1e2c65f02a6064432e8dbd1a3235d41ce896c853f011c6ce8dc31bc20864014839d00b219ec3b186b713ed09e632d865907ce0d441f1806b02a6197c32e8de9211a47841ce8d83032225b20abc65b00fa096c28d85210a3e11dc32c83e706a20d1c1f183e9215608fc0d0806b008e026434686910ec61d7c34387070dde1a7c13c8ddd0052055c6cf828d1b7e0a7c0d5827100f50a7e1d7842882af096c32d865900fa0f9c1a890ab0a360f8c1f483470a3e11dc11f806b0342011c04c868d0ec61c1c348875f0dde09e46ee80290d1e1d9433786870a4206fc0ae80111a92055c2448c771bde0ee42144279808e09e41c283a7073a378c29a8de084b708fc18e81a100fa01ac023865b053e147c23b842d04b637ac8b184871a9637e4059812f02121a843a886c922de352c19786290c3a19746cd8305037e0be412e8b7b2222178c10c8dff0522370212dc07d047e0a7c216865b0a360c740d0806b0cb219742098407078a0f245f585a30536193c70286a108621d4460986c9051a096c1538dca8b47196432e832f0c5218746718291227e168c6d2916305f20c145bb4ce3865e18a430e8ce31bc910b61be840f227e35ec14883431b810a7e11f81a100fa01ac023865b01321a3c34887650ebe1a9436286fd0d3e0a7c2168a9b1bd6458c6a5851f016611dc2438109025e37e2216c29f00d6068402380990d221d7c34f807d0cb6147c23b864f0536367c216815d1bd6458c6a5464f8cb6147c23b80471bea168c24380b3021204bc704442d8cb601f428d85210a3e11dc11f806b0342011c04c86910ebe1a7c34787650d8a1a343b18707063a13fc30e86591b3e06fc12e83c702ba168c1488e070be217cc2168d4d0a6a18043274d4d95a63532703c0470ac2442c10c821f1b91168e6fa91631aa505760d0806b02b90a7e11f806b0342011c04c86910ebe1bbc34787650dfa1b14352831d00fa196c14f8a9b0a3e146c23b8dfd0b460e126fec3a7074637e429a8df68b471b14035800f0b4609726cbc521085d2a6e18e81a100d646ea14fc29f15360a6c6ff4a9b847e01ac0d080470132)) (q (ReplayFast.packedGroup 6 0x19740b28bff0002002c02c82a504ad24de32d86590cba460c6e58bfd180217645ff47099b8e11ec6a246e78cb619646638cc30bbe32fa363c5fb0452290a359cdbb0d2e372a029c28d00a51a5e32d865d063a198c600412f88ee011c6d68491090e350c6d980b3025e0422327c65b0cb219746f88db51c1a42ac18e91a51bf5088e038806b1c1a36d41118dfb07130d348de42558342068c6eb4053851e014a09ec2550131014e038865b0cb2014c09e829122fa04ac8d5413d80a601c403580470cb604f46eb8d77032e0a4428f812b08ee02646e7869122c61d7c6a3869f126d04f60298d9500e201ac023865b0cb2068c1488ce501321a3c3b286c50dfa04ac6e790ab1ba20a2c6d481bf234504ae6728d950cb6189430e86590cba0df42b48583197a2fec66085d9051632fc6d482b104a62ae2029c05300e218a430e812b027a0a441c481b50853196c28d807102a6197c89f8ded22c2420c29a81911bba476c6f783b312f10e2632d851b00e2054c32e837d082e44fc70290830a6a0a2c2d1918917c104f632d8659052243fc7068417082646d4609412b8342014c035804707120a4404c86910ebe1bbc34f812b14b6367c1c48053034201ac023807105220264348875f0dde1a7c0958a5b0d1a1d8c359867b0cb6146c290851f08ee13fc314861d02ba353429a813d036b458c1829190827b35e46f7813d036a46740ba81791b160a0468e412b8cb6147c23b851b008e38143278535182e04aa1c4c0710cb6197414883891b4236943318c01063a46121c4c1a100d6011c029829101321a4c3a8872d00e2196c32c865d07120df485584290d2e0c745fe919718011a5e34b81a1052201c4312861d0cc60f7428884770a420a2c8d445158cb630d2214c1a100d6011c04c868f0eca1bf436286a500e21b1c87e831d037e46e41e6816304ae0fa403a817504da022c691438980e2196c312861d0cba160c60983890ad22fec660831d0817198c34b43898d1e1d94362807100d6196c32c865d0d8e0c740df896d17f90e0e33183dd19820e0461a42338b4e2ff2029c38304663654029807100d6011c32d851f0a360a4423b852119ca1b9c32d86250c3a19641be83a3069215a42c186ed198232f43b185d90e0e10ba119c233070710242068407052243f2119c0530836197c32d851f0a3608cc32d851f08ee0a4403581a1008e0264348875f0dde0d2434787650dfa1b14352868d0ec61c1c33d851b0a4219646cc8df502ba35242448def077210a41f4838307c637aa1c1c07100d60e248de8c0e8693011c1d1812a80a7106c038806b008e196c32c834907a60e0c6eb8d951b9e068c8558dd10522339404c868d0d1e1a443b187650ebe19ec35286fd0d3e2a5c1a3800d001e27dc1dc838d071e375423b8561091a442c6a3805302110f4e32d86590816101c8a4438383420d24038806b008e0a4404c86930ea21cb460983831b42369433185110a4e35c21c1c6590cb642ac03581a1008e026434787650dfa01c432e83d30a2a1c2418e8c0112720e0a384c6930ea21cb434787650dfa0684038806b0e121b1a28ac06b0342011c04c86910ebe1aec1a3800f071e1584178820087a71a3c3b286a50d1a1d8c33d81a100e201ac0238515063a059400083d2927346f449c45158cb601c436385150d2d304e32d865d1be237d43318c01063a303e1458dac9537011c04c868d0ec619ec02c800322152a5e8de8a59851636a24fbc6590cb642ac6e8807100d6011c32f8347000a00341a5805902c2373410a81751b120114140840106ed24e63318dfa8e131a5c3318511083e0f341458d128d2f0a2c6da45158cc630d21eec6630a290f4e10d8058871306840358047000a46e402c8dad042a09ec6c5434980e201ac023865b0c4a187432c837d08120e8c14885830692375c6ca8ce5034615a404c8cc1197a1a3434885d90ec61d7c38386ef085e14140954349881201ac02381a10132011c20483a306fa0a44348875f0dde04ac34787650dfa1a9434687630e0e19ec0d0861d0c4a160c038865b0cb20e0c1a483e307ce0fa41a3842b152e379a1a4c41b0cbe14ec1d1840906fa01c403583491bce023c2b483d31b4235c42eb91928707106c32f853b00e2196c32e8e0d1b061b1c29391ae869301c403580470cb60014006834d0706015c0b08d7b035e32d2095c37d070a0e241a3834d17c6023c6ff407d834201c4035800d069a059418e91e880e301c403e80a1014635dc1478d7480fb01f414c807d069201c432d86591b9e42ac14d917d0e1101f61a4807d02560f7434b916322ad24de05981268d2f451c6df43dd851e04ae09585d5069201c432d86591b9e1c24855917c825701c4672812b04bb0a74672412b80fa01c432d851f0a360f741a4852108ee01ac02786591b2a373c34b8d772156458c14b812b032e37446a38da90e120f2405981bf024e1a7435087630ea21acc36481b502b209721eec07107ba0a6c672840d05321c221eec41b0692196c03e851b0a3e01c432f83dd19ca1034384828f005e08cc385c41b0c16189430e86591b3236fc2c182190bf627da384c34900fa196c28f847700e201ac02386e79b9e458c2438d471baa02cc0cf812f0d8702648a2810887bb01c414883490cb6196414e8dcf07ba42ac2038dd087bb0d2403e865b0a3e) (ReplayFast.packedGroup 6 0x86488480a905d615842b385f10c0246446ec425d800a01c4314861d1ba6043617e919080fb02dc038806b008e196c08682971b52068404c89f70d1e0ea41ce87651b6e36ac35286fd0c02420c03e91e9025f0f341f48436821b001414b8db0816f001402980710cb619646e180b7021a372c14c802f1b2604bc02d82951b4e16ac10d8a40825f0a646c98dcb0cb6189430e86590cba0df42b48583197a2fec8ac82510b56094c6e08ab922c20a12086c0b7065e175412e40b7800a014c6e1807100d6011c6dd81a1016e372c04c868f0d221a4c34a87650ebe1d4439786a50d8a1bf434f872d0ea604bc6df805b021a0a4c8eb8da6821b36ec6e581a100e2364c0868dc704670f7433184770a22148421d85f30bd215841c9412f80a636ec0d0806b008e02dc04c86910ebe1bbc34787650dfa00146e180710cb604bc1498da7152e1acc1d38223180a3712097cdcb14b625b205bc0531b760684038806b008e196c32c865d01321a3c3b286a5016e016c14b8da7230608ca05bc0531b760684038806b052e369c8c18a9702ca058c1d3839d015a02c405981751b8a36f46978d45028a010c23480f8800b01c432d86290c3a196432e80050812103420383d321fa09cc14e812f2156458c6e88d9b016e0f92097c40d0812101c87e80710cb6196432e8dcf1bd60f9c14b899906a20c746ee83af17c102de1828d4b016b0c7417c8b6e80b7196c32c914c800b106c02980710cb6016c30580b5224600bc363800500a6016c05a8299224600bc385841b0c1601ac0a98047016e02640d1913922c6371a05bc68f0eca1bf48ac86590cb642ac6e0807100d616ac1e88cc3084230ca05ac41b00a6016c305800500e201ac023865b0cba02dc05a82930a1a068404c86910ebe1a7c15285fb085e2ffc327831d025e147a152c05b016a0a4c035804700e2001420d80530c1602dc28681a101321a3c3b286fd0d8a1a9434687630cf6054c32d865d054902d605b841b00a6016c305800500e2196c215867d0342067c05a82548cfb016c05b841b00a6182c002807100d6011c32c865d0e0e33946ca850d0bf62fac10c85610ce6442c136867c8e0f016c05b841b00a6182c038865b0cba1c1c2fd8cc706662ffa383c05b00d6011c04c868d0ec619ec03880050836014c30580b70856369410c85ad00b20ee41d78e091bd20d3c1c6870188ee12340ae8d528b5b000c2d6450d8cb619646728dcf1b5217ec8558938854b43f46dc91892372143415245ad80d6011c04c86910ebe1aec038821903f6145617591908a1b2ffc21083cc885f196c2fd8663198d10ae312861d1bea160c5f540b78836014c02d860b000a01c403580470cb619646dd8dbf1b9624dc0d082930132364c348875f0d3e04346e38663016e10aa086c65b0a3e124423b8487021910ae0d0806b008e026434a872f0ea61a4c3a8872d00e2198c28885e9084a145205bccc50bae331a02dc29d0536001432d805b0342067c12a8dcf016b454c6a3405b800a106c02d805300e201ac023865b0cb202d46e78d9521560a5c10c8dd11b5202640df868f1c0e1d942f886a50dfa17cc339826d04e209bc68d8d89007a022404283e902ea0f441298162816b106c002805b00e201ac02380990d1e1d9435286c5016a0c740b2800b23e102d6029841b016a1834002805b052e36b44fb8577075e0e3c1a78daa816b01ac023841b000a016c04c868f0eca1bf436286a50d1a1d8c33d805300e2196c32c865d0be202d418e82a502ca2ffc006800b0842381c1e68700816b001420d805b0cb217c414b850d13ee15dc1dd8db680b71754029807100d6011c32d86590cba36ec6df81a121560a5c6e0829b1b4e460c6c981bf17fa300470380990b5a17c45fd868f0c1a18d43b285850ad61a943a381650ece02dc05a8758800b106c02980710cb6189430e865906fa0014305805b0532448c2c18beb0dce364c2b4834998ce32f202dc41b00a6001430583a300e2011c32d805b052624dc1a481a104aa339428f851b0bf62fac23b852115210d26002805b052601c4029841b0c1624dc1d1806b008e196c32c80990d1a1a3c3b187650e0e1bf41a48ce51b5217ec1c4842b238637421a4c00500b60a4c035804701321a3c3b286c50d4a1a343b187070cf601c4029841b0c1624dc1d18349063a0a921a4c65b1b7217ec663842f0cc6148428d8db480b7106c02980050c160df4038806b008e189430e858300b602640d08ce517d636ea02dc37d0c3a18942c1841b0c160e8c32d868d0d221d8c3af867b0dde1aec1a484770a3e25b402d8beb8bf61b9a02dc477008e36948f2821900b2016c001811f03f60bac08d496d86fa187431285830cb636ec6c98dcb1b8e198c2b48cc0800b0a74029829b0cb600140d082550a3e146c23b852117d500161d1806b008e25b404c868d0d221d8c3af867b0dde1aec54b8c0f063a365410c910900b2016c1758005023e0e1423b81050236351a607c0710cb619745f04a9780d6011c02980990d221d7c377868f0eca1a9434687630cf60944038918302ca02b4006800101660e1402b91eb1a8925b64b683a3052e27de035804701321a443af86bb0d1e1d94352868d0ec619ec0388d911b52086402c80010006059419881fa92db014c14b8da6927337442d58cc2854b01c403580470cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x4050825a8117196c312861d06fa15a42c1840b1981014e32d86250c3a196432e8dc31ba6381411f831d17fa30042d585df1bee2fec855828d0b05002e1488001014601c46dd9191053643da002c0050d3627ba002c00100e2196c32e805117c100060388053000200140059123053200bc03e8417106a0a548e482190115049e6e084111b8d002e14e80058002014c038865b0cb21974005812700fa001418e8bfd1802178c05840058002049c87f80050cb619648be8ce51bae42ac20b8428824f0a6c0b1800b0002025c023804f0cb6059408691ad1b2a375c6e782190a3e35dc248848708ee351c6a780b3024e1a7435087630ea219ec35e8055015200a42b082a482cb05940b1800b000201c40a9865f0cb6103c20a81ab1bae374428d8d7722c2420c29a81911a36168c0bc89788357000420a840f000a014c038831d03560a7c21641ab84a2196c32e8dfb22c20a146908271152505960058001000a01c432d86290c3a196432e8dd305360c746ce81651bda42ac6fb84111a9a2b4c17c830516dd0596000829b000a103c20a8df7053e38020b1c29b00a636ec005800100e218a430e81631b7e016c20881b51b8d058e000800500a6103c20a8dc1053e371a005c001000a014c32d8659001643fc03e80b7082e104c0978429231e42ac1a18dd0825f196c32c9148816f3394058c3431b0501f68a78dca8017000414b8da90016344c1e1841107ca36d2005c9990bdd00060298071016e00040059123053200bc03e82290117011c027865b0c4a187432c865d13de291452085df04a616ac2ec8a3f130e42ac2c1407d80a600040058299005e448c05b807100d6054c023865b0c4a187432c82951b2208645228a410bbe176451f858306fa344c42a913701321d3c339400b853a000605b800500e201ac023865b0cb20974000829301321a3c3b286a50d8a1bf403e812f0446002c6728dcf215637442d591bd07a2003400783e902c209640ba826d04e2022c68d400b84ba01ac32d86590cba0c745fe816502c6002c05880b302ea095c136827104de06ac11991d90d2e16ac32791631bd5088e097807d000a09740358047016e026434787650dfa1a343b1868700e2196c32c82231ba633941c48dd122c219b468d4223825e01f412e806b008e02dc000829301321a443af86ef0d1e1d9437e86c50d4a01c432d86590cba0c745fe8c0102ca058c006800b016205d412b826d04e209bc11986970bbe266c11142339a72348c6c78041010904be05b800105260cfc6d4407d8536000612e80b700e201ac023865b0cb201f404c868d0d1e1a443b187650ebe19ec35286c50dfa1aec09782330002373c6ca8ce5215608646e880a9237a15841a582a5a10a3732000c071000a0974035865b0cb2197418e8bfd02ca002c12b8271035600044278da4800309740358071063a059400080ad0cba196c600804704324424054805505d60f4c08f811523b908ce097800504ba01ac02380990d261d44396868f0eca1bf434687630cf602dc038865b0cb208cc6e98dcf1b2a36a485582191ba20a948428dcd00520d2c02c83cd07660fa41c98dd5086a11dc24385210a1e375a152c0990d1e1d9437e86590cba158488581b7001e09ac1e6826d07d219cc2f98436846704bc002825d00d6011c03e80990d2a1cbc3a986930ea21cb4348875f0d3e01c41528da51b32367c6ce82331b410a96097825d00d6011c03e80b700a601c432d86590cba08641a482a50ac20e0c6f283d3198a175c339826d071e007413543d38cb6196432e85df06662ff21c1c0b7043201ac02380990d1a1d8c33d8df50b5a421402c8de907660e4c3808e08869302dc1a18d72854b145409e412f84ba01ac023807d01321a443af86bb0d1e1d9436286a50d1a1d8c33d80b706fa04bc152831d1b2a339410c856901510a9630e86250b06014c038806b0cb6196432e8bfd180205940b18bfb001602c40ba85df04ae34e44ce826d04e2010c139c0851a4504be30e807d0c4a0df42c1825d016e01c403580470cb6196432e812f1b2a36a467282190ad232f48858cc1036e17640d3c26b04da19ca097c071000a01f430e862506fa160c12e806b008e026434987510e5a1a443af86ef0cb604bc6d28a5b07063682097c07100fa1874312837d0b060974035804701321a443af86bb016e196432e821904e604bc2f9867304da464413582eb036e07ea097c61d0c4a0df42c180710cb61964097856906921b9a097c07100a600140d3837d00d6011c04c868f0eca1bf434687630cf6196c4ce90831bfe0d34097427386fa196c32e8db9159e15a45fd83371981069e30e862506fa160c32d86591b3a182c7028569069232fa03ec25d016e014c03580470cb201f413980990d1a1d8c33d83d3034e373c6ca8219037e381c2f890850c0237348bb8dd8834f01ac02380990d1e1d9436286a5016e01c432d865d063a30040b28163001605d412b826d04e209bc152804701321a443af86bb0432069a1e9c00504ba01ac023827301321a443af86bb016e01c46ce8dd3043214548844273821a0a5c6d4410d80e218a430e810c84bb06840cb8d7680fb01f412e80b700e201ac02380990d1e1d9435286c504e6365418e816502c6002c0ba825704da09c413782a59a2a24fc6c242738d221d7c35d80470cb2) (ReplayFast.packedGroup 6 0x2ec0f9837d227e011c03882331b5e352c69a806d004a048c04c868d0ec619ec02b8dfd0a3508ce32d865d02e602b40f9800122aa011c03781ab01321a443af869f0a3e11dc8a5810880e308fc32d865d02e602ec05681f306fa44fc0009155008e08cc03780990d221d7c34f81ab00e216ac8f291bf1a7101c60238d2d00e236d20d5c1ab1aa508ce0238daf1a9634d46fd806d024611ec361421f9b82369c2d58dca814b049c029821f03e60f4c0298127043e196c314861d03e60c141e8837d227e189c052851f0a36125c29a84b922960a941d18dfd1c0a36740378d8c814b049c029821f03e60f4432d865d02e602b405d837d227e011c1a580990d221d7c34f83cd024e014c10f81f30696196c32e8173015a18a430e830507a20df489f80a5046645e4136825c8697189c30e837d093218942c1806f1bfe352c6fd808f08f6209a12ec21906fa18743128583008e0974339856922d60cc409e42339b8246346a2870900de1bea052c21f03e60f441be913f008e0e2405282331b8201b40df808f23e5087e1be913f000235bc6b28d59070615a403780011aba0864051804705e204f2093c29b081607cc1e98053081607cc1e8865b0cba05cc05d8297015a011c093851f08ee087c6c88d411a56366c036812302121a843a8869307ba026210fc65b00a60d2c20581f307a219740b980bb0036087c2068219071e10a2206c38f1b7d087e32d81270a3e11dc029834b081607cc1e8865d02e602ec14b80ad008e158410f8219081e02a403681bf0d7e381c39786a307ba352c17c810e87bb18a430e8305000245541e49190843f014c8c68d451a5e3724091821f2221049e029834b081607cc1e8865b0cba05cc05d82970036011c0938d931b2236648b48d411a563684036838f0246447c2bb80991b461a341169116824f014c1a5840b03e60f4432d865d02e602ec14b80ad0036049c10c840f08520e3c2068d4b07ba34d2214cd4907ba34ca206c1bf00da011c2b08e070152104435f8d511a6e1cbc17c8123211d049e0298dc11b7e46346a2812700de1bec20684770729103e69683dd1a8510366d38127037e381a205c0011aca000414b84079ab6169c8aa434b85360d2c0f983d300a60f4432d865d02e602ec14b83891b820f966cd8d4b1a6a08641eec2f9024644421e9c1a5033634f21e8c0a1014635d21c4c34d081e01bc32d865d02e602ec05681f3008e0264346868f0d221d8c3b2875f0cf619bc34f86bb04b20e241e6cd411a561ae48df43898cb619740b980bb015a07cc02381bf002200946978d2504320be488442598cb619740b980bb03e6369c6968d4304b236421c1c19b1aa90d2e02980010d31096609180aa80a700048aa865b0cb2197414880531abe33940b9801b04b216ac14fc3e71ba1096652c8053851a000432d86590cba014c12c90ab04f70f9c6b1801b02e50966029829100024554023865b0c52187432e825903e605cc182801b015a02ec145827b0a3e11dc1a4834b0b56366c6f58d4b1a6a06fc17c8123053e042a1a5c1f31b5e350c0d2825a8693011c6a98db91b4a37d40d282f9037e088c14fc6a10ea21af4892820084f70a2c32d865d02e602ec05681f30002455402380050466096c689812f1b36352c69a81bf0cc60be40918b7b020e094c3508a8f0ea20ac435e8bdf0bae080212dc65b0cba05cc05d80ad03e600048aa804700de104c2d58d911a5a350c09182f9020e1a843a88693013202846b942338002001432d865d02e602ec05681f3008e36e4706822300da43fc35087510d26096c04c405385220004023865b0cb208cc28f847700a60f0c1f183e707d2006c1a3835121f235846b7867900520e7420b838b0dda1d8c375836f0002170c8aa40538cb608cc28f84770a360df4148800122aa18a430e862704f607cc1828497051614d425c805322960a7c15283a31bfa16ac6d842a58cba22f4472833711a50a7e8a581f3000245540238d531b7236946c182f9231509ee1be913f0002011c6b78d591aca08fc2b4834d04f60e2c6ab86f10372085439786bf03f908ce30e82910c4a0df42c18001008e196c32c800504660f0c1f3801b068e0d4487c8d611ade35ac33c839d082e198c1c388530dde1d7c34880990136014c8b08d0e84671874148862506fa160c00091550c52189c89f825903e60c1424c828b014a01b412e85ab011e37ec6a586630465097632d865d02e602b40f98001000a354c8f28da505f21bec12dc0a11b050966145823f8002450a119c47b1959029630e862506fa160c6da810d0149088e0238d531a72058c6d241b5834a354c6a581ab8b56350a0b1c2f9158104366dc85691b2102966dc8d911a86198c17c8bd880e311ec8df4053814202946be4051870a002e893867a800b06940d48d5103e635aa000c65b0cb201c400080a3014a001400591f51b8645846f9829d224600bc14a8da70b560144520400b851e001600080a3014235d40008005014235da002c163063a01c4005865d0cb61874002400b82c601c400080a30136029400580530cb619640868d1b19ca45846e885ab0356290415782b31576173466141ab82c6002c67280710002028c04d80a500a6346c8b08dd10b56196c32c805180a230ca0b2cd9519ca196c312861d0cb2160c6e785691979058e00080a322ba)) (q (ReplayFast.packedGroup 6 0x1af46b9809d1a2e00cc03190910422361c0dc81fa80a3196c6da91c50cc62f0a017cdb90c4a187432c8dad0b0604342d08bd4804b101c6b240098c52187418280010cb619746798ceb19f2421c05a4005800a0a448a1802f22c60df4012865b0cb201446e88d77238e33942d59121001226240bc8d1a80a3458c1be9143227a014402991a7025d014e18e91630cb6196432e84130b561fdc5fe84c902ae36043b2868f013202740048d2080a30c748b1837d0cb619746c191cd224200244b881791a4500be30e86250b06009432c865d005e37446ca8dcf19ca04ac2b485ab00a500be30e86250b06196c32e831d005e366c6f58dff0a1615a433182791bf6147c159833516ea0444033402f863a187431285830cbe196c32c865d009e146c28f84890a7e00bc02885ab181a19c46cc85631b45014630e86250b0619746d28df51c12383c1d2856717c9013e18e86590cba013c2d58c150cc60ce2027c61d0c4a160c32f8df51c1a1324027802f0a7601447024053981a0564890899480a3196c32e831d0d2e2fe42938d82809f196c32e831d0d2e2fec6d285671c1d00be12186050b390096000865b0c4a187432c865d19e633e467f8d09063a16ac5fe908722c6160c0fc8cfc800b36bc1488db908263644025800119ea356c89e8d73000a026404e80091a2d00360a1805e801300cc8908063055e0aa2002cdb908263644025865b0d221d7c377800522c6147c6d68477069a04341c540058d261d44396868f0eca1a946dc84131b2236a46da84c923a60584045800d23a9000600282990cb6196432e802500fa00140008009052a356a004c009000235746ac82190cb2196c01290ab1ac60f0c0278097012200148aa80470c4a18740299123005e160c33c9131135e02a4894867722c20e8c6b34025800a0a5401281f3000a014c891804f0002455455e85ab2151013e00280510532013a028c0510009013e027865b0cb2197403e804f0012196432d90ab000a00040238d591ac6357410c80572246105c2b482952361013e0028299000a013c028c28f07a1013e002829500a20024002800122aa011c027865d00a6448c017821f082e104c41a85e10bb6178c689821913f6094c4c34053853a0012028c005052a0144036806f1b5d01460009155001200140128295053a087c891804701321a343b1867b04b216ac33f8d9a804b001414a829d047d002614780058002196c32c865d000a357c0b9801b053e00040029155001236541498da90b560a6c6724009800200141038009033235da004c053000a36ec00082071abe196c32e8173017634c409183d1015619ec3b1869d0d1a01bc05680470132042420884770a3e375a002c053000200940028293053600240cd83d303e63552004c6590cb642ac000865d04f6196432d865d001201f400080470cb6357469d913d1ade028c20b80990d221d7c3778be3068e0d446b0839d070a11dc23d851f1ad50026000804703e6357489e8d6f0146105c04c868d0d221d8c3af867b0dde2f8c00d834706a23584014839d23d9001632c865b004a42ac0298001008e00240488097000a147c5f183d308ee0d1c1a881f3091235846ae8d631ab2168c014821900a20162004c0530cb2196c01290ab0786000432e800900b6358c6cc80a303e605cc10c80bb0851002602980250cb2196c32e800900fb05cc038c01b07cd002602b83c30002011c6b78d5d1ab219e420b80a304322f8c1a88d61073a2a6c33b800903f9015e32c865b21560004023829717c6006c1a890f91ac235746b18d59227a356c014839d0146086402c867b0ec61a3435b8099015210242b085671ace17c43008d6c804b00048aa812700e20a4c11f81f3036a049c0388293047e196c32e8173017602b400d805307a207cc0009155043e015c023802521fa37ac6a58d351b5e048c036807d01320d0c8c7407d808e1a443af869f00f900960938071052608fc32d865d02e602ec056801b00a60f440f9800122aa087c02b804700de009404c8413016100960009155052606ac02386910ebe1a7c01285ab1b5a34b4091807d821211dc1c640258d221d7c34f868d0ec619ec0238d391bea00940918055021208b423b8e0f0af60e42038c057024e014c03881f307a6014c093805700e2196c32e817301760f440f9807d07ca016a03ec12700a6015c03881f30c52187418280a5026601f420980b6826745e4136806f0cb619740b980bb015a446c0ba83d103e6011c04c868d0d221d8c3af86870cf61a7c1118133027a45a46a08d2b00ee048c68a805504fe441209ec06f008e0264348875f0d761a343b186cb0d0e09b4000915504320ab42eb9191221607fc1e3800303720be403d8d3f04fe3432099c0471a8a34bc0b18d92814b196c32e8173017602b400d81f304b60d22038c0011ade08fc6ae8d651ac63564037841300e2069400291631a7501c610c80a30002455402386590cba026434686910d261d8c3af87510cf61aec39680711a760be409e81fb0bae06dc0d340718432028c00091631ad6198c03880b91a4e02ac0998d5480e300040238071233a01546ab80210052070c00f834f1ac101c600091631ad6011c08f8115022e0bac23b848d03f6144c6b48003095e016202bc12700a600048aa80a5052608fc0f983d1036a08fc32d865d02e6) (ReplayFast.packedGroup 6 0xfac4014491908e200c24884f1046a20722edc81d0b7611b22a5c54b103a211c217846b0923198432c84908a97200c11a83eb8a9601ac03783eb08110dee021837686eb0dd400b837a8b730fc4219442f900616e440e823500d601bc21784090a9510be2dc881d07d716f42f08724846b08d441f842f09e61c94407871106ce176a11ac06b00de01a411a8409106613b4407841f06ce0fac38185e18e22176e85888270b7f190c329423580de01a439382350b7e20cc276880f083e0d9c1f545bf8e4a1c44254844108be16f61b588468b7316e423785bb8c42194a2dcc84709ee173c40745b78a0614b22d6c4eb089611ba2d3c50909a5168e21f870f08bd168619983228a9720cc28ac65b0cc1144e32c86608a230b14173450f8c960bfa286c2650659142e38886de89cf13b41ec815c89c713bc27144e58e1e1414399852a89c705a40b244e18a06133a26dd0d90e490c9630c83248993078c1e644b9883614aa248c5c310a1121e06a8182885f01ac03784e909e220cc204881c885b1a14354442b84ca064a214c26502791046132840f858a04f2206c0f305d1102e035806903620602204c44109a10ab6276815e80b300fc043400b855a002c02c4407a26a1a1a1f2c54d02a900ce019808687bb136c83d410785e6041a1e9c0c7058a05aa028c03900a105be0b5816f019205721aac04306a901ce2aa807287a313e433043cf86b60d6431843cd85860b8a1e5c4f50cc10f2627d83fc878f13dc33043c581f2040405e82e2871702e408e4389808211a41a6c34d06f10d3e1a7838c870f0af418f4011a14e00420e3c1c703d90e1610f85e687070d3c1ca435588d20de20dac2f5035706d488981aa86a7095c0fd434d86aa0d4c318434b87f21982181c25b0a5500de01b806085f70bec311830283ff07fc8ad82ac80b7005c02d404b8096442a1a4c03500c10ce60268676865703a484443298cba42ba018c19900610166023805880ab011c02a407b80d201ea156c04d070d01de0348076854b01bc1e741fd809607f20ffc04b03fd043e024810e8217012408541078092041a03cc06900f10a7e3b0874884ff1d8438e427b8ece1aaa0dbc763036d09e637486e284e71ba436a425d8dd21ac212dc7390e6d096639c872884af1ce438f42558e721c52129c7390d5d08fe3aa874a846b1d5438242338eaa1be2116c7550e8107e63b581f884471dac3a241bb8e5e06ea10fc72f0ea5086639786b4840f1d4436c42018eba186a0fdc75b0c3507e63ab861a83771cf42a540118cea00420dbc66b002106d60259108835702cc024912c834f190c87941938cb216e20bac65d0655059632d84e282c719642de41618cb613920afc65b09cd057632d84e082b719642dd41578cb216fa0aac6590b6d04f632e832880a70f0c02940018002265a099c641217104be1ab838c82570004684412780023412091c0011a0504860008d00821b000467f4109800233f205bc00119f502d60008cf68163000467a40ad800233ca055c00119e102a60008cee814b00046754099800233a204bc00119d902460008cf8811f0004683408b80660182039c553003d016e00e81f080a70a3c0024021800233ac17a8cf2801b00d40064005800a45ec002833f004100c60578121020d00be00a8062800b0a3400240098036004c1bc4005800a07cc314861d060a002401782430ca100be00281f30c521874182800900c600d432f865b0cba35fa012c037212100260a98031000233fc1488d090b560a2c67a4005800a0a4c01280050526000432c802f001233e46e88dbb1b520a6c67285ab00a6018c01a80370066064c14181551a162502029cce5052636a46dd800119f2196411d82350c1237646c482830bf209bc56a4009805e002484b404f838207b2004c005005e0024027861d04761942027c005005e002414986f3063a018c32f865b0cb2197401a8033032600e4685840312e225cc1e3896e805f0a34002c02f000a45ea017c33f000a00861a08d748013000467b8001068633ba002c28b0c4a187432c865d000a0a448a181a1033e09546e88d951b5233946a391630b56160c6e781650ad2056c6064005a27a18a430e8005060a0a448a1802f001200846e88d9519ca351c2d582f50166012c0008cf906fa196c32c865d16ee2efc0ac91c712ce147c0c98477021e1a843a886bd2212084403140218c521874182865b0cb2197418e80211b36352c6ff804b037e02cc17c8b7b16ee198c2ef8dfb0402147c35f84770e5e1a8c08740218c521874182802105e2014a010c31d0cb6196432e87d716de2ddc1e484c9035616ac1e580b31b4a38340df851f08ee057408786a10d3e1d443af86750d921a9c008825702be0084039826d02ea09ca004c02f052218a430e8005060a189432c8583001237446ca8dcf19ca351c2b485ab0375002630e82910c4a160c01791430c520014182865d063a00246cd8d4b1bfe023c17c8b74801300bc1489143063a18a430e8005060a0024027865b0c3a1974313851b0a3e125c25c8061006a00cc0c98d0b12ee015e19a895880a70bcc6a040518486018a027c0010cb219746798ceb078a3422004c04f001100be14891430c52187400283050002196c67a8da91b5e36446a18db9009602cc17c8413005e0df4028851f08ee057408786a10ea2))) (q (q (ReplayFast.packedGroup 6 0x19b24b3c6350bba19924acc49b21c124fe49f8c8c8afb19042be493f8bba321a49cc311060e279249bc311060e279a472c5d90bbe31123a0c5d90bbe3222255c4ab0e8123762ec85df16bd234e22f847d072e14aa42ac4550c61214e220885308111ab63568853a17a117a428c5091939213e05c8300908f01141bc483f860e2f1241ac307177520ce85d8730904f0fbc330481d86222952407c1fd029d200e2eb8c8a8fef0e042b545af8a8a177c2d747f586662fd23f1c36b216115de2bb8c488faf0e342c1472d893a03540d8872d0cd91e761838bd68f070c1c5e8476b860e2eca343c5dd0d0d1d9e5a587658b922d423b1c1b102fd1d8663884a318411d7e254849d160917860d988608a6306c429885e102fd1d7606a81b11e3a0cfc78f40ff817603fa3a0c4a9093a237228ac4ed0a291c762e085c319991c0e8b286668827104c5ab85c116b1104e2e485c316c5041e20981068d5f18d438e407b88361d02016c02d00f50ef61d48702837f06fc1de45a789da1aba0dcc027037101e622385a6805700ac03c440589f610123adc33521a500c602480308eaf01ac32c865b00de35948558d6300da356c1498d59052e35bc312861d0ead1d6601e81f0800715a400147578ad2160c0d7475585960bf23a9c59921811d462c286508e9f006400981ee83830704107474b8c5a16023a4c62f060107f608d838b02a1000e00181fc8d7f1afc3a485cb0b92318a3a4c6bf19ba173c63546bf8b821afa3a2c6df1c5e049470f413989e211ba098c6df026204e470b474187460272372c5770dca311a2bbc5dd0bb2310a2a8cb09184203544bd405586da0dac4fe40239dfe3a04011805489bf070c0f641738aa2007a03bc577071d015604d807700a9032606484df02e5028609d80a100a9137626e851a8e7b154c1eb81548e7713ec0ca473989ee11ca39bc3971d1d1cbe220845e8e5b1c3c39985308a2f131c28b47298a6e1982393c36b093e411a04ec09d075e0ed482d409da08a0eec825407982fa027403c47219c7638fc1cb8e3c8e3f0e5c716470387421c0a03dc27700f51c762ee856a8e2b177419a86868e1718bc31184988e130e941d88e78877b1c2482383bd20951c261d983b520bd06fe1ce83a9074e4152025c1bf00951c1e74483991d011c16029810c87cf0f9c2b54703873639ea380c62b0c3e125a37fc02322651bf637e8f7902f63b3a37ec17d02ee3aea37dc3d902a9101604184048167067c059400f801e386c70881791c31003e0078e1502f638d2007c17d02ee384a005c2dd0abd000e007800300151be621f90e68de738a4378c1291c751bbe32186508ddb0cbc18246e982623882373c1291c2d1b8e71081251c351b7e09d8137025a3c4a36cc4670cc11b5636a90112006158c80946d58daa41842b290628dab159c2b490708ce719cc39846cb8cd20c0e18187728d93191432846c782d2063a362c47f216a117a2f2c4eb0cc10d4e31d835321cd0fce21f90e70a560ce638c873083fb0ce40fe42a589f211b210fc3f306a20f7a083c2a50bca087c37f40af834a02bc09281068d87114c1afc35f0c611afe2e285c318c91af663485cf19b116c62d8835f07c11aee0a983208d731ae435d886701a625fa35dc0cf01aa23d235cc8b1129e034459546b78e42060235ac65d0cc11ace32586308d6313d429d46af87b2100a356c50309951aae04182848d4f12fc2d646a58982194a349c0d10d251a867ff82f51ebd1a7e7ac82f51ff11a7675582f51db51a6e25b85be8d3307ec12a845e8d2f13ec20045e98baa199a160c5e9043e0b0234ac4ab21911a4e21f84a108c11a4601180548d1f140c266468d9f2e3eec0bc8ef68cf3288c508836913fd0f9e307861508f902ce059867883b70f841f384ed046906e610a81b903b51a2e07482e88d0f18d4333467f8cfe39b410d8ff08cff08ac10b82291cbd123e229848f06b618c233ec045069919ee02080fc80ef1a2c03b40c7818e05ca33cc0490d8519de060811c8ceb13ec04181948ce71da433246718986195a337c2f31e9519b621f849d08c117be21f85ee8cd710fc24e850521ba1182327c49d0c4f141406c861b8a5a17e612d87728bdf127406c84610bcf1c443b745e3898613d429c45db81ca0b922dec4f10cc1152e278846c846b11440b24101817605aa07dc101002603ea0d7c5e3103a08d42a5879d00d601a424d81af107e130c25b8783104e034421f8183218a11820d7c54b0f3a102c24d854b0f3a214c356825d0e2209fc39d85bd035e1e0c25d8803104e141421f90b10bb614aa2dec25d0e761ab4388849b0a961e74429852d0a0a209c25d8783100603442de84628bc7152c3ce885300d601a411a849b097a12cc260883f104e1e0c28281af21de06042f0c27b0e65152e11a84910a9620ca2edc49b10a618dc23e83971005152e24d885300d601bc2a5883f098612dc25e8783104e207431b843f0a121024392825904fe1dcc23f86690206041419783330fc61fd432282cb05fd152e429849b00d601bc28184e10e4a1b6c388827f0e6614b429581b30f06130425d881d1006209c22090b10c6e0e5c23e44918cb613bc330442f889611b21f5c357071d08d621780cb1006214c035806f00d2124441f83eb046a207427c84eb0f3a20cc270872b04ba060a1f5c54b0bb6) (ReplayFast.packedGroup 6 0x3a7c0bc8f1a83a705f40bd8f7c83a3074c57381d11511074e0ea81d314c904fe094813b027e38ba6cec32702dd066e0cd8f329b37446c04b4a9d8b9a172454e4d95802636526ccc2bf06411b9e09a86df0dcd365e036806b1d65365600d83769aef0bd46bb4d93915e22ac28288b8981f304c60740c18182045a1cac3570729364604582449b1f0f641564d8d817204626c5c0ed05d13626280852c9b0f34dc00f80db05c9361606884629a8f0b0c6a34771847e1dc26c1c3db02b92dee5bd876e926f24dc188830d15dd097e133825f1979101e0c2816c805700ac20380309b03150c6bfc63b0d3135f638786f69af715342154d79887e11f26bbc2f31fe935d61ce90529ae70bcc1788f4c9adf10ac1328bbe99c7190c6b7409f89f2338a016c09f005910be275842e9ae319146854d6f896e19526b6c1e305c535ae16482e49ad312fc09c4d67836214b26b2c50321a5350e0df8e7d1a863a526b1c113071e125a6b0c113060134ee60e8d3a9a6334c480f83451f75357e0a4824c91770ccc45d467b832a064405d867a81fb010c07e42d3803e059c1694c878c96321a6aec5ed0542182a6adc4ff0cd109c605a827101311a9e07386a690ab17ac0c946138c2619a2323c64710a93566199832085430a2c148819284e30a5415082710161355e0e1826a9aab030408a4d53a30206426a8c351003d353e1ae83de9a9b18bc1724d4b822e0c026a4c1890cc1351e0888cf90532143a059c47b01651ace16186b29a8b399c812839d2051350e1cd8e849a830ccc5b449fb93ce0cc44fd4d3f866a467a137d01f1fba09bc80b4d3d8602031606286309a77192c42a4d3981be007a69bc2c70592007a60ec2cd059e007a191c3330cd24594191475f8ebe30745924d35888e142487340e189f2113c00f80e108dd1a5e04186969a670394174470386661c0c1914b6d86660cd45b64d31867e0d047d94d2f86660c7a46bc33111ad331628189c291fb0c4c4e748ef998a241428488fc895712ac4774d2d921614044814d2b8a0a140c5164d29989a107c636467f8cfe08bc115821d1ca5349e66189b7061e21aa692c0bd017e18c249bc937139d348e32c907e8d0f0ccc3434d218a0631a267bc33519ed34764608307115132066408b249a373d7c71483a31eb9346608a84969a2b188c3294247849a00dc12346ed8c6e1bb264bc441087e325a689c43f145933ee67d82e28d87114c36183609a230c1c5d34d0f96660c1c5d44d0d9dfa3f82332c6370c321992685c4c30ca5342627a86b49a0f17445354d058c8e18c40b9c54f02e51bb638c8769088e142423f866902061bb2681c5d114e134061b8847299ff00740f6461993c611fa266c619099933f63878a9099f7077c0f3801e99f3192c8764cf78a061a3c39190d2994318e431f8ca099eb0db41b58c1a948f0c445234cf389661952678c637088e1424694866899df142403c87230eb501fe03f873a8c37186c3344ced8082013a675c30717a52b2656485c10b8e170c56546738ce614b2674c5030a0a325a671c0e7098211ba662c5030a0a23ea661c313060e0c4443649078626241a65fc313123132f64bc89ee993b074c4354c93860e2f02542c3071509322e189891699030c1c5cd4c1d89462c0a477c8ef183a129446d44a19902309c25088de95231ccc3b68a90990f114c3184c81893e12b447e48ef894612bc4774c77895213948584c6b8ca2195c32184c498d30d9c20f84a9219a1cba548c6370a0a2a42615c50512cd1bae1838bc286df18d461541b7836e1bac1b74c6788821332347c4410d1d1d16168813c826304c43a24c63a0ce3f3c293906c9887108c2128b00841308242c04c33858a03cc1724c17982a2d242808b40982b14142818b3485a70b4c0ba4c13982640fc2948fbc982714942918fb8981f3eec81e852720810b4e16882d3003d30361838313118d30162608656809301248a04c01860e2e725ffc4bb15ab166484d46ad88821ab2564cad50b9a17245644ad599ba174456a4bfd89e21ad25fdc11509312fe68289059073a3a3a4c4c50313112fae19a80d897c30c1c5e543b789f21ad21d8c3b707620e948224bd58a12326a5dfc62d02792dee14f856a86f713ac225846d0b5a0d441bd498f8cba0b2c322863090a70d9c4294941928217444c74a918cca2a442954b7789520dac22f493d8b8624f25b7c5df0c6a19923aac20b0ea92d8e27986b495a7190c3184acf8a0a19923fbc2bb0c7a07e22a2c5450bbe1fda557caaf0b8e17446404aaf955a170c5574963860e258a469c25b04ae095431b843f0a0a234a560c64906012af625d86430ca924f62e3893c92df25bc16f4ab9862226b251fca3f14ee17445ab4aa78c8a296254dc32f02792a5e32490de947f170c51f4a93836206b44574a91883602362ea8606807b00f4046435f86ba0d7a52dc15302c929662cd8650947f171c53949ef93de28fa3aac6490ea928fe51f85d10b9e2a9a51fcac90ba6318a4fbc4e90cc127be2e285c30b8e2a924cec03d010d15f62ca857c93370ad4306499996ae173c58f485790ae170c42549978c82160a4cac1b1035a24324c4c505192507be00b81ee930f114c00f497f883610124bdc639066a199a4bcc4fb0d6914ee27984310a7525ce85f840892e303040b6496f8c3211824b6d077217a)) (q (ReplayFast.packedGroup 6 0x245c2e1891e969f17242e08914968b23a459ec5c911d92cbe2da8630961b0ccc6ad4afd95fa271c189887c95fb0c5c18888b095f72dd4605442d8ec610b413ac33304e92bae1998afa959f18b43118293052e15fa0b5c16b02bd29de223850908f903ae62c85cf1951037606e80eb003d234e24f88d2899b166c26649cb8c6e2b3a4ccc3a11bb50ab61ea82ac92a713cc70448b589ee3402138d12904e11f5e32c83ca8287050c88a474980d2365a059c41501651ac61678d3c89ab19043eb44cb984a30d42828c308773010486d43b38176061c26a42c18c421d220d4c1a90cc60b020a0c1411bd60e9c1cf83991cf505060a083b907660eac74143b9a08a0ee473c41418282411a1e4c52b0996106c1e183c88a93141436544b98c8633ca04fc99909722cbc2a4841321020f4404f861d12a622d225ccb0d16ae152427d8dcf0d622d3c1b585d114ee020c2488b4516ca1cbc35685030e1e0f0c39984b9080115262098549116a2bf44a9c3170ca2166c4e5454992a6373c3588b4f21ae2cf42a4864516ca2bac2828beb163f17e46b34549967a2c3486f8b5d0c760e0459e8dcf0d622d3c5b285051ace1cd413f8b1f08fa111c5a241b78a8615240db468f82b21a3a6e7ce851b9e2cf274ac36b08e5373e6e78b0c9d1b140c3654dcf8d622d3c2578dce9d0b1ac45a784a316192c7e32d8b570b9e431c58f4dcfa1ae22d257ec6451b9d03de07b83768d63104c4cc8e85086213cc3588afd0cc1373e1878aea95fb254c32e865b2236435457e8159168919263248dce9d0b1a6c8618b3d1d0a12f4597843f161a126c27f8b5d21ce1c6c38787e316ad15ae2a185890ad53a167428b569d17163c0fb90049d0b173c58f8e7d89e610c429f41418282415a6d9c299052604f237fc37506f200fc84e441780d2011c04d86fe83ff105c2b481fe98df0f646d9845901f2010c01d85a6983f1dc435744ab82c60a5c0aa44a18956128460f88f3094e31ba24bc497017234620e5c269039539b668a82e29ccf12f432b4e4388a2139a71ad0e5079a03a40274e31950626a45538ab48c1f150430785e9032538be45d862b1b1d387e19980d89c37461c0f54cf599ea308c1b48c529c33220c2e4887c9c2f122408d4e158b120e0483044cd856a1822100c5430c7608021f3c63b0e32088c1f343218eda1b7436d84cd0641015602a8679142d384e18b830d117919e633c805506ce281a0b9c0ef01be05ca02ac0550cf138462cc86c8869b00fc1a64987817e261a707c0bb02d9021e01d80869c1b0b2408c4e0b879e0e42339c5030ce537066e08b36843f058c10f82869c1318743304e07803a09ac14b873c9c0b05241a44e018032004c0f64dff84ca0a1a288c0ef0a2117ae2f58d7a92fb34dc173473986e61ce2287c2c305c6143c0f48113003d14460f48510929713c429f40f78036005c07b40cf81a625f40678b2681a70344069894a996b14046584c95992a141465a4cb7996e33a46634dfd9bfa3d040968e429bfb04ec0948e308ae30e042b841419bd60ebc742413f827e05026fdcbc50ba22a1a6fac26502c522ee1ec81628dd307a407a82e6880f02ec20346838dd20cd445d43e187e2022400b83e089ab13540b643ed87da10da10cc2190d0537b66f68df51d3137e61ad81549bef0fac0aa4df59d2e0a3c1a08e9a9be7180c21d4df1871e005c03140c5818603126f7c3cf0719012e036804a9bdb0d1474b4deb9bd639f41d1904e9bd70e5c1ce8e8c9bd30b8c8728de7808203e26f2cb550626244a6f1c8971bc3174c4744aab8ba2173c555488f8b9e223a4f5ca2b066627aa5f7c33317dd3046608833117b1302e5e9833118152dd619a833316e5235e19a833316e922ee46b86e9917623420a0c1411c8204b479f414182821ba26efcc1d0a1d35ce09d812d1e751a7e6b9869e925b24b46ef44db8882136c265492d836606b44964ddf90f606c442e4d41866a35025f9cba906622fca5fbcbf706622eda373c44708f91b8e2f6860886df18dc1b745e78bce1cba36fc6df0dce1b8a67ec43f19fa117a6eec6ef0cae196428e85330cc1376e1d183971d0137661d690569baf130c25d85189bab005400e83789ba742fc268409d8b0a0ea404e4dd18c8a19526d1c5671d151bf637e8da28e97188c3a54dcf8416160431682fc85ab007400d82d49b9b078c69942ad8036115c0b582ac9b97021c1434dc9a14a433c0208dba9b8f2f142e48bc894cb17445324dc58ba2267a154c5c916cd09f613e82a89b8717245734dc1967e10945824dbf916236f62e788a69a5b0fc421b4c558b9223da02cc3f700b126162e485cb18a9244606a898491df23bc69689109b77099413481ec9b7313dc2894db785360a343044db58b92243a6d9c101055936c61be84729b5b0b1c1714d3b9a76007a6a7c4511a9d36ae276815c8cd3192c08884968bcb196c2f246198c6e18643344855887e18dc06c8505093a186234ac4bf08e914be021846c88e7409c21f90b684571a5425a852e844f153442a421d89f211ca001c4170005084e109822b044e08747e942139b56084c1108ff09b573f6c10b8fd49b5313dc23a4da78b36195a3fac4bd0ca905f63fa8cb082f705f40bd81771d9905f675c817d1eed368e6d18e9c9b4b3c5c0bc8f209b473c8c0bc8f189b43006c08e4d9f9e4e) (ReplayFast.packedGroup 6 0x30ea731c6290cc1346e2e7891691cb17047bb46e59cc60e5c732409d8dca239203dc09d00f533ee09482f51c6d33a60968ce91a351bc63788d1a99d30ebc1ce8f648e0f06fc3834121824202dc1cb8108996f00dc03080f505d11ce639c8cfa996b32d465b48e591ca313266ac0cb219d32de64f8cd50a1232da65acce9196a32da7bbc5c314a9313e17182e5008242621f7c43307260fbc1b0435580860d5400d80f89897313c17445778aee312a4a9c9530ca12a062e88a809ebf380c028828892fb07844be4e0f9c1e0cb2529ca530b92297a7adcd3705c52ad61518ab49eb3107c5904f55880a354434b4f51919237a62e788be9b23109462e4a93856a26522f0ca930bc12656141828905263642433c99510cd379e1c8835908d91ce631787389b3b0b146f34a778c6e29da050c4f51b39009e01380a09aa7197c6a94d3b80d634ea45ac44d1169011e023913296bb0b0c6f4467987d219e24a6cb5d0b9217045e7486790ce06cc4c545e18bc22532627c0430789239e2e48bd286d30dac1b48b8f11ce04146274e77a07639dc1ce90369e9f078c04d8d4d078a02047a6c2af051135361578d4c9e970dac5c74739858e100439c8d369cf734dc73d4f49889a33ea7a1c41b0d2d3a0e1be8d789cf7361c00c8cfa9c03111c8d04de79cf6433a69cc1e70d1532562e08cd69823176466d4a8b93122f5212fc25f081d0cae162832b219d235e46b8c1090a33254281885095132a2c0f381df1511346631782c91a312a2e17182e901de34da544cd371a720b920d4c419035126764ce8a890b862a2a4cec5c70ba22f3a4a0c2e305ca38046f3493d927a25022d6c99d05050ef678c85ac813b02741de8e79075a3a0a7a0ccbb0a0232a279fcd3708020b92799c72f168d199e69f86669e6318a41e54f2f86ce31926b1c2910499349669280f888ab11543258d62933b2674142407590ce23a403a88969237170c48d4f238862427a790c3330c3532ce1a0852c9537099454d41ed803a005c0f64bd597aa32ca78dc14d2232053a4a5c4bf12953c6622584eb02d602ec0af4f17836224aa789c52f003d168e2d1876c880303d478940dd89ee1004237846d06e20372200c4f7089a113c06e837308e90d361fe834d080114be297846e82e302ec0b84f1381c6007a30cc509088e0bf4180832f02061862419c1590a0620ca358c6b11a953bfe19985050c350cae19582e29a0b114c6824e9b817603e2288c3db1be9059e16285110a1a059c74d4321866e3594281815906413bf62e889a29dc3196c4fb4c279712170c5c34b7d8b9e2df20cac4cb0a061424613403f807e020c0ca4ed58cb241f26a0c5c9170d2fa65f483311a822e324b8c46705c90c1616583d1027a05d42f2829312e20c122b9c3cf0ae53b3e18b831111493b3618988709d830c5c4524ebd86222c22446c5d111191ade35b84d0832b13e40ca4ebb8616274a01fc4f908de11d42268377007e065275cc5c314153ace7598307062622f2759cadb061e229216ac2d51bdd3aae5c385c9171529f61838a7c9d3f173c46c4e9d861e274a74dc073085531262e185c91891360621f8d809d33054c0b04e9787b205820b7c16f02c13676261853e9b0717445334a9d953a2a7e2e485d1153d2a7654e8c3e9aeb35d460d85c9183135d62e585cf187d2efe1328bbf1be91bfe37f90b28d8f1b1c1938d8e8d8f0f6414e815a89c713bc0b486c709c603bc6ba48bb89da0f6445d8d9d02c1116622c8d83003d3a1603986309cf7036c67d4e0986e243d269cc0ef1a7102e605c8116818b031408b4deb9c6604ec7a14ddf825a04a47224d738c5e04e26a6c083051108760798d4d04391bce6b986f29aef0bcc1788f4e9ab335647fd45479aee3d541788f48836f151c0db4d758c5e1164134832c95972b2c2e98c6480f701ec7488d7520b5266686586230d49164614b816280f701ec4cc8e88842b150c2c882149bb717245984dd98b922c3a0bbcfc31f3605dc79745299fa214a48354d4f9a9e04ba6e7c39b1bb1366682a905f072e419a69dc06900de3af2024c06b0091321e6438d3a816701ac0594d9785860bfa6adc341068a3d4222cc45908ae007a645c2930509028611280a0842b08b4119823f0abe0f0410a856e834b234c3b98c2a83431914352419b999a329c2828ce08333322c5ac4197832e067c0cc81a51ee9065e0cd819703423ce20cdc19b1e6130c613282848137078c17440038136000a4bbcb85178e0e045d6405780ae30c44bb4bd597aa333a617c5030a0230ba292c5530aaa0372291c5251f96148c6314d5985ea3d6a292c52518c534f686790e50679340603680691dc133ce87c801b17c515fe311862d0afd33ae24f90b11afa0efa633c4a3088e14041a94689a17e13822dbc5c9174112d625a85b6805b00b4344916c97d335045f4483398ce20cc6b341d383a63b540bb8ec08c271cac12c82790ee6184a380c38f0e0130760ac844122763662478cc1d11e1015e618805683bb07740f2801e91e3192c8868dde8d23026c34840cf819e23c406a88ac8c27184c6ac4c5986623662618c333066225aa612c5c91641286e50b85c91435302e60585c915f9302e605888306262732605c311062e22da5bac4310c192c7e58f875a96cb33ac5ad4b5d97a2170c5ed4b57972e0c1c5904b4f969e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc19a8b6a81b7091406d836906e2296430e866109da0f1457d893d133a2abc19085c7156e2b3455f8a950a063072190cc0919be332c1908cb8878b24f44ce85c30ba22a645618abb06422b5a04ec195013a410a1b8c0db159108262a790ab04110da606d89ee8693093c143c28d0495036e01b80db01d30d2417482e301d218b414340db806e0da406d81df03ce361a1b6ca59113d0da61228369113d036e17482e301b603a4163801e86d3154c1b484fd0a250d561568d868693079c0ef8da30956154c6c342879b4612aa122c999006d02662748a5a80ef17446f040758b92248201ece610b0e3f340948f6c806f3f3c01b803d058a429486781e717fa245202bc2c51ada227a01ec03d00ae078c7364057807a00dc6d386530c3a01d201ec077007a026c0f183c5002e312c6b68629048a00dc34d87531b1a0e4402b809882f32d1407cc5cb1a3503d657d85c90b9e2e5c636833717d900f601b803d05ca188c52c862900eb41f444f403d80ee0d5401b803d00ea02fe2cd8f2280eb00dc01e84f30a262b2201ec0370ea61a6c6c68077067a227c52c859b0c460b8c0f3803d01f2006c1c8807517d2100472e4075867a0a1c2278e77080214dc28980bf122601d447f83811de102fe2c4891a81330cf41ff40858b9e17245cb4077806e01dc0428d7305c9021603b803709e20cf407180f5013211b4042837706a2001433040998c5e3d22042c3710e7101de25e803680af1ca4227403780ae01dc12280371e9e1afa03bc0571ada188c32980570136119c7318d6c80af00dc02b8da71591015e02b8037017a2b2202bc0bf00ee369c01b86f103be079c79f8057116a27ba02bc6f103ce021423383490cc20cf40488d9b015202640bc8056850f1a0c22c8dde817f0b1486780e30bca126203bcac9006f00dc6b681e3013618b41628fcf048a02fc1e28c4b002e00ec143833d222a01dc3a9843b06da0ffe5f484011eed0db61ff83eb089d01de219836d089e125c2cc80771bed125e149824a86db10cc19e8be90802236446d88df11c20db48194401880204ec0948e2688033ce40968e38848b078c54940bf806e35b4162862f058e026c07a8f3f14a6078c3118fcf067a0b2431680bf048a046428c813f0caa1a0c4778995080237cc11c8c130d3e231a122c49706ae12aa05fc0370e3e026a01bc2450aee00da05ec4c50c86296201bc0bd03ce25c460882e5048a03e405f80bb1b1e313c0ef8591006e0ca456a81e701f202fc00d833d071e31bc25083490db131be3218496806f03e405d801b098a3414194838f087600dc2278a9c98230b1469b8e0717a925c6122889f0aef166c635445991ae162457d444f867a39cc2bb8682848b196412286610b3625c21b4c5ed02a9091605e81df03ce3cfc227824506d20b1400d888909d6147422c4889803612621b4cfcf11120da2529c01b09d60f6c0b54889803604642a9865905c2304431888890c8214646fe813f0b0e19346ef46d9827e1a0c2004245817a077c0f38244893305b419442459e7e09141b4c8b5113d091679f8553089e19641708ad2817b0b8c3118a59048a312c17483c5006a429419e80bd1b1a1314250813f0d0640d47dd8f5710ce1004637843306d2237c81e44018a3223bc82040bd848a0ba41e28035002e4294171862d0c4618bc05e840118de227a200c1150a3612641508a53071d0916171862d08020acc2f68cb703260a4c122440185c60ba485282c70802304436c8889922e222236cc1a7196e0ba432c8d8d0db204fa608c3db1e312f563168e9e8b0f161c65a4acb87ae058a552c5d71821262628e8164913f227c2e685cb0b922a9244fcacb0b9e17445544587913e21442c389891e8121464288cc10a0232b244fc89d0b0e2f5244ec85119a5222e48b889c9113222442f888b112a224c190889e922f17342e889169f9f00dc030803505d13ee64678f2f8b922322674cf2f190515de674857697832f042e48bba9a8717245e24a53849e15ec12248e591ca294a67fc5c913bd23de24c814509251c2628989ee830f32f40ba81870a251c1e48b836b11ed01160228cfe837f350c0df87090e0d39ce7dc8e73073a0ebc81c4fb9a06639bc1d190309a0b19642a686478c8e341400f4fb3875e0e8c8114f9b8ca218741e54f7d9e620b8a390c72114093dbe1b58c769e6b13e427d837491bf238c46c842311bd39ce73883971ce539867e781291edd345668a82e492e319444b886568e431414507471f88ce144a378c2e305d218a436c45778e421bc4094871f1c5507fe28c8141032a4174749906f201a086c0ff45639bbe3cd42b1409d813a15da4b8c62312e1368e1eb8e7a8b230dd41bc83510e7a154c2c845639b4639642b18e609e6b377c09d812d1e7a159c79a4df3886637cc39e4f798e52195a27ec3db09f93dde47082198b92238a0dcc21903711cde73f87371d0d3d2e7a58b949d3f058c1eb8d369ccb010c1bc4e5d9d3e23826d1c5651b4539361fa83748af315e41c94e4ba1c2203a6f5cdeb042e086c7344deb9cba08a47f7466f8cde0bd41788f568cdf19bc7fb4ddf9bbe37aa48ac0f901760ca2475c9150b9e23aa67fccff06f1392683e83749877006c00b80f8985f446417445798af237ba117c22f043640141d190088997392c72683971c9106560ca84cb185e) (ReplayFast.packedGroup 6 0x6c22a444d8aa62b2a182c44d1c11067e32e83048093067c02444998c6e152224bc4ff0a45123e2e78c2488cf173c2e48c6c87f70f7c6fa43db94e6174c58d40d387f60f6a03bcde300ee223a067c4630e5e034c067886488b304a405444578ba6172c56c444f9e662cc2210c09d17d20e0446b440d991231d41c08c22870b0e1435143ff8b9e174453f43fb8b9e17444d243ef89d205921edc9ad0ba6285a131c6591d09087e131821e87af0c040a290e4838f000c0e343d5800637221e2c97d003d0ef613085cb18b90ece15882950b5a0a141fc860a876317342e489ac86e31104689435d8006083c0e08dac86af2e841a9c5c9174d02f605e835286ab1724514435394aa172c50b40e3810a2f442e58b94817b173c50d4089861a2312001c0e306a62a24001865d058a0222001c0e30c860d4c1aa800314b2132405e8ac88413057c104435381c6435c1a9800306ae069c071435b897a43821acc5c904bf174455840e381c6000c16190e921ca0f3406f837081c7000c1d880e30d92097c1ac40e380060ec4071835b06b9038e32282c301c603b46a583cd046e1b221adc00321c212f46b8835a86bb1914262835d04be37421d8d0e500050eae6a28fb30dc90dee1328e0e8493454412443718c8a194411b8d4a86db10846c84361954e227a1aec0030586313c180435b86ae0f321acc64505860c040a290e086af19141618c4f22ea0c021aac003154e000c264889e86a70f3400143478a1641e20bdc17b1b4a37b2163c19302b6154c1ef4261999a173c62f425f846e0f32123c5ed032508f62a1856c843b17242e88ad083cf31640f39078841333342e68abe82ff06b40bf409b8136222a0ffc5cf0ba22a8a0f3c25102a638ba0f1c37b0779077e1ec84aa832b3554194416988d205a20c3c4c11b4d04de09b8e1d02763c7a09bc137026a38e20b4cc3b1cc9057e2e885c9158902fe05f813502523c5205fcf1f024a3ce204dc9170b92225a01ec4bd0b76152a01bcfb7068a4072001c003007a02fc001803709ea144c04d81e313dd026e01b8f7d0005015e79c82f51f4500f601e80571ada2b2202bc0031e6200da01ec0030fae00da001c03700ae19741628c33214a433c5448d6d0bb6032c65e91150aa6026c0af800302aa0f0c1ab835f0a3618cc01e8db3032a166c6d381870c12181c24d832f047a106c0b488ef03be1b2c48188f912da242a0efc8f309b624120b4c56306a637f201ec3570af9000e01b805715120b146b68cbd0136176c8678c33000606540ff82091b66077c0af85190e7a44540f384a10079057e0b484ef08ae0f6c0af420995aa07fe0ca8057006e0b142ed8c330989079e28c88ef0d3e3d420efc28f048d065602b82c50cba00dc54480899ada32f42a9821c8007015c01b82c51ada32f4544809b0e7a154c86785db222a0d1c85281e703be30cc32e8211048208dc10483750866087426284a101120e4c28e84e30a3205040ff81950d3a4174806906f00063a4a10ec45315a5082656a86470989026e14e803704be015e01b8a89006e026c02b40f386aa1d0449f4057806e015c079873d1592078c6a640f3806e015c07982091bf21afa07ac6210c3e0d82079c6bf00ae154c0aa843301e600dc1a880f5113e37347e740f580f635d2079c43306a20cf407980f51ce635d2079c037048234cc7e74057806e2a2414d80571b4e29642cd862305ca38146b1405780ae00dc079835b095608261ab8a8881e71d4c2f840bd9512154c7038aca80af0cf405e8005006e41fc02b40bd80ae00dc05e907f0c3a296205ec03715120f5c1ea85f10b3219041044057806e015c04dcda714b2188c2ed82e501e602f202bc057006e227c6b681e3013610341ba409b8c5e18b41b08a8880af015c01b8dcd0bb6188c1b64057806e2a241a8821d067a015c262809a813b2db45fb40578b6200dc54480570139036e0a0824101b502761a8809d0cb2196c1f14057806e2a2431180571a320d4410e833d013712841488d3080af015c01b8a8906a2087405e87530be20f6c28d4057806e2a241a8821d098a188c01b8a8906ba006c5fd40378136015c5b18261013600dc6ce82c50cba0b1c247851c858f026c01b8d9d04c20d6416380571b5600dc04d8d9d058a22221aacc911006323a130c05704c213cc35a809a84c30b1c02b809b006e3674130801b058a126427684570a3a05721a9c8511139098604d80371a7236743218260858f015c04d80371b3a006c16283d509310986867801d130e0b1432e88f706520ecc33040db84c20ec406d9053073e412a02bc09b006e433c16280571b4e166c0a48db3050f0acc12642619b32373c82783a1208d036e1d5839920b5027632186c280af015c04dc0db03c639b406d8d6d0c46296413082870be200dc69c83711cf6026c16381e3078a0d546c582b90c520cf424d84bb0292375c3308353013a0ae424d83530c5a18bc19e839307de0fec8bf43ef87de39ca143c03701b6026c6b681e30b322b545678149050e0a0a130c0371a72036c1b88e7b1ada18b41308aca86a72bec1228be911ae150c2e48cb502fa325c1a9437181b635b43118a5906e21afa1e2c4c31cd90dc601b8d3901b6078c1308dca86d3090c14440e99f7e0d1481040db806e036c07483218986369a074c037113e03a4564424597e6)) (q (ReplayFast.packedGroup 6 0x96c6b38b770e5e13fc21e84e711250d660ea8339069a0c5c03b85c30ba236e444d43518ba226aa1a6c6450ca6126c36485950b0a00441a685c30ba2034c4d189a710d226bc4d8836b0a8619642af907f0e86248c12a8d84869b00442e185d101a636e44d8433b8b92293219cc01105820c5c04d42dd85ba0c5c18888ae85bb21ec18989c483ab07341e6801103aa0c4c18b8dc4817302e414c884f1a9502e605c82fe85b318d431b8c72859f26bc0f289a8843329d45338a6b043229b2160c5c90ba226ca12fc5cf10e508e62e48882846f3f641148e5083ab164443481d5110d088e165833b085108765648ed506c107661678d6082c30f6427684e702c21884315862f018222ec17f4117898a4382062c0c50aae045a078c65b0416076406089890c8a18ac31786b08023004455380f1000607ee189841283b3082c56082fb053a15fa008caa700222d3c078caa701e21a6c001821d1c22069c0ec85c904be07ec1898b0e83f707ec11b863506d612b42e78313164206cc1118b47096a113a111c4510a92139c57f84ff1e41087655380f10d3600440018e11034e08742e48c550a86238c49088b7121e162438386350952002c04d81790eda0774484845107aa139c58688d483bb110411c40f18c8a2a9c008800301e2077432986511c22126c2c282c10446172411b8313167e10fc587838106d618d42a1845b0cb2173c59084f30d3211cc67582b90a12106c5a383d90699088e24d8223058308742e4854308b6238c3838921116e240431a843f0b9e23b42798699057a1ad446a41dd81e22a9c70881dc84731a6439782d90e2608b42af41dd8022000c0ee82230b9208dc11c825f86262d4211cc313161e2cfc10cc36b03c907ee1898b5e83bb087403a85c908b6238c383890f03ca2402078c645154e004400180f10ca612f40ee40f19c222a9c32c800303f603c410c82390626376211cc21900062a9c12f800300222a9c11c821905821724257831303662d1c59f8d89059b0ce469a42c18b9208de1898b668433000c0088aa70472146447782191b6a16242a18aa70022000c03a82c10b9222dc48086450702128c63382b905b2382c30c8fe5046e4182160c5c91211097e189876484730874111c3130b922d7a10ec5c9123907ee008800303bb31540ecc3131bb503c60088aa7000603c42e78b3d0626123a078c44b03f5038618280e106e603c423a40119ae200420bec5a31395004655380108223409c085c70d0e1e1da4399815e80ff0b2c2144011a1ae1724708807f000600441b58c45185a30e45878c4d0a8618ec24e855b0aba0814079c7330eda057a008c0110216384403f8363034231f463a8c23094603cc64887310a0a359c295897f1301042e0d0807f0b92097c1b58a9e80ff435c2e4807f1c22000c0858c39193e33445a8843f0c7642c42a1858901b5042e00181a100fe3844088810b0b5a126c0ec85430b1231345878c2d02fa312415c82bd05b62f9c54d85ee8217000c0d0807f00223844088810b03b105f621f8d7e8217150c2e181dd0c6a05f45878c2d087e1274085417d8a86079459f8caf02fa157c3a1825516ee10f464b81fb8a3a139a0bec1e5195e12a431a854305b205f434c83d5192d0796254863507021414239417d895218d42a1800b05ba0b6438d84630d32191c386843d192e32bc0be8bf50d0a1aec6c741dd8a8631345b38cb1087e18ec06d90b083b33114655861509521c3438787690e66057c67341cf89da3a5a0afc50519660362088d0d70b92000c10882eb0ba2057c29b8a9f043a38c425485430b1210fc31d810ba04e036e3898255045a036a040c12f069e100a03fc011034238441ac85c918fa170c646865900fe044416684bb1ba211540e7810b0c5e114c1608c8704720774040410b8222073c0858668839f154c380407f992232246118589081a31d407984a30a0a1bd439883bf1ace106c4c084050d2e0d4403f40f39912324431a82230ed2308c2068c750ad6387c06c85d501e6138c5f840db8abe0b640fd4011834215b4008836080e7107c63b4011886609842e485cf1836068462984a9102a204c35f8003091e0dd408f82eb08ce160435e85430b1218d4005871b0c8e315c08884bb08aa3d840088fe103ca036c039810b87d612aa008c1d9039e0b6434c8443088a00440854647895210fc28290e68b0319141058bff0b32153462b85810c6e14146d84615988a32ac8588c888b5b16146e840e789822b5201fc0e7098200fa2c8c1d71939161e2e188808a17000c71a400b8e7e1c3c22f84630c2a002a166c2cd0a1515f646e809e8aef28341b58a288adb172467a450f8c5241fa106c2c3189e0834560445d8c960b0c17181e121ca30ec627910d0a1d0de606f8f54840b1c3c368873f0abe25bc16d845d2341064600c82cd040a352a03fc3791cca01fa07ec08309f619d40c880bb01f9007e39e819304d2007a0f7c01d03dd158e2e88a7a8a9f17245ef45498b9217441ea8a788103020414445378b92174453c452387b21bfa1eac3d91bea2efc31586c685a3433c1ea82c51c1d072e16881ca8a17081467c44fd84a234ba271c32f1add0596315816489b717445364247852a091a130c5c904c1128624784a0899317442e78a6889432d642e58b1a81ef11bc29780f708d9072e2aa81ca88ab) (ReplayFast.packedGroup 6 0xdea062c3330a061a3c0ac861281730d8c2d34011855a058429a85228017002c77080108153170c52f40118c8a002c32886530d3635c400880db0b2a02e4054816f1d9e081424d836b08be1c3438c80cf06e60c441db8d35018905be322800b1ae21a6c32984bd0172075405440b9858602e487240a980161a6c00886450ca2036c2ca80a906e21614329849b1ae2033c1b0821904aa0dac2a183d708be077438689c10e3234d2054c6450ca612f46b880110151036e322800b0ca235c4008859d033e036c0b787d702e50816220843f166a0c5447d41d586220af20cfc00b0c8a1944008859d01b605bc3eb88e482df191432984bd1ae2083206dc00b002235c460540cf819e0c4418b88ac819f21e418989c28153100c4df407f8c8a01fc329400b8c8a194c00580a921ca191403fc14500fd03062f783410cd501fe161910d1b2d002e05486450022030406790c30ca6194486b849b0b0a002c03f80db02de0c44583416f86d60c4459b8b4d02231f8c1c0863b059d036e5248a2f138a28142a1863b087e1f8c1b580da80ff098c510400b8c8a033c329849b0152435c0ea90c3001601fc0888379087e0c445888b0b06de03cc2a185cf2342170c58082b9013e196483f89450362193c197833308522bc2088c07f0016033c3228653093602a486b81d521860c440888b4102de1974165819f1292124483f8c17166a31a458a419f8362170c2e7809f162a0f54214832f081905be59d863515ee0ccc2e185cf013e2c5432c907f129206c430d840d09fe0f64276816e82230dac3f187130e1e03cc5b083810c76085203fc00b019e02a4060835121ae067c32286530936430c1aa82d90a0a0c4459685cf162601fc35a897909da251c59382cd1acd01fe57a83330b86186c04f81b10cb241fc4a3400b8c8a033c32885850ca6126c05490d7218603040ea801100fe04444dd8a0f140228241b780f30a8608142ae800a8223075405480c1019e430c86b86450ca6126c328858500fe047c00882eb06d604444e089cf03ca2722088c36b00161bdc38d8747022228e452e843f070218ec6bc854320e60f04240856f0a0e109c888411186d6002c1eb80f31466150c0ee8a2d06d6002c07987330b86173c51a8a130cb241fc49583d907aa13b406a8d6713da10b427f8e9880ff004450e8a250b9e18ec5088011145614142e18a270cb241fc49481b10c360cbc03f89ea819f02a486b80c10022033c19d85c905b9033e08880cf06b21724222834d088608aa222c311167d110e08587e286f30c4458240cf82221724067435586222cca1a8c3111605067e1888b24822300441a8819f06aa17242bb8111146d0d5624e84a914010d46008835485bb0c445a8426386222ca2115c31116cd033e1888b3081830684054c0a903aa030406790e5079a07840f482c30c8a045c4c3845d01be098c18b85c311d641fc0418d5282e717242e18317123d02a600881d50182033c05483cd03c207a487282c30c8a170c5258173130e098c06f845c8153004406781d521ca0f340f081e9058603043228239130e02a436486530b2a126c22e849101be098c16e85870b9e08ac2e18a60845706cc06585c314822864115841b06f10b7643a8a2b144a287c51381b30c6a177c33940a983aa033c00880c1047219140544239a1ca0b0c0b9c645017102a632890e5079a07a40f089871f9e1674106817304721acc0d980a8819f0304008835105ba110c1888ec106a2030400882dd08860c5c1a886450182194c00882dd08860c4415e849b04aa0dac22286b51b7a25e427685e1019e12d445644459146170c2e7809f114e196428a907f115a20cc43044438c8a19442ca86530936004422189bb139209544df886b0b9e26f40d9836b088a1ad44df897909da033c25a89c2888b18d44dc85cf066626f430d85151989110e32286510b2a1614329849b00223b34201825506d6173c189887f10e6150c31a851503ba21e2201c31310e90d460088c0a857b0c5c454419f8b92298a060c0c121ca0b0c32281a70171031618b88b2818307543228351034e19442ca819f0cba0b2c88e80c10a1a03120cfc19f0022095416e86450ca21654329849b034e0c441db85e505790ede18b88aa857b0c5c45288b3114622b470f89e31a69067e008825505ba191432885950ca6126c0d383d7057a067c1db85e5065e24b420142bd8022069c32286510b2a09541eb82dd0ca6126c15e886b138226e40d98efe857b00440d386450ca216541eb86530936110c2f282bc88870c4c43b42bd862621fc437887901e6150c15e8e00881b305430d86350c6e2cea201cd2b0c350f5e31a86371465095612a837386220c5c45c436190e20c4c4dd435180220d441b08315082636e4247436182f236e45a74351817a36e4472425591fa221210cc87f062627220eac1d50432191412a865286731f8c167c2150e25095616186450a160f5a10cc25503aa0ce486190d700220b3c10c83111a05086618885d1043229ea167c3511dfa0d841b585d1059e26d21b0c5d1134d0ce6008833886b30c443af433986720b021a6c311161d0ce6188853684ab06840eac1d506720d3412a83170ba2225212ac1d506720d3436485950b0a0d6418b888d0c8a194c24d85c30ba201dc448889911360dac2a186590abe41fc3a1885f04aa))) (q (q (ReplayFast.packedGroup 6 0x19641498299051a013c00286ab07c500fe008800b1a8e0044325800b058601cc0d3865301020bf401f866108ba062c895407f851e0a1201fc0110c96002c1618301090a00fc001807f03da0ee2040c00b002201cc0d382930102198422e818b051a0a12040c00b000633b403fc3cd001501ce872800a8023002c11c807f21c9002e005801106b1002e0398011001603c2039c0fd00e60044079800b15fa0ab486181a1017202bc167819f05b210940708c7706c6020208bca5106222d5207ec01100160b3c57e82ad033e038425181a10172058418882bd14a1035e5fc873707460ebc82440738022002c0398afd0c8a430c0d090d70ca6067c156849b01720b3c07081610622035a039c011001601cc078d0d715f9038652b831116b5035e49780cd81aa0302057c0bd06221282039c00b00220b3c16c819f084a0ab4251864500e6158457e81a102a602e42828637093210fc4698c770a56170419787730d820d9439987350e62272c387827f0bea17dc336847f08fa02bc081839d0d460bec17f81f505720b2c0fc81bb037a08c413189f28173066c511407395fa0ab416c82cf0b3a1954260812502a5004655380110d3601cc00890d701c101ce0798011034e435c005807301fa020621d840480e703ec35c820d10ce06640398f1d01021664793843b0bfa3c92040c1991bca17741488f2880e717fc21d8f24807f192c0ec4011954e00fc6b88010807f00fc005811700e602e408b803f0102261400583bd1c22002c62084a306da172c2488c6118a2316c28083f2810300fc4c2800b007e0ef408b803f0102166456a849b01ad0206282800b007e033408b8081187a308424e81a48173045c01f800b017201ce6668ca7187e31946748c8300e6338205cc117007e002c0a9800b0172166456a849b130a002c1de80d78c6e002c28280cd093214ac19787350eaa192413f8e8317dd03361b68423183102e61de812513090126251815e807f00446b8801101e6002c02480b9199a329c61f803f1c2203c464140b9809203cc008800b007e384405c8c9b18e232a46148ca3095210940d284ff1516170465284e707b218ac25540b981e60124008803f1c22047c108800b05d602e45a58c37199e31ec664849f087e03344bc8c02819b0e042ee858d0c6e1a1c199876d0ede1b7413f829f04ea0e1c24081ab0ae102e607980490016004401f8e1101060fa40668c410456109466d8c850b1a17041c0833b19be33ac05c8cba819b002c31b8081161220043ff8c3d18421774615849d087e03040be876d019a035c16d81b68103141400580f3045610940d2808104463252040c4250a0a069424c8333180d01260058011023e0bac08b8e11010233346538c83187e2d644c88cd9045610fc06a872d0c760e04230841d084e1c3438b871904ba120402487628103002c04081539882333c4c98ca916b63214212872c8103054c0c881250101064638e8cca82a7064464d8c711672260c6148ca3095203542128531034a054c27f81cf151506460928b4b186e262c63d8cc901aa127c21f858d0bba0e0423087130e1a08fc1f386af151615040ef4125824a30842a880c0824b1414212822b034a31fc4c6872d16a9045e0d0801081e3338415e8cd88103170465240118016004404040e1801602060cc85cb04090046040835b01e613cc00880830cf63d32008c00b010213cc35a8e11041a002c3228653093608541ad8355087e1ae4230870d0ed237940cc89670a12077400881fb169d02061b08081022e13e428986be8103002c079836103aa085410e819909f6020c0408645041a14140788de501c230ac2ee83550eda1dcc21f870f11a61994230812511c103c6005820d03aa085410e864504161664078874b0c320772070c36109f60644070800b1bca002c10a81d5041a14140cc80f306c2020c0d2841b0e7611a420243618016075410a8867043a002c10a820d03aa14140cc852d0e621da46158e111bc9087625184a511c103ce079821d06b3002c6b88afc86ab23d41898b2a843b2a9c10e80f282d713b41ec816a86a318dc5b787710a8900c689a8030869b0e4c82e433b8a02110431d90e707021c6c13f84730db61cd41b183c885bb18d430d426391a61dcc70f415f9a6a095c0af4219878641d20cdc311165503ce079819b0016067e75e8a0681e7066c00582cf04c6067c0cd821901e50af6254825481e7191400582d92186194c86b849b055a0af42e981610622285c28a80f282c32d6c595825516a903ce52b89c714a2285c51e816114460dc41eb80f3070234d423980c10db609fc1b180d50e6a0f2449742558a0a095216cc81d16b10b3e5238b4a859b14140d242bd957229ca131c00b0336098a156cb39062228c2131c3b10b9a438a0dbc1b72341069629585f912cd066e0cf90d7154e08641048aa7153a2a9c005822b1c22069466c8ca719c2066c641825591a61be40afc77304fe1cd40af41a5801617345668aad158e0694559423791a61dca115c4a90ec108660d0819e83bb241c5a141138026006c08988f0833f002c0ee819e842b2ce418988fe841b32fc5ad420591d20c4c58d41dd80162a9c57e41d596960c4c486419f81360c4c53985cd16b105ce1d582210452132a0b7c237044a0884735416194ae140c51e40db8bba337a067c5530a22) (ReplayFast.packedGroup 6 0x46c1c983811ece16245a54099812e01dc0018099061a21ea04cc30f012f026409380d100060c5c04b417f93ca000c57641278ca2187404c80770b9e049c1e38c6a82fb002c18b89d682e31744547415780160c4c18b8aef0006279a093c00b06260c5c56e800313a903e6570800313b10346005831315cd026600580d1119a232404c88bd11a201dc46384b9118614146ee86510c82232c1c98e1481a3002c4648099117a234425c88c300ee231c28286510c82232c2c48350813331ac03bc09912a601dc04c8e6701a2254c46c88e906ea172407c88ec81bf172447f40d181a20fa404c8e6706ea037c07c85cf11c103e667186510c820e4c07c860d00f60ad403340f98ca218747bc40df813203e2068c0990ba6173c44b409999c60262067c5c9175d02667cd86571cce1944320849b0c4218cc18780cf0006002c06f831713b224944f089d713ce1a4c1c080d10e1a1c5c38c825d1af229dc0bf84ff0132276a06fc00b1c26274a067c00b061e3acc005831312862ba456f8ae107020344349870d0e2e1c6412e8d7902fe13fc04c8ae115de142457140918122000c45540bb8016049a027c00b1d3a21c2026c04f119d00be11b8bea804f22dc00588a1061a21ac52c861d20fa002c450830d10d6296445c86431b4e126c30e88af1b262c7c83f8860803f002c5d0400d8176033c078800d004e39d40178fbb0276007c07280df10da055c3374027819e003401781430cde05f443680e5003f003401780bb019e03c47fb801f1cea050c0268fbb0cde3d5c49281b113ba009c7708170804f3e5c34681b504fa405a00fc00d1a62033c05d80f1001a0b5c0178ff71f76009c77b86910d02081c00f866f0631009e14091011fba09b40dc802682cf172457d41578b7e0462067d119001a00bc06783411f52086c72040cf9fee086c73a40bb801a103c145804d801a34c200fc5bf07150036026833d219e007c00685bf03f9017e19580cf11c9007e026833d003e4294897814e803f0cf402690a50102433c020802f00be445409f8deb003e21f46dd8586803f013419e90a5219e010402f9115027e00bc0408deb10da221414e8167003e220c099865310fe187c2ef82471101007e86782c5065a02ec85280410cba17742ec887f110219046bd854d003e071c4cb8d4f02ad059e80782f51ee102061458080809b01342df806300ce004c01a811d029904ae4e4830713c10136017828f1bd60134693402f853204ac736812b051a00bc149816704de0a0c0cc4167805e03c40b382930e8906664cf83071341059e849820e805f0a340178229044a04ac7eb402f82ce424c017820e82cf39a41108e4f0257424c0e0412799860662091c49f067104860058b9f060e0c3459480031441043624b852918c502de3118d0a816b122c241857281630c1c4df40ad89e21a52055c5e71ac90296214829d02cd025e43e800b061e277a048c00b11860c3443b408f860e274a029c5050606272a027c307116d013686b880e8043090c32b401b9aee3562000c017003a197403181bf0042013407e80ad0cb6189430e86590cba005c00d801d078642ac6a88001016e04841cd910f011e181430082710256160c048856911ad01362f9865b0cb20a4c1078299051a02c42b08091000a02d414d806d07860f8c2cb812b0c160004218804d0a3606a40934021837e005c031865b0cb2197400d801d00420a641468091000a02d48558d5101e2088409080ab1a5a322c0274021802e018c0df865b0c4a187432c801b003a02b404b812b021a1c1402990ab1aa200042c180b7024215a41cc843b0246130c25b8119014a0084465410d802e018c05680970256196405a8217039e00140868295016216ac2fb8a5e839f04ac056865b0c4a187432c83c3215600042c1856912e9025e32e801b053a0a5c04880b121f20bc404b8291063a02d410b89d0837f06dc30e8751002e018c32c808f0b2a309c32e801700c6007410780ad037e073c6238337067a02420e7c65d037e19640fb8a0b141e177c19b8ce5053a02420dfcb6913d207dc5f241bd801606f418a8eba837b002c45e830910e106ee43884c113fd06de0d181b70376002c1838d408377172458441b7801606dc75541ab8986342c0d58656836f0c340d180030b92281a0d5c6410b39068e0058b8b03460c1c58741a380062834005830d1715067e005833c8337067c0cd8b04833f002c1838b808337002c0018a01061a2e020ccc8a1061a21aa0c8c00b15b5062e4e0830713b105f608f806682c33fcc10d8e6e82bf0e3c0df4125824a07ac2cd815f05161b8c6ab415f84ce32f205cc0b907360ed471e4125824a057c020828b219e355c2f6860a82bf0494020815f09ea144c8678d5682bf01048678d570cb2054e83f8434824b070c0f8800309bd044e286862d1be9042630b84fd0c1d03f619e800481e70b541c640a588b20292078cd3f13f5012e02589a9054e28da070c2930532103a05ccfc1075238ea057c65d067a00141e1809108420002053c4a701390206147840e80e70d7c1ef404b85562ad201fc2410511004600c801303e1002e008864b00160b0c001803f05ca0f340208d47034e194c032811316ba01cc18082fd015a07cc244848d053a0a3c14a8097024e042409580b5016243fc0d18569042e029c02540738cb6)) (q (ReplayFast.packedGroup 6 0x190419e81af072a0a4c1618071220e0aba063c27109220a5c14a82c3018e032403e8659165d0b0e14f8271000a01ac0348ebf1d863adc160c663057b1fec15cc3310563002c3f342af855e0a0c03482ad1e0a11ec75642af80d23be47788ea508f62094416850310450ab63318283108a140441d429f8922146a138c97904e21244002829f07c60a3c618429f800a124413883e31bfe30c46b784110b620fec15781ee84e30014034806f1a7601b477183271de6124413882b11dd20d0c768427180d201bc0368ee3052e146c7848f070cc609c2148c3070ef90a1642d83330ff10a0e41683330fdd09be2e788088107173c3f54005800a1d5c041806b00de0f442488283050a09bc406880b1012138428182590ee6170c3ad88110fb60b2c286426f8b8a173c424883d0a1a0b2c137428381060a0c142c8170b9e2132141c491000a1d5c1e8808304fa0a0c40485cf10610a0e035806f09c21cac13c806d0b421fac3f68d210fd109f6035806f00da20bc0df812112e61682138c271102d09d6035806f00da216c3fc88390d121682139c06b00da1a14139883b0b421fc2139c685217601ac037806d09c2134419287fa84e3172c42d4073a20e42b4321870b00e509be03587e1103633dc41840058312144c002866084db09b43eb8005079501c676d8f0f0ad23c0a002c06f00d2196c3ab800500e2347a002c65b0106099c14a83e30009099e3ab806f00da099a136c06f00da0f2c3ab917904cf33cc6d74261820a009a12fc7b304a318e419142498fb20c343d3407180e243e2123d11b0ead08fe11f87250e221f343e387cb088e2ddc3e8423f80d601bc2049077103108f642c85c3109908e603485650ace3c142d98d00846f21042e1883c8463002c3c6422d965a000c512410786fe041a114cdb9013d04161878313020908962a78bd282e305c45e94105820a002c4db811f012e166c6e1817e820b0844005811f0209088e205878a81fb197407e421f89e212c429c41c58aaa087a0b6c16d0389088631d863f13c108762e48b54842f25542e4894e842b08440dd420d967e082e2e48b38840f2df40eb40a78d06029c5f44205926206c4525420193ae0dac4ef41fd811e07ee18b830d119d07de15389a482fb05f446041e78b36266a0ecc30700162eea0dac307012d068e01380bb800602e204cc52105ae02642cd80ba81ab166c15a8b74817b12bc2568120817307c4052c0b9014a21f427d85130b0d02e612f887c814b221443e80b910ea386442e85cf0b8621cc2e8888110d21964052907d0a2a21bc43d80c510f102e6005887d017a21b4027887d034e430c43b887f110a0cd405c887b125a141425182dc817b172404740b984be02e41c080d4817318ec21884f30a7e14ec027849b097a13fc74a8874815302e40da408f80be07644e6405f801627940fb80a9011e27e416290cf14aa017c160408f83f6032c0768a290346023c52684a9015224cc0d8800b13ca29541b58463017a239438687170d0a09740f390eb148507ee18d808f149a02a40d1800b13ca0ba4172862f0c460b243528a29095202f452a836b058223940f4816b17aa290c12883470e5d02a605e84fb0a2602a20fbc30f110507d6162832883e7002c60041f18016349a0f6c14700cd077e0058e1283bb002c49b41d9801624e20e6c00b198506f60968cfa811f06ec441830f011d02a60548a548377435c0dcc4c31ae2203c0318f1b00260472047c00b13c9013e02781d70b9e27f427d85131d71013e027800b13a5013e027892703722814507808f0e422c7c183849b1cda26ea027c19b21ae013a0dcc1b910e235c44e981bb060e26ea0ddc1b910e2130c0478e6c8373047c02740d583ae170c2e78a0b1daa27f2047c1b7011e002c06a408f801627fc0d3819b011e1654504858503b21d3c0eb89bb039a274c15d81bb061621c40de82df019604740dc41bd8a861b4c367822d0fee157c2238363085e280a047c1d913761944322808e83770c2c0dd40d593a607644dd8927039a06f406a82bb05be09cc86190d71412066c21f820103ad07660eb8efd0016283c0eb804f03d207846c380010b9e07644fe83c713fd076649381d70b9e170c4fe8a0b0cb241f428a8a0514060b4406289e882130ccc08441d783b2075c58441d980162e1c001830d140d075e0058307170d0296162865d0cc2029420885ed076505660ac8dd30b41071e5a58765038307048618b4c838307045a58589160d07063b3800b038e07040ea81d70d6a0ad43068b4b0b9e170c58c809f07f230c20e0c1c7038204845a98ae5066a2c1c0eb8635037e0cf40ec89c5099a0ad42ea897b0eda1dbc36e870f053e2d2c2e785c320f21f8c11e836b1632027c1288b3703ea40dc2268abd108e09220ecc1f71b6e3fea0e0c1c7097207020e3c59b03a907065838b3707022b942b08393038222bc0c381c71389075e53885d1169507560e8800b13ba0c1c4e241d180160c341888ae4839f09841de41bf801606fa0e3cdb71d1506fe0e381bf13e1071e0018af9060e2dc20e0c11f013106fe1868b70837313040a641b59f8e3f0c1ce8e44835319042cc87f4804f22c42e480271b7d049e0e889b71342075c4ef4105862e349a068c3051e25026603b800b181a026403b8097115e430400586510c862cdc0828b4d160e) (ReplayFast.packedGroup 6 0x14041878f00e609e43ba8e1f0f2a0c4c86b8776810701c4002824701060f544fb880b0b9e20f2041c0930a2a020c3f9409380d601b42d08093000a091c4fb85c91079024e3708253000a091c03580690126026477087990382000c3d581830196439418687de813327dc42140938126210c18987851ae20c1c3f24093800a024c28a80958f36173c3c8409380d601a418984870622024c3c08121030e1eaa049c0050a2a02642618da703c61ea203fc79f0b861e6a039c00500d601b42d0878e80e3016403888110b9e2122038c5c50b86203202cc4ed000a091c330400789e2252c25f80ad1ad20164841853907ba34ea002c26d001601c4248807f00e616fc0058071000e001404980950f66174c4bc87da812b01f418387d480fb0cd403e409380d601bc42287df19de2092039c0070cba0f44039407f8fba0c1c3e7407d80d601bc27087231ac901ce24d800b00e21244003800500e601f425d897900fe024c3de85d31011024e035806f047e024c2e987bb10a61eda049c3070fb501fe035806f105e04843fe8853101501f63bd89790ba61dfa039c10500e3002c00382c505ca001c03990d1058a065407080030922001465e80ef080e01fc049807d036601c2049c65d00de01a40368ec71da209a4193835f05a501fe001806f00d201b4850807d00e206cc7638ed31d8a3b4475083270b663b2c76b82f90cc61f9a03ec0030fbe0c343d5407383ea001a038c77d061a1de2003c00b000e0014035806f00d203f419e80710ff61f6419a8f951de6062483f870880e3001c19e806b00de01a403887e706623e5477981890a2608f2038c007067a03f4035806f00d20ccc7ca8d491de5001e0058071000e13fc035806f00da01cc00182490b420c8c37086110c72096426984910fb901ce0058071000e13fc035806d00e61f1412887c280e7001400384ff00e2002c039806b00da0c1c18887d90f4a0c8c3198a590b9a1f92039c06b00da097c3da4071800a01c400384dd108a002c3fd87c100d60cf43f383310b9a216c0928f7503661e1c1838d330fa901c600384dd00d601b403887fb00160cf43f383311f0d01c600384dd00d601b4038800b067a1f6419a8f8680e301ac0368333033e3e1a00ed0c3035d001e036801d000e01cc15e807080e701b400e800700e6002c19e87d9066a4062039c00700da00741998071833e4062003c071035e0074002800700fe089c11b4007803a01c40d7800700d201b400590c3067a3b7c2dc8fad0a4e4052003c01d000e01f40394071803a001c039807d000e024c0388185003a01b4005833d1f5a3cac09a90d70efa0c1c18681a28127001c00e807300d201b403e819f1dbd01f619a800b06661f62039c06900da0254039819f05823b7a039c7fb00d201b4773829d05723b7a038c561003a001c002839500e2024c039882d012a01f468040958312099c330407d87022012039c06b00da141431a87030fdd01c62b08395003a01c40cf82c100da3eb404a90150a4e0322038c06900da34042b48ed905820a6476f401d800e0074002807d09de45e4330401d800e001403982970b6a00740388d5d052a01a477c8f0f1e160a142fd828b1dd901c600e8297052601a404a843b218606bc1f58070803b001c00e800522f2054a00ec5b51aba031c00e828b000a01fc14a8069021e149c0b28069050a3b2a0b2c5fb1d91043e0348eeb1dea198c14282a70f81031e0028073000d0076002800722f235240028093052e01a40638069000a024c00e82971dae0a5c21d8069218606bc1f582391e2218141a28eee818f3c342938ed680e745e46a4401d852e0a4c76e80951f56149c805400780e60a5c0028073052601ac03480c704d600740e481db09aa06bc1ca810f000e05940c9856907c23ac2003c29500d63e6400382830a0a08f20c9c29505160a4c03581650ad23e0c7bf8f810bf6198c305885a82cb0a540358f930cc608f2087cfa11f0a15a47ce40c780e601ac034806d0b6a031c75f8fa1019202547cf8d5d05423e442fd885b04ea1fe42778235064618dc41540c780e6031c145806b00d2025475a83451d5d031e03985b500d6031c1508f8f068a3dea064c005021d031e03985b5000a043c0638d5d10b609d428284ef046a20aa063c4230b9a1ee43e086fb0a061ef2039c06b00da1d247c580c7019205940398f8880ff01fc3df4073800a01cc087416587e20b1c0c984ef02c901ce035806d00e5043e3df85d110790326036806b1f1a032442288410cc617642ef8f87108606bc54b833c819301ac0368749000a0f840398f88818f01ac0368f8b0baa1d24002806b00da3dcc04985271f1202561f88434812701ac0368845037e1efc3818635035e430c03fc5cd108501ce2938f72800f1efc2e38840800b0014039806900de01b47718007052a3bca003c06f00e601a400280c71e1201fc24882711a76441c754829f1e0e001c04a8093055a198c23b87fb102e0cc408785cb0b8a0e12063c00500e601bc034806d052e3b8a03fc00500de01a40398d1f20fd01ce14f827109220014063807f00d201b468b829d1dbe41fc03680690e92441c7518ee51a2e42b40398d0108f60a0a03fc00500fe01a4002806d1dce0a7c77287491a2e09c42488edf055a41fc03940c7853e09c4248800500d20a5c06386430c8a)))) (q (q (q (ReplayFast.packedGroup 6 0xb2419985c3206a2f6c04280450cea05aa03cc9990016430c86b8079179a2ec45d1807f8946110a03cd0d71332002c03c822b174209545d74079933214542e78b8f17223d2c0f240718092002c18b88c90a2a37a2024c311004a0844005806900e207f403f90c300f2069c04183170092232a03cc06900e201fc2818211001601ec03c8d210882002c18b88c9117e170c5bb88cd0e1e1964399907f1ace218a041c317012101c6034807d004a002c4cc808317920484861800b178e18d45e290d7175a25dc0358070810701f44cc8069004a002c2818083174e12a42208d21172e2f441b58b770d5a1c3c1e187330ba2359c2958a8d1e8625a2041c06900fa430c28189990016435c0418baf1736170c254836b088234845d9845f17221964387907f0e66359c4af40838016128c2238049179a2e8c0858b7680fb0c44012800b020a07440138aed21862ba486b807d15c20124034407d80162b9c2e7851515b901ee005817c80f302f404140258b2617cc188807d011200940e783110126022403e807b097601e2049c0890622002c4cc8dc281130c5c0058f2e80fb17cc108849b00fa425404b40838952230203fc00b062e231a03ec00b00fe350c00584a30b9201f45d7407f801601fc25485b680ff002c6a14025a1ae009203cc5f30422002c2128079001a433c69e85c915f610ec81e407d8c861a92012c0250c821a940058d4300f7002c03c88e7001617245d78ba104c6030466a8b7280f3002c6e140258be60844005859d00f200941c9820f002a375421d806300f500962f982110b3a009433f912f042500962f9821100160adc21d8393045e01f4701802522e501f67448e91084a25da03cc00b09820c141c8843b20be1474086897680e70b5c10881d503760732038c49f1d2901b66e18aec80d7140c2848bac80d3002c18b806d061a2eec0348bb90986342c0358b8280d3002c1868071218601a41888ae300320c5c03680730c46190c5d582e5019603b40608b9c80e7002c5dd80190d4a2e745c190d706d607945d54071861a01be0058bc080d7187400585cf172601ac83e8bb880d7002c18b806d0c460c4457185db12c2190c5d580190a42128c03581b121423f32036c00b011101ae0058505061a2eaa034c00b061a2ef202cc00b192500760058a84803330d40058bc300320c345224019997600642e48cc6803300740018b490032061c553859b157a430c63c8bc3193233041b582bb1b01007600181051215006600c8a4512b2007200cc00300322d2200ec30d1785006600586ea800f02d42bc4005800e001400c800b0f650066002800700321ec4001830d0f450066003800500160c1c3d940058b9a016400e80190006001403481c70fa6088c2cd8da704f6435c24d87d515221f32034c00b0ba20c1c3f040598032000c2e68059004e1e145538290803b006400e80590b9a0c1c03487e506421df2034caa71ae21e1202cc0190006041200ec0190006098400184c31b4e17343e94019803217443d6401980160c342e887e0800f0164002806b00de01a4038801910761e84422800710421024220872b0d6e09740d6848703061e1c3ea80cb016e0b92003c0710032211400287a100b220ec035806f00d2069c416844709a21adc39581ad04ba1e1c0c180cb000d0066038805900d601bc039801d105e01b409080190d5242ec03c807c803301c400e805900e601b4090882f00d600640df833319e201f60d38824803301c400e807300d601a402c8181035a1e040c180cb00da04842608005107a170c2e788410032202a036c82f00d601bc034845b081209f4395825d090e060c66a81c6803b016400e883100b20014123907d04dd007600e807300d601bc034806d00fa173c28984f110361024220872b02b209743f98487030633543e8407d80d601a4036807f0e56097413c81830b42032c002824700d601a483e807d0fd6121c86787c880ff01ac037840900fb0014123851320fa13c4403401d80b201ac037801d0e9a096403e807f099e13fc2e185c50b82212c29d880c80ff01642e1883080fb01ac0378837081201e4267881f105213fc10f401d80de01b403e85c10b5e007442b407d800a091c42485cf20fa2042039c00500fe01f412c800b00e501f602c80050f2e01ac037840900f21e4c0d3879480e700143c680710f32016412386e10ee601cc4bd82650baa41f4163407180b2001403887a10f2e01f4118407180e2024c04187d481270164038806b00de102c35490bb09c21f3c183800b0fb9006606e8da9003205b40e2407180e20164002806b00de102c35490bb04e6138441882d10b8620da038c05900d601bc034883b081606c435486b7217609cc21e8441088e133c1628821105a13fc321800b09661a940ca849480b30164158805900e21f54001830d0f5d01c6183807081070c1c158407185620166041807100d601b4049840b0d521da434285a1012a016404c85cf10961fcc35a85eb035e18d4063862d059610ac2ea897b0b9e1f82063c265018d02663f5881504ca1ad42f581af0c6a026431680c78a1a10a426c832f0bd2056a04cc42b1bea175426b897b131e1f6a04ac06b00da020c049840b0d521a142d080710b96172440683d50fe5024e038800501260f5404a4093800a024c3c580030f12002c186878c8127) (ReplayFast.packedGroup 6 0x17a033c4f701a10136082804c807b002c5f0402d884a011a015c41b21f6002c01e90c31be2045c300860500c6019c00a8035005600b40568da9086900b620d90fb001600f48618df1022e180430286cd00ce018c00a80350056380c0388001008e17cc0698381005a128c24f89a7024210c402a80c6805b3f8c823902b1e0219e401640d394a226bc512836b093e3432038c03d0002019c86b80d28057380c24d81ed098212ec2618001041e011c038815f00560e04069402b808e401c8268f690cf20bd401540d3935217445184071808e034c867833d01e200dc0388a1d01de28c2038c38100e1034e2f981dd03aa057433181670a56034c0a087330e6a0fa428a859f0db609fc0838018822f002c20d81170002194432b86230936019c0a484c3008e44bc17381dd03aa057419780f102ce014c2ea813c82cf28e419a89d8827b1824145813c82cb0a3c304407193ea297452489e1066e01c20afc04f14ba014c524402b84023f04796802b1df500f60b2803d022f2af4033403d82ca057c03390c31be236dc897803d1c060a24301841b0cba1ca40a490cf022e145421a4117898200646eb800103ba075469581170daa013a08bc0470a021b5400081dd022e3dbc512415f82ca195a01ec1650016106c023806700c62af400b8657098600f40af41658c0a1b34701828882c3011c04e8421048a1c9c57d415d800205740ea415f800207740ea80f102bb01c40c540a98152011a0acc59b00f1055e260807882a7296403c4141947e0c1c4ce40c7818e408a09cc3350931020e2c4804681030204041413588960062092c15f008d048e72180188223071c70f8b14821f057400c4107888e29dc873810720e904365ad800314ad042e5958003144503f61b3804681df0dac05e40ed893e011a06dc6e90789035e20f804681ab166c44f40c9860e2322063cfdf04ee3bea062c141008d02f680d83451f6902de2768018816b0a8c1558aa8814b0004078407f836a009a037c0030002029202cc001061e068a017c4490a3e178a00ec58d008d006601785d1003a173c2e4801900b202dc0008019168e2c5c06a89c280b30004005830700b2276c06a8b92803b02dc00e8a6e805f002c05b88351685006605b8105008e01bc05b807f004e006459381870169006605b807f004e002c5718019038e00bc86b8b3480ff002c03f80b7060e0414462407f83b2002c00c806f000202f418390d713b6011c5d5818700fe07ca05ec30700162ee2037c0b700de02f45a3406f860e01ba05ec5c9168502de0638003017a031400580470032000c05b800113b6435c51685c30b9e00bc5208a151daa28ea05bc003016d031e4cc80c58016000c00089db061e029205ec001143d02de0008a3c816b00044e140af874e011a053c3af008d0266000808e812b0e8c02340938776011a048c3a9008d02161b58046810302042ef85d719c1020e66b8aa519b1020606d8cdc808f075c04080470b86020c04f40818016011c0eb85c3060e2e22023c1b7008e02042f684cc8103011c0eb808501022a745538a7c811319c403b40858006360a022c045038d020e0018046810317440eb407d820a347203dc59b02f101e600081f080e7000405c4037806e0cfc1a08fb080e3128c24c404f80e2000c0278b3a80e30004519404f80160c1c5d840478002013a002c005008d01a62f883ed0955012605a838c808b06dc6218f58807b00f47ad81e11b0d00f60f4868a804b020419e4001861a0002006c58b0b1e075a000c0250002002c006899916fe00f40db804512b62e3486190d703361454034804920fa2e1406080c50196433c5b440498016187431480af0ca6052417240458a1e176a01ec0010016081a012c00103bd003600083110321000600080250a4201cc0828215004d00060128001001a16f4724400d808a0034012807104220c5c024803d0016232485290cf00820b1474d89410b8614344664049804a00041e5404580e20844033400d801a0006108800b00010036038800b001a01140fd80490422009425e807b067a392483e807902ce0582022c21100e2009425e807b0936011416b869b010618dc00590c31dc202bc03487290cc241f472485090a66035c1be847300f30d9c7a54049804a01c4108800d097a025c326800b00f2430c2ba81fb0092000403e862f05c601041e58d24800303f40008be280fb00940228071001a002c34d80970c9a01e486181fb009215d42bd82d701060a3431882e100fa02141e9816907de14d40b940858796009203ec0690a3e14240b740498d36002c08d800b0dbe3cba006c00b067a0b5c012869b00e2020c10886530c421904024854b02720e0c00684a7014e232c1c0807d051a00da024c0250ca6188c16b869b00e2020c108800b009201ea038c211004a01c4261869b1c9501f6738821b1fe901e6005835c80e3130c8978e6c808b0094108800b008a055c468869b1a16130c4cc8bb70c462ea4024c49f001a0b92022c00b06222bba012c00b06220114577800b008a2f2c0ab88d113322ea4254802517be430c5ec8bd321ae0dac0888bb6808b0094005807d00e226640228bc90242430c5e38635178a435c1b58bad12ee048a022c07d00e2266402480250422002c03c8ba717a212a41b5807f176a12ec228800d219e0ba469e82e516f2)) (q (ReplayFast.packedGroup 6 0x12e00181b1126900c600089d913ba279c03889d70dae00c42f740498082000c00080250092000c000803b01722664012804100ae27644ee849d13ad0126025804913b9012e01280568093276431389e68077009401d4041804a1a6c01c80411a161904261800b000e0cf4000861d1332000c83e837500aa40d473780af072640c2020c00b0082010e003833c8083002c34d806f00820b9470680be808301bc34d8d8d0077100401cc003225e30ba012c0070016000c052400780060b14171912f000e00ec02840078092433c0128007058a19740058657007241f4030403b804a00ec003865d0096194441380f520fa0b1417190cf0082010c0008007000624b46c381c3081e0a740b2843a8097012c0124051804a00ec00380a90322012e1fa86b48093001c3774025800e009455e8007004a338c0248043000200ec02840258092001c00590cf0096017c01280610292195a012d0cf028a0092030c05f1332433c065803b000e0384031806500ce01847b380951ed5019e80480952009019686780cb000e038472f80611c65018e02f8999219e032c070806300ca05b472d80611c59019686780cb0076038472c80611c55018e02f8999219e032c01d80e10122024c8008f6500c30bd4015405f8086000401d800700a30b140058003032a3f3c05d892d1bbe062471f80911f89012e00380888093001c32e8f790869010e00090d101763f3c162800b032a00ec00380e11bbe010c379815d0282396471582f5012d010e16282e30086190c619865d0cf9010e00090d101763f3c162800b032a30cc003813f00ee131201dc0070dde0b1401d8641072500ee32e8dee807305140ca40339a1225e421940178b2a16fc1c94007802e001c867800b222a435c012d0cf0286203c88a4017858a0b8c3668017000e053a00bc00700023f3c09f80ba800f433c06582c505c6000432e800b0c9a0e240038025032a3f3c05d80170de5009625d8d0b098200aa00bc00b00023f3c05d8017027604a41a283411c4a009420040078002001c18780ba800f197416282e3219e19341c480e1097605240a280330072001c350809500760bd46f78f5c807737bc7fe40078016038432e82c505c6433c3268389029205146858033007212ec08f800700763d1c7d282f31fe600941a28fea8077000432e82f51e763d7428e84351ec60d2c0ce8415082e3a9a01cce2905ea395a019d0cf028a052425d864d0016038401982f505e600e40b48e371caa00941a28e528073193425d90cf02920514005865d058a038401982f5007200946f78fed068a3e9a01cc0070a8d00ce16280e10cba00cc0b480391bde151a01cc2c5001619740128def1e7a0d147a940338016388471182f11c4e00941a28e2480570004005800305ae279c07c89dd0182275a00bc64d00020b14070865d002e38840de802b02de38f41e780488057002c0708e37058a197400182d71c7e001c71e802b13c215a408b8e4701f2180425b843a8057002c001859513be172402f401782d204b40038f3c8027004c32b4015867a02746078c9b0b92327a009c01709ee266401580330b36194c3108013002a0ddc23581ef1ebe0542019d0950056194c310801508d613e427b81510066014401f402b807200ec0d380d109e2145c4cc81a109ee01840158433056e010c06b806320ca40bc083804a80c7140c22b402b80c2069c06884f10a2e26640d084f702660e4c0f580630056049c1838001138d00ae7f28fe9015e05ac728802b1fcd018e28180da80c313c44cc81d480872d5c15b8043016a07da021c02d0b9a40b40838aa08077068406884f909e213dc0d385d103fe2aac2e783ff154224ec2818107163d00e627b80d4806b00dc09e8d30802f13dc00b80d50072194c3108471034e19146c68065006900e623580170ca6188c172815909ee227a00bc03908d6345400b40398b76005200bc4f708ca004c0d381b308d60184098807b00f100560d3854b054a43d400b80390cae2b5400a803304820da201ccda70865005e2a590f508e20a940098017010e069c32986570c8a018c01c82891c3626646c680348073181421c4035827e01ca00bc013034e194c3208063002b0e4c06240138a5e13c400a801300ce005c0d3803908e200d41c6803a807314bc01c846b002a004c03380170086194a06dc50101d5010e0d386230c8a036c0a881190262009c0e68da702f100ee00b8043008200ec0628289086618140998124836713dc6ca90e1023106be0838498826b069c28e80190269060e08b86e6826b04d40c140ab81e202aa0d6c3c30d5a0062091c4ff0a06048a0d1c0190955045608b847c803b045c00e8046818706540618114833f02dc00c83fc8337271c18389de8327166c6ee419183123f147e580911c7d06260c4809502da39120c4ce3d01263f1a0c2c00f01221bf20c1c0d1021d0606083805282fb0c1c5b0400d803a003404741738a0a041c6b34047877e011a0b7c397008d05b61d0804682d70e7c0234169873a011a0b3c3a5008d057e1d6804682bb0e6c0234141876a011a09ec399008d045e1c08046820f128c02340f18952011a077c4c70a3d00661ec801881a713bc00c40d189d60062063c4e9003102b6228801880ff041403f402f8d4e00ba026c00b00990166183805880e3000418c405f8006) (ReplayFast.packedGroup 6 0x25426080dd00da02542608013030e002c4a681a30a7e01b4046800b012a061c4a684c101ce01f40d3851700d6419482c80af12ee3a3c083823b0482072c00a408d980a0252036c095000a007403284c1002601b429f81d480db001400e8065034e014c04a84c103ba041c24c83411f91014e000800b031500c601d8950803b025486b801d000200141838053139e0cd404a89c101da12640ea84c31a1619044e483930061014e00e8307000a014c3a9808d16b22d7c041806d167e03b4052406d812a014c002801d060e02345ac808500da18e419a87530c861a6c25d81c701e21b2c746904f09fe02b48428492811b00741838053000a01b431c83350b82027c046869b038e03c436581230941023600e8307000a0234076820a811b0254002801d060e01b419a87530b922ce424c81c709860272036c01d060e0004086800500a6007418382a880a7025400e830700020014028859b0cae079c190849b038e014c2b1810c80a70cd424c84db16710076000800b000a00744db805303ce29945734053800a002c036801d803a02340294031822e415a00ec7530062025402980050146130c076800b014e2f645e980850039029e076800b0b92026401c8bc4814700c4029809d81da11dc002839320ae045c04e403180a6002c04680cf00a6025400580050d362ffc47385f3001617042e48bc501322f3c07880310246038a046c001001633fa029c0010016014c046808f00a22762046c00b00a6023402881e7175e1744541408d8016025402990d71769014e076843f012a000400580a30ce202340298bdf179218dc060850505b614ac399870f2342409c2ac8bd080a70254338800b03ce37ec076800b0c0e17540298170811b02543388001000a023c0ee81d5011a014a051c0ed0b0a029c04790c313be028c4f040a78b0a03b42cd859917ae028c5e840a596b22d7c59f80a3810a045c8138d7d008d0196000800b00c902762e4809980162f341838b54812f00140d581d4812b001403c807b0125024601385c90121024e0038005004e02442e4804c8123002c0644089805a34a2022c04512ad021e00281dc807b001401e81c680fb004c0d383831bcd01c60839056808b00ec5ad804500760aa2022c03b04c213046d381dc8077011401d84bd1cfa01c403e809880e3069c106803b097a06a487081a70086084403e817f16be2d6408b80830a8601c45bd897a80e301c42be407d807601142e08ed5013d01ce08b859d20bd01c601d8ed5008900ee02281c7007601cc31b8505020e01f40d881730c361ccc398832f06661b6c3b489cb0baa01c42be808716b22bfc2e88d6f14f1021e018821c80fb061c130407380e6061c03dc59b00fd01ce0d3820c80df069c105403b834e00ec03781c7008a14140838173163e1ccc39a87310db609fc3b489cb0baa01c42be807302b60554149862d0c3e04d431b81830dda2ba2039c3c320ea0062038c5d5038e141420983e5043204d2037d0c3038e011403781730e621da44e582290bbe00044e4406f834e00ea022c1a700de01140388073162a173c59c4073838e01cc2ea89cb0ee6096c0b9407380e6071c021807d013e01ec0c085df163a173c5aa407d838e041c282807b0d9614ac19787311ade1da403e85cf15d501f60888af280f7035c00089bc80e713241ed4071808a06ec03c4045808a12f427880710ca6188407b4071808a0c842504045834e09842608da7008a10cc0e380710a0a041c28e906480e32c542e58b3e80df430c250401f803e002c001812100ae01bc2828107163e001456f406f82420c1c0b987310ed2272c2ea800113ae0d5c266806795022e82032c0b113ad017e5d18307045901566888b308007015c02a8003000200144df40558006002c02f4003803e002c00180550642130c3388ad50b0a018e1ab830716622cb459581170e2a150c60f40558006002c03e401f8002018c02a801e80c70154030c3070215017e183800113ad015e002800b1a1d0156002805500160d4c1838dda80ab002c0028c8100a3001432190d702a5007681387130466172400e802d199d012e28281148093074c6cf400f82f61bf40b4800e808718d431b804e8083001403c403b8002270201cc02d059900c601681a4805700ac049815f02da39e2015c02b1d0205bc744402b814e02548254025804a39fc747816f1d0d009601280a7012a4122012d05102d24162003c105000b002c0008003000a001c86b80b8800f001c19e8025023e00e409b91150801001602180048053002408e4005800a04741c58d6a800b000c000803b017200c401c8293081e00ac0128041029638e40728f390a3a0a3414d81011f7a3ebc7df81971eea028c20c80b3000a3edc014834f1f6900ae02a8003000201044cc80250072052c06580e5009600ac5178a4f024232840df843f08c20afc38687690d0a07e4084831f0b4a0812018c003000200ec05c8999004a01040188f450092015c01c814b01960394025802b19420bb402840578006000401d8055017100c60248003000200ec05c8999004a010416b803105ee0bbc0288055893600e40a740518082000c000803b0172266401280070072052c06580e5009628bc52781bf024210fc230870d0ed21a140fc8667063e04242d482048097000c02580510bde3c5a028c1b11251))) (q (q (ReplayFast.packedGroup 6 0x7425d80130206126c0028019003624446e0401b8c6e10fc28286c48033003425d800501820142004c5c9005a028a003c013000e069c08d40078026445400684c5002612346aa8e17000a001c01085c9018600d2003c18f09f6034c79a8003039e10cc28180248003000400684c300d5000600c8007000a00042cc83930011000600080330b9a023a004c01b0032082444f8ac9014e00340098009000a106c016819f00a2140428b802480370034009801b09820064014401b8026046c00cc00d097601aa003c00d000e069c25d8c6a8013051c08d40078032001c009800d013613040a3811d001200ac0534019802636841c64013801a009c25d801b0122004c00c801b007a011400680270976010c002801f038e0c1c6e3401f801a126c282801f0072045c2398d79010a095c5e8877317d5007e006849b003e33645e6802d0271007e006849b000a0214020802d0f3a023200dc01714b2188401e8019001a009c25d80130422126c002801f010a006c0e3802f01f20cd405585cf0b862c5404f80b7032606b4087402f8b36003424d8cfc80370034013803d003e021400b84bb0026011424d801b005e409c38985d104660c1c5438bc712ee079c041841b008d006e0068027007a007c0428019002e166c25d849b19fa173c00d83071721006e00f800d004e00f404280190976126c00b859b19fa170c3b58019003e003401384bb008a126c01e80170b36021467e804f0106174452c861f0c3a06b40b1829300362a0c15a907f1bea357c4af833d0eb9006e14982950035007e01e80450032003401384bb0086004c01d849b000a01345d78bcd178a2b9c08b8505019a11cc6bc896501fa095c5ca877312f2007c06c404d807a011400c800d004e12ec02180130936001418381c716aa2ce408b850517d6278c6bc403d801a009c25d80130076006400b8211024200f400a80610063001419a83070062106c0f38d06807b006401d80130242011400680270976001400b82110936320402f803900a9009e0028007004e005c01e864314b20c1c7dc403d801a004c262803b800a0034260801700f600342608092803300140828018800700f421980890005006601d8017001a0064029804d14b2190c1838bb680a732a425d8918809b01d425d85c9196100660068019098201644684019809a045c31d8013002e003424d805317a62ea404285cf0b92170c2398b9917be00645ee4053860e00ee02680170026003424d800516b62bbc31e8007004e130425d8b33168202142e781170b8617245918473013e2d9c00cc4ff0076006452c80b70c42043a026c045000a012e0be8bd8808b190487880168083139481340378f062d6201ac0fb067a2bec35c88671e3d008600680050976013200bc00d000a055c009800d09360014000807903aa019401a84bb010a014c813843f0e1a1c642e4808f2186021c02282210095004e00684c300ee004c2cd800d0986024a009c00d09860102006c00b001a001400980210b7e424c32b8017006e06e403c4037808a014c08b81d5020e1414050400d800a004c84980450b7e014c01b8393001a01ca022c001025500de00980050b7e014c0028079020e025a01ac001033500ce00581988043021c009c00b1b4e02942df8ad51b4e00141c98021006a34c401b80630026046c8a880bd00d211e40374013812a000c56a8393004200dc0228da7002610ec68586210c3e00cc23683ed0956017435a842080d3356c19f8f3680bb01a407485c9010100ce6d38ad50726008401b8d3102ce001403e401380c6017404a800315aa0e4c01080351b4e001400986530c46393405e816102ea00cc33b80ff02990246002806e80c7203c0108045023634c456a8393006e02bc09f80df08f2356c710402180420114002880f023604fc048404595aa369c002804d015a195c34d858500a2011403180b11a62090c40740b19b4e029605680950006029419e4045800a369c02680ad1a16187402240ad9b4e0254053c43b000502965b18436812b16fc04a40a3907e071a038c071038d0256005841b15aa369c00280950a7a14fc07780c6812b028c0e38071060e0252051c0a3013a00b40288117020e141428e834c814702341838bc7005a2f5a050c51d20b9027601e802d16ce0c1c5ef4095805a350a046c1c7005a2d7a03ec06300dd01c61838bc880c703b4031805680df01442e4806d975e0c1c59c405180a22ed2035c005020a026a033cbb7060e2d02028c307167d0116009866080771404284803c805f0c1c5d6401f848a021457d401d803e260200ac0151742170c2e78ba51a462e3a00ac01f12b9000e002801d002a0c1c0178057066a00ec0188003038d00ee017801d002a0c1c000800500a22cc42e4810a80632c943af8498805f0054183806d012a00140d380e7008a0cd401d804f006200bc0d781c680770054022809500da061c183800500ce071c050803b042d019e00a8045066a0014183809500da061c26081a700ce126481e8b3f053a17748344067834e041c0378b3e808b025403680e7098201f40d38015060e00140228b4116c200bc08b807100790056036801d012a002c00a8057030e089200ac00b003a005403685b7174e079c033401580da025400584c1030e004c00a862b08de14944a6401580da002c04a818701c6) (ReplayFast.packedGroup 4 0x412c08b80668023004c0068027028a12ec33b818d0002005c2cd8147098200146ea8375069219d43ac400f8002005c2cd8013001a009c25d8677028a051c26090c30006001400781771baa0dd41fb834903ce1d62007c185009100264b5830712ad001e00080170b36004c0068027097619dc0a28147098613048618003000a001c0e380110012093412582b50502016c423800f12c5002600080170b3600340098027028e12ec00280088023000400b8013001a009c25d8677028a06340088013001a009c00080170b36051c1434007810a000400b859b0026003401384bb028e430c081849b0036013c0418007050e004c0068027028a12ec33b818d0002005c008c2b30002005c2cd8013001a009c0a38005049e080c14d84cd0eb1001e00080170b36004c0068027097619dc2608145028e047c002800700130acc127829b023a133400840078b360844002824d04960ad402d8281108e01242e88022800712341c940018026003400280010006051c03f814703da090c045803e8007004c006800309861a6c08d40038002004c0068005000e12ec0a286770012063c27d80d30cbe3cd400181cf0d7e10cc28b8503004a04bc1c981130c8203ca004c0a7001a001c26080050012007401b8085003e0064038401f800a027200cc00d0982)) (q (ReplayFast.packedGroup 2 0x5c00680270986130425d80050006015c0908015060e00c459540038002005c52c86330b36003401384c30026051c25d90c30006040c24d8005000e01b404c843f022e120438d870f204e0d8c054834116ca215405140078002005c2cd8013001a009c25d90c30006001404280070096020c00780090022) (ReplayFast.packedGroup 0 0xb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29680 : (runProg 6 (evenMask 217) (s29680,get4 s29680 0) p29680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h80 h87 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s29680 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4491 u100 100) u114 114),Z7613,(R u1 Z5 1)⟩,⟨(R Z943 u23 23),(R Z5129 u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1974 u118 118),(R Z5565 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2910,Z6680,Z2910,Z2910⟩⟩,⟨⟨Z292,Z4764,Z292,Z292⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z2213,(R Z5775 u114 114),Z2213,Z2213⟩,⟨Z3355,Z6861,Z3355,Z3355⟩⟩,⟨⟨Z492,Z4873,Z492,Z492⟩,⟨(R Z1391 u92 92),(R Z5352 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2402,Z6012,Z2402,Z2402⟩,⟨Z3670,Z7018,Z3670,Z3670⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5018,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1773,(R Z5445 u100 100),Z1773,Z1773⟩,⟨Z2663,(R Z6340 u80 80),Z2663,Z2663⟩,⟨Z4023,Z7323,Z4023,Z4023⟩⟩⟩,⟨⟨⟨Z35,(R Z4587 u127 127),Z7704,Z35⟩,⟨(R u28 Z981 28),Z5150,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2042,(R (R Z5666 u100 100) u114 114),Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z6749 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4784,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨Z2246,(R Z5801 u127 127),Z2246,Z2246⟩,⟨Z3427,(R Z6902 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z4902 u127 127),Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),Z5370,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6092,Z2454,Z2454⟩,⟨Z3733,(R Z7074 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z719 7),Z5058,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z5467 u114 114),Z1824,Z1824⟩,⟨(R u54 Z2722 54),Z6440,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4119 u127 127),Z7396,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4659,Z7791,(R u65 Z69 65)⟩,⟨Z1012,Z5168,Z1012,Z1012⟩,⟨(R u57 Z2089 57),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z6789 u80 80),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5293,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2284 124),(R Z5831 u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3514,Z6930,Z3514,Z3514⟩⟩,⟨⟨(R u28 Z566 28),Z4933,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5389 u127 127),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3780,(R Z7199 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),Z5079,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1842,Z5485,Z1842,Z1842⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6512,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R Z4251 u127 127),(R Z7461 u80 80),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4735,Z7830,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u87 Z1053 87),(R Z5189 u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5738 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6817,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4843 u100 100) u114 114),Z473,Z473⟩,⟨Z1322,Z5318,Z1322,Z1322⟩,⟨Z2342,(R (R Z5861 u114 114) u127 127),Z2342,Z2342⟩,⟨Z3595,Z6975,Z3595,Z3595⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨Z1706,(R Z5411 u127 127),Z1706,Z1706⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3861,Z7268,Z3861,Z3861⟩⟩,⟨⟨Z895,Z5097,Z895,Z895⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5524 u100 100),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2837,Z6612,Z2837,Z2837⟩,⟨(R Z4347 u114 114),Z7542,(R Z4347 u114 114),(R Z4347 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4523,Z7625,(R u1 Z13 1)⟩,⟨(R u87 Z950 87),(R Z5133 u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u7 Z1984 7),(R Z5573 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6700,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4769,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5216 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2222,Z5780,Z2222,Z2222⟩,⟨Z3373,Z6867,Z3373,Z3373⟩⟩,⟨⟨Z515,Z4880,Z515,Z515⟩,⟨(R u28 Z1396 28),(R (R Z5357 u100 100) u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2413,Z6028,Z2413,Z2413⟩,⟨Z3691,Z7026,Z3691,Z3691⟩⟩,⟨⟨Z687,Z5032,Z687,Z687⟩,⟨Z1790,(R Z5450 u100 100),Z1790,Z1790⟩,⟨Z2669,Z6368,Z2669,Z2669⟩,⟨Z4051,Z7338,Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4607,Z7713,(R u1 Z39 1)⟩,⟨(R u28 Z987 28),Z5154,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2052,(R (R Z5674 u100 100) u114 114),Z2052,Z2052⟩,⟨(R u121 Z2960 121),Z6756,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4789,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,Z5265,Z1198,Z1198⟩,⟨Z2253,(R (R Z5806 u114 114) u127 127),Z2253,Z2253⟩,⟨Z3451,Z6911,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z552 28),Z4911,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1495 u94 94),Z5375,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2472,(R Z6112 u80 80),Z2472,Z2472⟩,⟨Z3739,(R Z7081 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z725 7),Z5064,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z5472 u127 127),Z1828,Z1828⟩,⟨Z2732,Z6460,Z2732,Z2732⟩,⟨Z4151,(R Z7419 u80 80),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4679 u114 114),Z7800,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z5173,Z1019,Z1019⟩,⟨(R u121 Z2112 121),(R Z5702 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6798,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4807 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5299 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z5838 u114 114),Z2310,Z2310⟩,⟨Z3522,(R Z6935 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z587,Z4943,Z587,Z587⟩,⟨(R u1 Z1663 1),(R Z5396 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6208,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3787,Z7220,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z856 65),Z5083,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5491,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6528,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4271,(R Z7479 u80 80),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4751,Z7845,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5197,Z1067,Z1067⟩,⟨Z2177,Z5744,Z2177,Z2177⟩,⟨(R (R Z3234 u61 61) u64 64),Z6835,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z480,(R Z4853 u114 114),Z480,Z480⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5322,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z5956,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3620,Z6986,Z3620,Z3620⟩⟩,⟨⟨Z635,Z4963,Z635,Z635⟩,⟨Z1724,(R Z5419 u100 100),Z1724,Z1724⟩,⟨Z2632,Z6280,Z2632,Z2632⟩,⟨Z3880,Z7277,Z3880,Z3880⟩⟩,⟨⟨Z907,(R Z5103 u100 100),Z907,Z907⟩,⟨Z1924,(R (R Z5531 u100 100) u127 127),Z1924,Z1924⟩,⟨(R Z2850 u23 23),Z6628,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨(R Z4375 u100 100),Z7561,(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4539,Z7630,(R u1 Z18 1)⟩,⟨Z970,Z5138,Z970,Z970⟩,⟨(R u7 Z1992 7),(R Z5580 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6713,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4774,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5223 u100 100),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2233,(R Z5787 u127 127),Z2233,Z2233⟩,⟨Z3385,Z6876,Z3385,Z3385⟩⟩,⟨⟨Z529,(R Z4888 u127 127),Z529,Z529⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5362 u100 100) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2425,(R Z6044 u80 80),Z2425,Z2425⟩,⟨Z3710,Z7036,Z3710,Z3710⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5044 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5455,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2682,Z6404,Z2682,Z2682⟩,⟨Z4079,Z7350,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4627 u114 114),Z7769,(R u1 Z43 1)⟩,⟨Z993,(R Z5159 u114 114),Z993,Z993⟩,⟨Z2070,(R Z5680 u100 100),Z2070,Z2070⟩,⟨(R (R u121 Z2964 121) u122 122),Z6761,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4793 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1212 87),Z5274,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2269,(R Z5815 u127 127),Z2269,Z2269⟩,⟨Z3458,Z6919,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z556 28),Z4917,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 Z1554 32),Z5379,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6136,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3758,(R Z7173 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R u32 Z774 32),Z5069,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1832,Z5476,Z1832,Z1832⟩,⟨Z2757,Z6476,Z2757,Z2757⟩,⟨Z4191,(R Z7437 u80 80),Z4191,Z4191⟩⟩⟩,⟨⟨⟨Z160,Z4695,Z7809,Z160⟩,⟨Z1023,(R Z5178 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z5711 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6803,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z453,(R Z4812 u127 127),Z453,Z453⟩,⟨(R u121 Z1279 121),Z5304,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5844,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z6940 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4947,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1692 65),Z5400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,Z7239,Z3823,Z3823⟩⟩,⟨⟨Z875,Z5088,Z875,Z875⟩,⟨Z1895,(R Z5496 u114 114),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6580,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4291 u114 114),(R Z7486 u80 80),(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨Z247,(R Z4756 u100 100),Z7852,Z247⟩,⟨Z1079,Z5201,Z1079,Z1079⟩,⟨(R Z2186 u122 122),(R Z5755 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3320,Z6849,Z3320,Z3320⟩⟩,⟨⟨Z484,Z4860,Z484,Z484⟩,⟨(R u28 Z1346 28),(R Z5328 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),Z5976,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z7002,Z3649,Z3649⟩⟩,⟨⟨(R Z650 u69 69),Z4971,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1743,Z5424,Z1743,Z1743⟩,⟨Z2638,(R Z6300 u80 80),Z2638,Z2638⟩,⟨Z3884,Z7289,Z3884,Z3884⟩⟩,⟨⟨(R Z915 u114 114),Z5108,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,Z5548,Z1954,Z1954⟩,⟨(R (R Z2872 u103 103) u127 127),Z6644,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z4391,Z7586,Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4555,Z7657,(R u65 Z31 65)⟩,⟨Z976,Z5144,Z976,Z976⟩,⟨(R u7 Z1997 7),(R (R Z5657 u100 100) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4779,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5231,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2241,(R Z5795 u127 127),Z2241,Z2241⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4893 u114 114) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R u28 Z1418 28) u60 60),Z5366,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6060,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3716,Z7061,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z5050 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z5463 u127 127),Z1820,Z1820⟩,⟨(R u124 Z2701 124),Z6424,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4095,Z7369,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4639,Z7777,(R u65 Z65 65)⟩,⟨Z1003,(R Z5164 u127 127),Z1003,Z1003⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5690 u100 100),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u57 Z3031 57),(R Z6784 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4798 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨Z2275,(R Z5824 u114 114),Z2275,Z2275⟩,⟨Z3500,Z6924,Z3500,Z3500⟩⟩,⟨⟨(R u28 Z562 28),(R Z4925 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1579 u23 23),(R Z5384 u114 114),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6168,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3763,(R Z7193 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),Z5074,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z5481,Z1836,Z1836⟩,⟨(R Z2767 u118 118),Z6492,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z4211,(R Z7456 u80 80),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z164,(R Z4719 u127 127),Z7824,Z164⟩,⟨(R Z1046 u23 23),Z5183,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2128 121),(R Z5724 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6811,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z461,(R Z4838 u100 100),Z461,Z461⟩,⟨(R u28 Z1290 28),(R Z5311 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2330,(R Z5854 u114 114),Z2330,Z2330⟩,⟨Z3585,Z6959,Z3585,Z3585⟩⟩,⟨⟨Z609,Z4952,Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5405 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2566 54),Z6244,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3835,Z7262,Z3835,Z3835⟩⟩,⟨⟨Z884,Z5093,Z884,Z884⟩,⟨Z1905,(R Z5502 u127 127),Z1905,Z1905⟩,⟨Z2827,Z6596,Z2827,Z2827⟩,⟨Z4315,Z7519,Z4315,Z4315⟩⟩⟩,⟨⟨⟨Z269,Z4760,Z269,Z269⟩,⟨(R u54 Z1089 54),Z5205,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2198,(R Z5767 u127 127),Z2198,Z2198⟩,⟨Z3328,Z6856,Z3328,Z3328⟩⟩,⟨⟨Z488,(R Z4867 u127 127),Z488,Z488⟩,⟨Z1358,Z5333,Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z5996,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3656,Z7006,Z3656,Z3656⟩⟩,⟨⟨Z654,(R Z4994 u100 100),Z654,Z654⟩,⟨(R (R Z1762 u100 100) u114 114),Z5428,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2647,(R Z6324 u80 80),Z2647,Z2647⟩,⟨Z3979,(R Z7300 u80 80),Z3979,Z3979⟩⟩,⟨⟨Z932,Z5112,Z932,Z932⟩,⟨Z1965,Z5559,Z1965,Z1965⟩,⟨Z2885,Z6660,Z2885,Z2885⟩,⟨Z4411,Z7602,Z4411,Z4411⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4495 u100 100),Z7615,(R u1 Z6 1)⟩,⟨(R u87 Z944 87),(R Z5130 u100 100),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z1975 u118 118),(R Z5566 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2914,Z6684,Z2914,Z2914⟩⟩,⟨⟨Z293,Z4765,Z293,Z293⟩,⟨(R (R Z1124 u94 94) u118 118),Z5213,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2217,(R Z5776 u114 114),Z2217,Z2217⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z4875 u127 127),Z493,Z493⟩,⟨(R Z1392 u92 92),(R Z5353 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2404,Z6016,Z2404,Z2404⟩,⟨Z3674,Z7019,Z3674,Z3674⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5023 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1779,(R Z5446 u100 100),Z1779,Z1779⟩,⟨Z2665,(R Z6348 u80 80),Z2665,Z2665⟩,⟨Z4031,Z7327,Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4591,Z7705,(R u1 Z36 1)⟩,⟨Z982,(R Z5151 u114 114),Z982,Z982⟩,⟨Z2044,(R Z5669 u100 100),Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z6751,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4785,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1193 32),Z5261,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2247,(R Z5802 u114 114),Z2247,Z2247⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩,⟨⟨Z548,Z4904,Z548,Z548⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5372 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2459,Z6100,Z2459,Z2459⟩,⟨Z3735,(R Z7075 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z720 7),(R Z5061 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R u54 Z2723 54),Z6444,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4123,(R Z7414 u80 80),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4663,Z7795,(R u65 Z70 65)⟩,⟨Z1015,Z5169,Z1015,Z1015⟩,⟨(R u57 Z2091 57),(R Z5698 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z6790 u80 80),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4804,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5294,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u124 Z2287 124),Z5832,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3517,Z6931,Z3517,Z3517⟩⟩,⟨⟨Z574,Z4937,Z574,Z574⟩,⟨(R u32 Z1614 32),(R Z5391 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,(R Z7200 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),Z5080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5487 u127 127),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6516,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4255,(R Z7466 u80 80),Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4736,Z7831,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1056,(R Z5191 u127 127),Z1056,Z1056⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5739 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3231,Z6831,Z3231,Z3231⟩⟩,⟨⟨Z476,(R Z4846 u100 100),Z476,Z476⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5319,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2344,Z5863,Z2344,Z2344⟩,⟨Z3596,Z6976,Z3596,Z3596⟩⟩,⟨⟨Z623,Z4959,Z623,Z623⟩,⟨Z1712,Z5412,Z1712,Z1712⟩,⟨Z2619,Z6268,Z2619,Z2619⟩,⟨Z3866,Z7269,Z3866,Z3866⟩⟩,⟨⟨Z901,Z5098,Z901,Z901⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5525 u100 100),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2839,Z6616,Z2839,Z2839⟩,⟨Z4351,Z7548,Z4351,Z4351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4527,Z7626,(R u1 Z15 1)⟩,⟨Z952,(R Z5134 u100 100),Z952,Z952⟩,⟨(R u7 Z1986 7),(R (R Z5576 u114 114) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6704,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4770,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5218,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2223,(R Z5782 u127 127),Z2223,Z2223⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨Z517,(R Z4882 u127 127),Z517,Z517⟩,⟨(R u28 Z1397 28),(R Z5358 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2415,Z6032,Z2415,Z2415⟩,⟨Z3696,Z7028,Z3696,Z3696⟩⟩,⟨⟨Z696,(R Z5036 u114 114),Z696,Z696⟩,⟨Z1791,(R Z5451 u100 100),Z1791,Z1791⟩,⟨Z2670,Z6376,Z2670,Z2670⟩,⟨Z4059,Z7340,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4611,Z7714,(R u1 Z40 1)⟩,⟨(R u28 Z988 28),(R Z5156 u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2053,(R Z5675 u100 100),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4790,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1200 32),(R Z5267 u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2255,Z5808,Z2255,Z2255⟩,⟨Z3452,Z6914,Z3452,Z3452⟩⟩,⟨⟨Z553,Z4912,Z553,Z553⟩,⟨(R Z1496 u94 94),(R Z5376 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6120,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3741,Z7109,Z3741,Z3741⟩⟩,⟨⟨Z762,Z5066,Z762,Z762⟩,⟨Z1829,Z5473,Z1829,Z1829⟩,⟨Z2735,Z6464,Z2735,Z2735⟩,⟨Z4163,(R Z7422 u80 80),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4683 u114 114),Z7801,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),Z5174,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2115 121),(R (R Z5704 u100 100) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z6799,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,Z4808,Z440,Z440⟩,⟨(R u121 Z1274 121),(R Z5300 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5839 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,(R Z6937 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4944,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u1 Z1666 1),(R Z5397 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2530,Z6212,Z2530,Z2530⟩,⟨Z3789,Z7223,Z3789,Z3789⟩⟩,⟨⟨Z859,Z5084,Z859,Z859⟩,⟨Z1888,(R Z5493 u127 127),Z1888,Z1888⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6532,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4275,(R Z7481 u80 80),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4752,Z7846,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u69 69),Z5198,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2180,Z5747,Z2180,Z2180⟩,⟨Z3317,Z6836,Z3317,Z3317⟩⟩,⟨⟨Z481,Z4855,Z481,Z481⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z5964,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3632,Z6987,Z3632,Z3632⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4965 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1726,Z5421,Z1726,Z1726⟩,⟨Z2634,Z6284,Z2634,Z2634⟩,⟨Z3881,Z7285,Z3881,Z3881⟩⟩,⟨⟨(R Z912 u114 114),Z5105,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1946 u46 46),Z5538,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2852,Z6632,Z2852,Z2852⟩,⟨Z4379,Z7580,Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4541,Z7631,(R u65 Z21 65)⟩,⟨(R u28 Z972 28),Z5139,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1993 7),Z5581,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6715,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4776,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5227,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2236,(R Z5790 u114 114),Z2236,Z2236⟩,⟨Z3386,Z6878,Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z4889 u114 114),Z535,Z535⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5363,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2426,Z6048,Z2426,Z2426⟩,⟨Z3712,(R Z7038 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5046 u114 114) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5456,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2685,Z6408,Z2685,Z2685⟩,⟨Z4083,Z7363,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4631,Z7771,(R u65 Z62 65)⟩,⟨Z997,Z5160,Z997,Z997⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5683 u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3018,Z6762,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4794,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1215 87),(R Z5279 u114 114),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u124 Z2271 124),(R Z5817 u114 114),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨Z557,Z4918,Z557,Z557⟩,⟨(R u32 Z1557 32),(R Z5381 u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2481,Z6144,Z2481,Z2481⟩,⟨Z3759,Z7179,Z3759,Z3759⟩⟩,⟨⟨(R u32 Z777 32),Z5070,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1833,Z5477,Z1833,Z1833⟩,⟨Z2761,Z6480,Z2761,Z2761⟩,⟨Z4195,(R Z7440 u80 80),Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z161,(R Z4707 u127 127),Z7810,Z161⟩,⟨Z1032,(R Z5179 u114 114),Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z5714,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6807,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z456,(R Z4814 u100 100),Z456,Z456⟩,⟨(R u121 Z1280 121),(R Z5306 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u61 61),(R Z5846 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,(R Z6943 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z599,Z4948,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5402 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3824,Z7241,Z3824,Z3824⟩⟩,⟨⟨Z877,(R Z5090 u100 100),Z877,Z877⟩,⟨Z1897,(R (R Z5498 u114 114) u127 127),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6584,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4303,Z7490,Z4303,Z4303⟩⟩⟩,⟨⟨⟨Z259,Z4757,Z259,Z259⟩,⟨(R u54 Z1080 54),(R Z5202 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2187 u122 122),Z5756,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩,⟨⟨Z485,Z4861,Z485,Z485⟩,⟨(R u28 Z1347 28),Z5329,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),Z5980,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,Z7003,Z3651,Z3651⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4975,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1756,(R Z5425 u114 114),Z1756,Z1756⟩,⟨Z2642,(R Z6304 u80 80),Z2642,Z2642⟩,⟨Z3885,(R Z7295 u80 80),Z3885,Z3885⟩⟩,⟨⟨(R Z916 u114 114),(R Z5109 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1957,(R Z5550 u127 127),Z1957,Z1957⟩,⟨Z2878,Z6648,Z2878,Z2878⟩,⟨(R Z4399 u114 114),Z7597,(R Z4399 u114 114),(R Z4399 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4567 u114 114),Z7697,(R u65 Z32 65)⟩,⟨(R u28 Z978 28),Z5145,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2030,(R Z5660 u100 100),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6733 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4780,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5234 u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2242,(R Z5796 u114 114),Z2242,Z2242⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4894,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1447,(R Z5367 u114 114),Z1447,Z1447⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6068,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3718,Z7066,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z713 7),(R Z5053 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u124 Z2710 124),Z6428,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨(R Z4099 u114 114),Z7375,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4647 u127 127),Z7780,(R u65 Z66 65)⟩,⟨Z1006,Z5165,Z1006,Z1006⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5692 u100 100) u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z3032 57),(R Z6785 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4799,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5288,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2278 124),(R (R Z5827 u114 114) u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z563 28),Z4926,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u87 Z1590 87),Z5385,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6172,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3764,(R Z7194 u80 80),Z3764,Z3764⟩⟩,⟨⟨(R u1 Z817 1),(R Z5076 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z5482 u114 114),Z1837,Z1837⟩,⟨(R Z2769 u118 118),Z6500,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4215,(R Z7457 u80 80),Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z166,(R Z4727 u127 127),Z7825,Z166⟩,⟨(R Z1047 u23 23),Z5184,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2136,(R Z5726 u114 114),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6813,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z469,(R Z4839 u100 100),Z469,Z469⟩,⟨(R u28 Z1291 28),(R Z5315 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2334,(R (R Z5856 u114 114) u127 127),Z2334,Z2334⟩,⟨Z3589,Z6968,Z3589,Z3589⟩⟩,⟨⟨Z615,(R Z4954 u100 100),Z615,Z615⟩,⟨(R u65 Z1701 65),(R (R Z5407 u114 114) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2572 54),Z6248,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3840,Z7263,Z3840,Z3840⟩⟩,⟨⟨Z885,Z5094,Z885,Z885⟩,⟨Z1914,Z5503,Z1914,Z1914⟩,⟨Z2828,Z6600,Z2828,Z2828⟩,⟨Z4327,Z7520,Z4327,Z4327⟩⟩⟩,⟨⟨⟨Z270,Z4761,Z270,Z270⟩,⟨Z1103,(R Z5207 u127 127),Z1103,Z1103⟩,⟨Z2207,(R Z5768 u114 114),Z2207,Z2207⟩,⟨Z3351,Z6858,Z3351,Z3351⟩⟩,⟨⟨Z489,Z4868,Z489,Z489⟩,⟨(R Z1388 u92 92),(R Z5334 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2394 126),Z6000,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,Z7009,Z3661,Z3661⟩⟩,⟨⟨Z657,(R (R Z4996 u100 100) u114 114),Z657,Z657⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5430 u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2649,(R Z6328 u80 80),Z2649,Z2649⟩,⟨Z3983,(R Z7302 u80 80),Z3983,Z3983⟩⟩,⟨⟨(R Z938 u23 23),(R Z5114 u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1968,Z5561,Z1968,Z1968⟩,⟨Z2888,Z6664,Z2888,Z2888⟩,⟨(R Z4419 u127 127),Z7603,(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4511 u100 100) u127 127),Z7616,(R u1 Z7 1)⟩,⟨Z945,(R Z5131 u100 100),Z945,Z945⟩,⟨(R Z1976 u118 118),(R Z5571 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2923,Z6688,Z2923,Z2923⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4767 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5214,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2219,(R (R Z5778 u114 114) u127 127),Z2219,Z2219⟩,⟨Z3359,Z6865,Z3359,Z3359⟩⟩,⟨⟨Z503,Z4876,Z503,Z503⟩,⟨Z1393,(R Z5354 u100 100),Z1393,Z1393⟩,⟨Z2407,Z6020,Z2407,Z2407⟩,⟨Z3675,Z7021,Z3675,Z3675⟩⟩,⟨⟨Z683,Z5026,Z683,Z683⟩,⟨Z1787,(R Z5447 u100 100),Z1787,Z1787⟩,⟨Z2666,Z6352,Z2666,Z2666⟩,⟨Z4039,Z7329,Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4595,Z7707,(R u1 Z37 1)⟩,⟨(R u28 Z984 28),Z5152,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2047,(R Z5672 u100 100),Z2047,Z2047⟩,⟨(R u121 Z2958 121),Z6753,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4787 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,(R Z5262 u114 114),Z1195,Z1195⟩,⟨Z2249,(R Z5803 u114 114),Z2249,Z2249⟩,⟨Z3443,Z6908,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z549 28),Z4906,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5373,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,Z6104,Z2461,Z2461⟩,⟨Z3737,(R Z7077 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),Z5062,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,Z5469,Z1826,Z1826⟩,⟨(R u54 Z2726 54),Z6448,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z4131,(R Z7415 u80 80),Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4671 u127 127),Z7798,(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R Z5171 u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2093 57),(R Z5699 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z6791 u80 80),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4805,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u100 100),(R Z5834 u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3519,(R Z6933 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z576,(R Z4940 u100 100),Z576,Z576⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5393,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,Z7218,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z845 65),Z5081,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z5488 u114 114),Z1873,Z1873⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6520,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4259,(R Z7469 u80 80),Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4743,Z7843,(R (R Z191 u67 67) u100 100)⟩,⟨Z1058,Z5193,Z1058,Z1058⟩,⟨Z2167,(R Z5740 u114 114),Z2167,Z2167⟩,⟨(R (R Z3232 u61 61) u64 64),Z6832,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4848 u100 100) u127 127),Z478,Z478⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5320,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2345,(R Z5865 u127 127),Z2345,Z2345⟩,⟨Z3610,Z6979,Z3610,Z3610⟩⟩,⟨⟨Z625,(R Z4960 u114 114),Z625,Z625⟩,⟨Z1714,(R Z5414 u127 127),Z1714,Z1714⟩,⟨Z2620,Z6272,Z2620,Z2620⟩,⟨Z3868,Z7273,Z3868,Z3868⟩⟩,⟨⟨Z902,Z5099,Z902,Z902⟩,⟨(R Z1922 u69 69),(R Z5527 u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2848 u23 23),Z6620,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z4359,Z7549,Z4359,Z4359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4531 u114 114),Z7627,(R u1 Z16 1)⟩,⟨(R u87 Z961 87),(R Z5135 u100 100),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1987 7),Z5577,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6708,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4772 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5219,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2224,Z5783,Z2224,Z2224⟩,⟨Z3382,Z6874,Z3382,Z3382⟩⟩,⟨⟨Z518,(R Z4883 u114 114),Z518,Z518⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5359 u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2417,Z6036,Z2417,Z2417⟩,⟨Z3707,Z7030,Z3707,Z3707⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5042 u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5453 u100 100) u127 127),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2672,Z6392,Z2672,Z2672⟩,⟨Z4063,Z7342,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4619 u127 127),Z7723,(R u1 Z41 1)⟩,⟨Z989,Z5157,Z989,Z989⟩,⟨Z2054,(R Z5677 u100 100),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,Z4791,Z387,Z387⟩,⟨(R Z1205 u23 23),(R Z5271 u114 114),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2257,(R Z5810 u127 127),Z2257,Z2257⟩,⟨Z3454,Z6916,Z3454,Z3454⟩⟩,⟨⟨(R u28 Z554 28),Z4914,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1498 u94 94),Z5377,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6124,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3754,Z7145,Z3754,Z3754⟩⟩,⟨⟨(R u32 Z770 32),(R Z5067 u114 114),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1830,Z5474,Z1830,Z1830⟩,⟨Z2738,Z6468,Z2738,Z2738⟩,⟨(R Z4167 u114 114),(R Z7425 u80 80),(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4691 u114 114) u127 127),Z7802,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),Z5175,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2117 121),(R (R Z5706 u100 100) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3105 124),Z6801,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z450,Z4809,Z450,Z450⟩,⟨(R u121 Z1276 121),(R (R Z5302 u114 114) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5840 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R Z6938 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4945,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z5398,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6216,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3808,Z7224,Z3808,Z3808⟩⟩,⟨⟨Z864,Z5085,Z864,Z864⟩,⟨Z1893,(R Z5494 u114 114),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6572,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4279,(R Z7483 u80 80),Z4279,Z4279⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4753,Z7849,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5199,Z1076,Z1076⟩,⟨(R Z2183 u122 122),(R Z5751 u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3318,Z6837,Z3318,Z3318⟩⟩,⟨⟨Z482,Z4856,Z482,Z482⟩,⟨(R u28 Z1343 28),Z5324,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u126 Z2382 126),Z5968,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,Z6989,Z3642,Z3642⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4967 u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1729,Z5422,Z1729,Z1729⟩,⟨Z2635,Z6288,Z2635,Z2635⟩,⟨Z3882,Z7287,Z3882,Z3882⟩⟩,⟨⟨(R Z913 u114 114),Z5106,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1951,Z5539,Z1951,Z1951⟩,⟨(R u87 Z2855 87),Z6636,(R u87 Z2855 87),(R u87 Z2855 87)⟩,⟨Z4383,Z7581,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4543,Z7655,(R u65 Z22 65)⟩,⟨Z973,Z5140,Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z5583 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6716 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4777,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5229 u114 114),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2238,Z5791,Z2238,Z2238⟩,⟨Z3388,Z6879,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4890 u114 114),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1408 28),Z5364,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2427,Z6052,Z2427,Z2427⟩,⟨Z3713,Z7044,Z3713,Z3713⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5047,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5458 u114 114),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u124 Z2697 124),Z6416,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z4087,Z7364,Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4633,Z7772,(R u65 Z63 65)⟩,⟨Z999,Z5161,Z999,Z999⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5686 u100 100) u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z3029 57),(R Z6764 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4795,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1221,Z5282,Z1221,Z1221⟩,⟨Z2272,Z5818,Z2272,Z2272⟩,⟨Z3495,Z6921,Z3495,Z3495⟩⟩,⟨⟨(R u28 Z558 28),(R Z4920 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 Z1560 32),Z5382,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2485,Z6148,Z2485,Z2485⟩,⟨Z3760,(R Z7189 u80 80),Z3760,Z3760⟩⟩,⟨⟨Z780,(R Z5072 u127 127),Z780,Z780⟩,⟨Z1834,Z5478,Z1834,Z1834⟩,⟨Z2764,Z6484,Z2764,Z2764⟩,⟨Z4199,(R Z7453 u80 80),Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z162,Z4709,Z7813,Z162⟩,⟨Z1041,(R Z5180 u114 114),Z1041,Z1041⟩,⟨(R u121 Z2125 121),(R Z5719 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6809,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z459,Z4823,Z459,Z459⟩,⟨Z1282,Z5307,Z1282,Z1282⟩,⟨Z2325,(R Z5851 u127 127),Z2325,Z2325⟩,⟨Z3570,(R Z6944 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z602,Z4949,Z602,Z602⟩,⟨(R u65 Z1695 65),(R Z5403 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z6236 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3830,Z7258,Z3830,Z3830⟩⟩,⟨⟨Z879,Z5091,Z879,Z879⟩,⟨Z1902,Z5499,Z1902,Z1902⟩,⟨Z2825,Z6588,Z2825,Z2825⟩,⟨(R Z4311 u127 127),Z7499,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨Z267,Z4758,Z267,Z267⟩,⟨Z1082,Z5203,Z1082,Z1082⟩,⟨(R Z2188 u122 122),Z5758,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3323,Z6852,Z3323,Z3323⟩⟩,⟨⟨Z486,(R Z4862 u114 114),Z486,Z486⟩,⟨(R u28 Z1349 28),Z5330,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),Z5984,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3652,Z7004,Z3652,Z3652⟩⟩,⟨⟨Z652,Z4976,Z652,Z652⟩,⟨(R (R Z1759 u100 100) u114 114),Z5426,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2643,(R Z6308 u80 80),Z2643,Z2643⟩,⟨Z3886,(R Z7298 u80 80),Z3886,Z3886⟩⟩,⟨⟨Z917,Z5110,Z917,Z917⟩,⟨Z1961,Z5556,Z1961,Z1961⟩,⟨(R u54 Z2879 54),Z6652,(R u54 Z2879 54),(R u54 Z2879 54)⟩,⟨Z4403,Z7598,Z4403,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4571,Z7698,(R u65 Z33 65)⟩,⟨(R u28 Z979 28),Z5148,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2035,(R Z5663 u100 100),Z2035,Z2035⟩,⟨(R u121 Z2954 121),Z6739,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4781,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5252 u100 100) u114 114),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2243,Z5797,Z2243,Z2243⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4895,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1461,Z5368,Z1461,Z1461⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6076,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3719,(R Z7071 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z714 7),(R Z5055 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z5465,Z1822,Z1822⟩,⟨(R (R Z2715 u100 100) u114 114),Z6432,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4103,Z7380,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4651 u114 114),Z7787,(R u65 Z67 65)⟩,⟨Z1008,(R Z5166 u114 114),Z1008,Z1008⟩,⟨Z2083,(R (R Z5693 u100 100) u114 114),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6786 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4801 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5291 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2280 124),Z5828,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩,⟨⟨Z564,(R Z4931 u114 114),Z564,Z564⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5386,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6176 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3773,(R Z7195 u80 80),Z3773,Z3773⟩⟩,⟨⟨(R u1 Z821 1),Z5077,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1838,Z5483,Z1838,Z1838⟩,⟨(R Z2770 u118 118),Z6504,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4223,(R Z7458 u80 80),Z4223,Z4223⟩⟩⟩,⟨⟨⟨Z181,Z4733,Z7827,Z181⟩,⟨(R Z1049 u23 23),(R Z5186 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2145,(R Z5732 u114 114),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6814,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z470,(R Z4840 u100 100),Z470,Z470⟩,⟨(R u28 Z1302 28),Z5316,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2336,(R Z5857 u114 114),Z2336,Z2336⟩,⟨Z3591,Z6970,Z3591,Z3591⟩⟩,⟨⟨Z618,Z4956,Z618,Z618⟩,⟨(R u65 Z1703 65),Z5408,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2579 54),Z6252,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3841,Z7265,Z3841,Z3841⟩⟩,⟨⟨Z891,Z5095,Z891,Z891⟩,⟨(R Z1918 u103 103),(R Z5505 u127 127),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨Z2830,Z6604,Z2830,Z2830⟩,⟨Z4339,Z7535,Z4339,Z4339⟩⟩⟩,⟨⟨⟨Z271,(R Z4762 u114 114),Z271,Z271⟩,⟨Z1105,(R Z5210 u100 100),Z1105,Z1105⟩,⟨Z2210,Z5771,Z2210,Z2210⟩,⟨Z3352,Z6859,Z3352,Z3352⟩⟩,⟨⟨Z490,Z4869,Z490,Z490⟩,⟨(R Z1389 u92 92),Z5336,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2396,Z6004,Z2396,Z2396⟩,⟨Z3663,Z7012,Z3663,Z3663⟩⟩,⟨⟨Z663,Z5013,Z663,Z663⟩,⟨Z1765,(R Z5443 u100 100),Z1765,Z1765⟩,⟨Z2660,(R Z6332 u80 80),Z2660,Z2660⟩,⟨Z3991,(R Z7305 u80 80),Z3991,Z3991⟩⟩,⟨⟨(R Z940 u23 23),(R Z5127 u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1971 u118 118),Z5562,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2890 54),Z6668,(R u54 Z2890 54),(R u54 Z2890 54)⟩,⟨(R Z4487 u100 100),Z7605,(R Z4487 u100 100),(R Z4487 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4515,Z7617,(R u1 Z12 1)⟩,⟨(R u87 Z948 87),(R (R Z5132 u100 100) u114 114),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u7 Z1981 7),(R Z5572 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6696,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4768,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5215,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2220,Z5779,Z2220,Z2220⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩,⟨⟨Z514,(R Z4877 u114 114),Z514,Z514⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5356 u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2408,Z6024,Z2408,Z2408⟩,⟨Z3689,Z7024,Z3689,Z3689⟩⟩,⟨⟨Z685,Z5031,Z685,Z685⟩,⟨Z1788,(R (R Z5448 u100 100) u114 114),Z1788,Z1788⟩,⟨Z2667,Z6356,Z2667,Z2667⟩,⟨(R Z4047 u127 127),Z7334,(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4603,Z7708,(R u1 Z38 1)⟩,⟨(R u28 Z985 28),Z5153,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2048,(R Z5673 u100 100),Z2048,Z2048⟩,⟨(R u121 Z2959 121),Z6755,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4788,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1197 32),Z5264,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2251,(R Z5804 u114 114),Z2251,Z2251⟩,⟨Z3445,Z6909,Z3445,Z3445⟩⟩,⟨⟨Z551,(R Z4909 u100 100),Z551,Z551⟩,⟨Z1487,Z5374,Z1487,Z1487⟩,⟨Z2463,Z6108,Z2463,Z2463⟩,⟨Z3738,(R Z7080 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z723 7),Z5063,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5470,Z1827,Z1827⟩,⟨(R u54 Z2729 54),Z6452,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4135,(R Z7416 u80 80),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4675 u114 114),Z7799,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5172 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2095 57),(R (R Z5701 u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),(R Z6792 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4806,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5298 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z5836 u127 127),Z2295,Z2295⟩,⟨Z3521,(R Z6934 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z581,Z4942,Z581,Z581⟩,⟨Z1659,Z5394,Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z6200,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3786,Z7219,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z847 65),(R Z5082 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5489,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6524,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4267 u100 100),(R Z7472 u80 80),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z4745 u114 114),Z7844,(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u87 Z1064 87),(R Z5196 u100 100),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2175,Z5743,Z2175,Z2175⟩,⟨(R (R Z3233 u61 61) u64 64),Z6834,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z479,Z4849,Z479,Z479⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5321 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2346,(R Z5867 u127 127),Z2346,Z2346⟩,⟨Z3613,Z6981,Z3613,Z3613⟩⟩,⟨⟨Z631,Z4962,Z631,Z631⟩,⟨Z1723,(R Z5416 u127 127),Z1723,Z1723⟩,⟨Z2623,Z6276,Z2623,Z2623⟩,⟨Z3875,Z7276,Z3875,Z3875⟩⟩,⟨⟨Z904,(R Z5101 u127 127),Z904,Z904⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5529 u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R Z2849 u23 23),Z6624,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨(R Z4367 u127 127),Z7558,(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4535,Z7629,(R u1 Z17 1)⟩,⟨(R Z967 u67 67),(R (R Z5137 u100 100) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1990 7),Z5578,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6712,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4773,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5221 u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2232,(R Z5785 u127 127),Z2232,Z2232⟩,⟨Z3384,Z6875,Z3384,Z3384⟩⟩,⟨⟨Z519,Z4886,Z519,Z519⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5360 u100 100),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2423,Z6040,Z2423,Z2423⟩,⟨Z3708,Z7035,Z3708,Z3708⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5043 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5454,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2676,Z6400,Z2676,Z2676⟩,⟨Z4067,Z7348,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4623,Z7724,(R u1 Z42 1)⟩,⟨(R u28 Z990 28),Z5158,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2055,(R (R Z5679 u100 100) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z6760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4792,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1209 87),Z5273,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2260,Z5811,Z2260,Z2260⟩,⟨Z3456,(R Z6917 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z555,(R Z4915 u114 114),Z555,Z555⟩,⟨Z1553,Z5378,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z6128,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3756,Z7150,Z3756,Z3756⟩⟩,⟨⟨Z771,Z5068,Z771,Z771⟩,⟨Z1831,(R Z5475 u114 114),Z1831,Z1831⟩,⟨(R Z2745 u61 61),Z6472,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4187 u127 127),(R Z7435 u80 80),(R Z4187 u127 127),(R Z4187 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z4693,Z7808,Z141⟩,⟨(R Z1022 u92 92),(R Z5177 u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2119 121),Z5708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6802,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z452,Z4810,Z452,Z452⟩,⟨(R u121 Z1277 121),Z5303,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5842 u114 114) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,(R Z6939 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4946 u114 114),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),Z5399,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3821,Z7225,Z3821,Z3821⟩⟩,⟨⟨Z873,(R Z5087 u127 127),Z873,Z873⟩,⟨Z1894,(R Z5495 u114 114),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6576,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4283,(R Z7484 u80 80),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4754,Z7850,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5200,Z1077,Z1077⟩,⟨(R Z2185 u122 122),Z5754,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩,⟨⟨Z483,Z4859,Z483,Z483⟩,⟨(R u28 Z1344 28),(R Z5326 u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 Z2384 126),(R Z5972 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3645,Z6991,Z3645,Z3645⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4968,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1735,Z5423,Z1735,Z1735⟩,⟨Z2637,Z6292,Z2637,Z2637⟩,⟨Z3883,Z7288,Z3883,Z3883⟩⟩,⟨⟨(R Z914 u114 114),Z5107,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1952,(R Z5545 u114 114),Z1952,Z1952⟩,⟨(R u87 Z2858 87),Z6640,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z4387,Z7584,Z4387,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4551 u127 127),Z7656,(R u65 Z23 65)⟩,⟨(R u28 Z975 28),(R Z5142 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1996 7),(R Z5585 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6731,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4778 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5230,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2239,Z5793,Z2239,Z2239⟩,⟨Z3390,(R Z6886 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4891 u114 114),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5365,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6056,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3715,Z7060,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z5048,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z5461,Z1819,Z1819⟩,⟨Z2699,Z6420,Z2699,Z2699⟩,⟨Z4091,Z7366,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4635,Z7774,(R u65 Z64 65)⟩,⟨Z1000,Z5162,Z1000,Z1000⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5687 u100 100) u114 114),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z3030 57),(R Z6780 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4796,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5286 u114 114),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u124 Z2274 124),Z5820,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z560 28),Z4923,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1566,Z5383,Z1566,Z1566⟩,⟨Z2491,Z6160,Z2491,Z2491⟩,⟨Z3762,(R Z7191 u80 80),Z3762,Z3762⟩⟩,⟨⟨Z811,Z5073,Z811,Z811⟩,⟨Z1835,(R Z5480 u127 127),Z1835,Z1835⟩,⟨(R Z2766 u118 118),Z6488,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R Z4207 u100 100),(R Z7454 u80 80),(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨Z163,Z4711,Z7823,Z163⟩,⟨(R Z1044 u23 23),(R (R Z5182 u114 114) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2126 121),Z5722,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6810,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z460,(R Z4825 u127 127),Z460,Z460⟩,⟨Z1288,(R Z5309 u127 127),Z1288,Z1288⟩,⟨Z2326,(R Z5853 u114 114),Z2326,Z2326⟩,⟨Z3581,(R Z6945 u80 80),Z3581,Z3581⟩⟩,⟨⟨Z606,(R Z4951 u127 127),Z606,Z606⟩,⟨(R u65 Z1698 65),(R Z5404 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u114 114),Z6240,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3833,Z7261,Z3833,Z3833⟩⟩,⟨⟨Z882,Z5092,Z882,Z882⟩,⟨Z1903,Z5500,Z1903,Z1903⟩,⟨Z2826,Z6592,Z2826,Z2826⟩,⟨Z4313,Z7518,Z4313,Z4313⟩⟩⟩,⟨⟨⟨Z268,Z4759,Z268,Z268⟩,⟨Z1088,Z5204,Z1088,Z1088⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨Z3326,Z6854,Z3326,Z3326⟩⟩,⟨⟨Z487,Z4865,Z487,Z487⟩,⟨(R u28 Z1351 28),Z5331,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3653,Z7005,Z3653,Z3653⟩⟩,⟨⟨Z653,(R Z4978 u127 127),Z653,Z653⟩,⟨(R (R Z1761 u100 100) u114 114),Z5427,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2645,(R Z6316 u80 80),Z2645,Z2645⟩,⟨Z3975,(R Z7299 u80 80),Z3975,Z3975⟩⟩,⟨⟨Z926,Z5111,Z926,Z926⟩,⟨Z1963,(R Z5558 u127 127),Z1963,Z1963⟩,⟨(R u54 Z2882 54),Z6656,(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨Z4405,Z7601,Z4405,Z4405⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4575,Z7701,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z980,Z5149,Z980,Z980⟩,⟨Z2041,(R Z5665 u100 100),Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6744,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4783 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1177 87),(R Z5255 u100 100),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2244,Z5799,Z2244,Z2244⟩,⟨Z3425,Z6899,Z3425,Z3425⟩⟩,⟨⟨Z546,Z4898,Z546,Z546⟩,⟨(R (R Z1469 u30 30) u61 61),Z5369,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6080,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3722,(R Z7073 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z716 7),Z5057,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z5466,Z1823,Z1823⟩,⟨Z2719,Z6436,Z2719,Z2719⟩,⟨Z4107,Z7389,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4655,Z7788,(R u65 Z68 65)⟩,⟨Z1009,Z5167,Z1009,Z1009⟩,⟨(R u57 Z2086 57),(R (R Z5695 u100 100) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z6788 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4802,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5292 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2281,Z5829,Z2281,Z2281⟩,⟨Z3505,Z6929,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z565 28),Z4932,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5387,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6180,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3776,(R Z7198 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z823 1),Z5078,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1839,Z5484,Z1839,Z1839⟩,⟨Z2771,Z6508,Z2771,Z2771⟩,⟨Z4227,(R Z7460 u80 80),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4734,Z7828,(R (R Z188 u67 67) u72 72)⟩,⟨(R u87 Z1051 87),Z5187,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5735,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6816,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z472,(R Z4842 u100 100),Z472,Z472⟩,⟨(R (R Z1313 u30 30) u58 58),Z5317,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2339,(R (R Z5859 u114 114) u127 127),Z2339,Z2339⟩,⟨Z3593,Z6973,Z3593,Z3593⟩⟩,⟨⟨Z620,Z4957,Z620,Z620⟩,⟨(R u65 Z1704 65),Z5409,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),Z6260,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3854,Z7267,Z3854,Z3854⟩⟩,⟨⟨Z892,(R Z5096 u114 114),Z892,Z892⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5507 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2836,Z6608,Z2836,Z2836⟩,⟨Z4343,Z7539,Z4343,Z4343⟩⟩⟩,⟨⟨⟨Z291,Z4763,Z291,Z291⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z2212,(R Z5774 u114 114),Z2212,Z2212⟩,⟨Z3353,Z6860,Z3353,Z3353⟩⟩,⟨⟨Z491,(R Z4870 u114 114),Z491,Z491⟩,⟨(R Z1390 u92 92),Z5337,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3668,Z7014,Z3668,Z3668⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5015 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1767,(R Z5444 u100 100),Z1767,Z1767⟩,⟨Z2661,(R Z6336 u80 80),Z2661,Z2661⟩,⟨Z4007,Z7321,Z4007,Z4007⟩⟩,⟨⟨(R Z942 u23 23),(R Z5128 u100 100),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1973 u118 118),Z5563,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2894 54),Z6672,(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨(R (R Z4489 u100 100) u114 114),Z7607,(R (R Z4489 u100 100) u114 114),(R (R Z4489 u100 100) u114 114)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29680 ok29680)
