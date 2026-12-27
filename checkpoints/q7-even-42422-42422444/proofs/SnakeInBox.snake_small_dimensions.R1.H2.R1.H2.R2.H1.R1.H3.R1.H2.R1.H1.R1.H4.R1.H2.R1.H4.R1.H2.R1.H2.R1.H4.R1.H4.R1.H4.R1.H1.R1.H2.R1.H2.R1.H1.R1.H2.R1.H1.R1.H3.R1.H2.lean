import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 954857687056285740) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705583) (lf 9372026973210245202010) (lf 69823216705583) (lf 69823216705583)) (node (lf 15772459235) (lf 972888580521803802) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 837768496066019380) (lf 106507) (lf 106507)) (node (lf 56628003282983) (lf 12214403126) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 7453277314084833198088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567638062) (lf 7231979452087373643814) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 139647037456504) (lf 11879456909) (lf 11879456909)) (node (lf 3020251149) (lf 119860995244116) (lf 3020251149) (lf 3020251149)) (node (lf 16040730831) (lf 7305649320498383061004) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 8781541996272953114686) (lf 3187075) (lf 3187075))) (node (node (lf 14563942551) (lf 139649252048936) (lf 14563942551) (lf 14563942551)) (node (lf 12282388627) (lf 8412670172889455689804) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 8781559987581718446100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260715))) (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 94566053888044) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019321196232862) (lf 1080992561483350122) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029808136231) (lf 7453340377673756033056) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 1105992) (lf 112711552868493) (lf 112711552868493)) (node (lf 819750800901554310) (lf 963870383869182006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477224663142137864) (lf 972886380290555912) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7584211025) (lf 7674755353052736733222) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 7674701295563557027852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 972891881875308612) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 8855247897879028072492) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309031) (lf 112158239932492) (lf 4228309031) (lf 4228309031)) (node (lf 1108003719927611542) (lf 747680007824130070) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 12080431156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 7010438362724686807048) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 7305676355290286866468) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385055) (lf 15301640203) (lf 385055) (lf 385055)) (node (lf 11879653543) (lf 12483231802) (lf 11879653543) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 7010429357724455305228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 972888581595545642) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 9371900838335818137628) (lf 12147925139) (lf 12147925139)) (node (lf 16040452267) (lf 15704342630) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7453160227091591118868) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 9371954912317672259668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 7674755344256643710998) (lf 120410617757850) (lf 120410617757850)) (lf 3293511))) (node (node (node (lf 188423) (lf 756690508633669660) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 8043744285419708792884) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 972867688592605192) (lf 117111747289221) (lf 117111747289221)) (node (lf 925741) (lf 972886382169604132) (lf 925741) (lf 925741))) (node (node (lf 1695903) (lf 1026932874555457612) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 835656) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260748) (lf 7010456379322219577356) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114783927) (lf 7674755358550294872112) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044239291965446) (lf 774711502937882664) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030800529) (lf 1144030862041055304) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 7453223277486374420500) (lf 1744981) (lf 1744981)) (lf 3244321)) (node (node (lf 10805813389) (lf 94566053642284) (lf 10805813389) (lf 10805813389)) (node (lf 12819325083) (lf 1026938370838528086) (lf 12819325083) (lf 12819325083)) (node (lf 105785658223678075989245982) (lf 7453232287984164061210) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 855771900802187414) (lf 963864886311043116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11732696719070832541726) (lf 123153356210272) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15772442787) (lf 1071975468905644058) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 981883684142137396) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 8781442887394336833544) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192090799) (lf 972881984257245222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940553) (lf 92369446043676) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 128657088397396) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656582) (lf 738667311011233804) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3252619) (lf 8781560010671462629438) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 8855355982071061905448) (lf 14563844233) (lf 14563844233)) (node (lf 1482805) (lf 8043744298613848326220) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 7453178242589612261398) (lf 119311441748167) (lf 119311441748167)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1080958476622889004) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 972886381901168672) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6346382602072256233604) (lf 13691347020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 22542605918217) (lf 100063612026934) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 909801897828368392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 972891879862042662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 14630715482) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 7453367388276404027404) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211535) (lf 972891882009526342) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 7527091331768779194412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 1080976068808933452) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 7453277321781414592534) (lf 15101272277) (lf 15101272277)) (lf 3162431))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412128323) (lf 6051225685288554807304) (lf 46734412128323) (lf 46734412128323)) (node (lf 129207851638955) (lf 765702102915039268) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 1138790) (lf 1187979) (lf 1187979)) (node (lf 11342749833) (lf 954865383637680186) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7231979457584931782704) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 963856090218020892) (lf 12147990677) (lf 12147990677)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 7010456383720266088468) (lf 6107586627) (lf 6107586627)) (lf 3162395)) (node (node (lf 18143888187405) (lf 123156845821996) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606761) (lf 1144030862041202772) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701915) (lf 118757322899478) (lf 69825498701915) (lf 69825498701915)) (lf 3457353))) (node (node (node (lf 1237127) (lf 1053928084040663068) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 8265123228703135580212) (lf 125906229469349) (lf 125906229469349)) (node (lf 954875284410613892) (lf 7231871349203642138632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13429734147099646853164) (lf 909817290991157284) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 1140957193) (lf 116557293224020) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 17046683720) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 972862191302819852) (lf 5436465227) (lf 5436465227)) (node (lf 2089087) (lf 972891880533131312) (lf 2089087) (lf 2089087))) (node (node (lf 14429642899) (lf 102265856147496) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026328720) (lf 1008926169741606984) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 186922681532436) (lf 7453277320681902964756) (lf 186922681532436) (lf 186922681532436)) (lf 3195173)) (node (node (lf 2214846491) (lf 8412634126500250615852) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 1144031961552830550) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 7453277323980437848090) (lf 193520556818464) (lf 193520556818464)) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 1297054836638056464) (lf 981879284820557868) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 140200551866551) (lf 9372026976508780085344) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603336999258325028) (lf 7453232291282698944544) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (node (lf 117661570228358) (lf 7674701293364533772296) (lf 117661570228358) (lf 117661570228358)) (node (lf 140203773485231) (lf 7453367402570055188518) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 7527046286976412385308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95119232770189) (lf 119861129461846) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 7453250294686092181516) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178761) (lf 118760007254078) (lf 3178761) (lf 3178761))) (node (node (lf 118757994446996) (lf 9371909852132142661672) (lf 118757994446996) (lf 118757994446996)) (node (lf 1387137825643986964) (lf 8634058123372137234508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415255) (lf 6272631657866327261206) (lf 135804250415255) (lf 135804250415255)) (lf 3391797))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 6272523563778688778248) (lf 13356277955) (lf 13356277955)) (node (lf 16107995304) (lf 8781559994178788212768) (lf 16107995304) (lf 16107995304))) (node (node (lf 7527046286980775231620) (lf 14228217940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670245) (lf 12482838586) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 1071975467697684488) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 972874287944171562) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 128653330300956) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 128657893703776) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 972886380558991372) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326223) (lf 118760812560458) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 8855256905078282829868) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 8265105231896812109908) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 7674701301061115166742) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309887))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 7896125296833490157620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 6493974564656153624584) (lf 55531042054213) (lf 55531042054213)) (node (lf 129207784521898) (lf 7674638258362913259556) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695889) (lf 983047) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 1080966173204283450) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 6051207673089068548108) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 7305793455477668479024) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670933) (lf 1026906485001322524) (lf 14295670933) (lf 14295670933)) (node (lf 11216124826914795126800) (lf 139654083887216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 972862191839690772) (lf 14295916739) (lf 14295916739)) (lf 3293467)) (node (node (lf 1279039888305586188) (lf 131952938975276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1531963) (lf 1144030862041350228) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 7231844337501482516506) (lf 69825498701903) (lf 69825498701903)) (lf 3260747))) (node (node (node (lf 9740061023700435124228) (lf 11274616843) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 9371954894725486215220) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 972868788104249352) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574823) (lf 1071975469576732708) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1144031961552699403) (lf 2214731785) (lf 2214731785)) (node (lf 8633913990596238000266) (lf 123158993305676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 6493974566855176880140) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563509310) (lf 7453367415764194721854) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 123153356161096) (lf 3691421747) (lf 3691421747)) (node (lf 118761551708356) (lf 8781505944386189901844) (lf 118761551708356) (lf 118761551708356)) (lf 3211559)) (node (node (lf 2080595991) (lf 9371864818334892130348) (lf 2080595991) (lf 2080595991)) (node (lf 1532061) (lf 1144031961552978006) (lf 1532061) (lf 1532061)) (node (lf 15101264032) (lf 972881983451938842) (lf 15101264032) (lf 15101264032)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 8634103141776224976940) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833759) (lf 128650914381926) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 7231916398394055458848) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 12483354682) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6715398561535624495238) (lf 100063611781174) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 7453367386077380771848) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762365821102) (lf 7453376409769309945894) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 131955757547606) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 972874285930905612) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 891820484667686980) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 99517749035156) (lf 8634103159368411021388) (lf 99517749035156) (lf 99517749035156)) (node (lf 972895731106496662) (lf 7010510428015306260502) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227961))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 5682263782215928414216) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 7305658340891777351716) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 14630871130) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 119859250413626) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314784459) (lf 6051198665889813790732) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 8781505956480817807402) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182836931262867980292) (lf 85769960620060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 8781559983183671934988) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227925)) (node (node (lf 8043492070650799079562) (lf 7822257251347178405932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 8265123246295321624660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 7453367393773962166294) (lf 120410684874907) (lf 120410684874907)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552483) (lf 7896161325630509187124) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 6493992579054663139336) (lf 117111747289283) (lf 117111747289283)) (node (lf 876621) (lf 972881984123027492) (lf 876621) (lf 876621))) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 14362001480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 972859992279531532) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 7453376415266868084784) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 774711499716657192) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 1053954470104891464) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 7231844334202947633172) (lf 14430134419) (lf 14430134419)) (lf 3440925)) (node (node (lf 86322065875085) (lf 954857684640268332) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 9371927891819419615318) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418591) (lf 6272631660065350516762) (lf 69825364418591) (lf 69825364418591)) (lf 3211601))) (node (node (node (lf 9740205152083120300038) (lf 92368305848360) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8412526037914533249156) (lf 9372026952319524274228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151028807) (lf 972870987127537672) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 7305703377987562766374) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 128652189565034) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 7453205258689818394636) (lf 7449731143) (lf 7449731143)) (node (lf 17114775742) (lf 7453376422963449479230) (lf 17114775742) (lf 17114775742))) (node (node (lf 10805764245) (lf 11275124776) (lf 10805764245) (lf 10805764245)) (node (lf 12148170915) (lf 1080992560946430024) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 891794096388620308) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 102266662387868) (lf 1026940569861783642) (lf 102266662387868) (lf 102266662387868)) (node (lf 1859683) (lf 7453376403172240179226) (lf 1859683) (lf 1859683)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 8043744281021662281772) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705567) (lf 1144034160576233562) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 909811793433018394) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 56628540153895) (lf 112162400469046) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 7674638242969750470664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 7305766428382346068006) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940557) (lf 139646433427467) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 7453223273088327909388) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 7674755366246876266558) (lf 3195139) (lf 3195139))) (node (node (lf 14563860617) (lf 918826688061177896) (lf 14563860617) (lf 14563860617)) (node (lf 12550824099) (lf 8634031101774372962380) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 972891878654083092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309867))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 8855491092258906521644) (lf 15100813457) (lf 15100813457)) (node (lf 1144019320927797406) (lf 9372026982006338224234) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 65427854647335) (lf 972881983854592032) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112710479093893) (lf 1138760) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 981884782378696758) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 891787499318853640) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 972888581327110182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 14630568026) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 972881982512414732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 118760409907268) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 810742498980167724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309015) (lf 8855491109851092566092) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 6494019608349008805910) (lf 123709622509781) (lf 123709622509781)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 7453160220494521352200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962059) (lf 7453250307880231714852) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 15301959780) (lf 647199) (lf 647199)) (node (lf 11342766217) (lf 139650460008506) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226456714) (lf 7231790286609372577804) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859763) (lf 909820589526040618) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 8043744272225569259548) (lf 14295408787) (lf 14295408787)) (node (lf 12819226791) (lf 16107044966) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 972859992816402452) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 1026937271326900308) (lf 3691421737) (lf 3691421737)) (node (lf 120410617757850) (lf 972888580253368342) (lf 120410617757850) (lf 120410617757850)) (lf 3342663))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 319495) (lf 319495)) (node (lf 95119098552453) (lf 8265105214304626065460) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311429) (lf 738665111987978248) (lf 125907840311429) (lf 125907840311429)) (node (lf 827469) (lf 8781541981979301953572) (lf 827469) (lf 827469))) (node (node (lf 1695919) (lf 1053954472319729740) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 15704342600) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713499443340) (lf 7231817308207136849932) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577650871) (lf 972888581998198832) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 98967321215016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 797232803100295312) (lf 981902372551442504) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 186922681647172) (lf 7453232284685629177876) (lf 186922681647172) (lf 186922681647172)) (lf 3277089)) (node (node (lf 10537312397) (lf 7822338316140471222316) (lf 10537312397) (lf 10537312397)) (node (lf 12550758555) (lf 9371972927815693402198) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 972868789312208922) (lf 1843297) (lf 1843297)) (lf 3424597)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 9371909854331165917228) (lf 1318945) (lf 1318945)) (node (lf 11732696719070832476190) (lf 1144037459110969440) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1053967672365564066) (lf 6272631663363885400096) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 1269899) (lf 1008905281906409524) (lf 1269899) (lf 1269899)) (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 7231979435594699227144) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203907735759) (lf 855775194974240806) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879587985) (lf 8633832917002489233436) (lf 11879587985) (lf 11879587985)) (node (lf 11879686315) (lf 131955623329876) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 7231871351402665394188) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 972891881472655422) (lf 3293443) (lf 3293443))) (node (node (lf 14563942537) (lf 918826691014000680) (lf 14563942537) (lf 14563942537)) (node (lf 3557187621) (lf 8855401037858544992332) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748119) (lf 972862191973908502) (lf 119311441748119) (lf 119311441748119)) (lf 3260721))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 9372026947921477763116) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012120989734) (lf 7674755349754201849888) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7526974222789667537028) (lf 14227767303) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670247) (lf 1144014369366786102) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 8781559980984648679432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174948529) (lf 118758396641318) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013756563) (lf 119857237147676) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 972885281047347212) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244303) (lf 118760544124998) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 7822239236948668891180) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 9372026965513663807564) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866687700) (lf 972874286601994262) (lf 123159866687700) (lf 123159866687700)) (lf 3211583))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 954862082686779444) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 7453178234893030866952) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857656139978) (lf 7010555471708161441828) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187975) (lf 15704580202) (lf 1187975) (lf 1187975)) (node (lf 11879653513) (lf 9371900854828492554298) (lf 11879653513) (lf 11879653513)) (node (lf 44535388921925) (lf 972858892767887372) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 7453340386469849055280) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295474325) (lf 8265123215508996046876) (lf 14295474325) (lf 14295474325)) (node (lf 1450033) (lf 15704457322) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 7231817312605183361044) (lf 6107586579) (lf 6107586579)) (lf 3195163)) (node (node (lf 1279039888305635348) (lf 125355869110316) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 171527438237736) (lf 8855491114249139077204) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332690034719) (lf 6051252716781923729434) (lf 53332690034719) (lf 53332690034719)) (lf 3162443))) (node (node (node (lf 1368199) (lf 85771236081692) (lf 1368199) (lf 1368199)) (node (lf 125905424130181) (lf 8855419039062914973748) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026932878448541828) (lf 7305658325498614562824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 8781559996377811468324) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 117656804851798) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 116561923440716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 6051252709085342334988) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 118759067729968) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282224791) (lf 11274879016) (lf 12282224791) (lf 12282224791)) (node (lf 1080961229026295952) (lf 119854821228616) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311307530437) (lf 7231979442191768993812) (lf 119311307530437) (lf 119311307530437)) (lf 3227941)) (node (node (lf 2214846487) (lf 8633995055385167888428) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 1053959968602800214) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556703776) (lf 972874286870429722) (lf 193520556703776) (lf 193520556703776)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 9371927868729675431980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866543) (lf 1144037459111116896) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789637) (lf 972868789714862112) (lf 15369789637) (lf 15369789637))) (node (node (lf 42334217805837) (lf 12214255627) (lf 42334217805837) (lf 42334217805837)) (node (lf 100616656707747) (lf 131953610063926) (lf 100616656707747) (lf 100616656707747)) (node (lf 963883583311200390) (lf 972881982243979272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1144046262788374734) (lf 7674728331454972461094) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 11611234445) (lf 125358687682646) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192783) (lf 972870987395973132) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211529) (lf 1071975471321563198) (lf 3211529) (lf 3211529))) (node (node (lf 118757323341960) (lf 9371927866530652176424) (lf 118757323341960) (lf 118757323341960)) (node (lf 12148170917) (lf 8855419052257054507084) (lf 12148170917) (lf 12148170917)) (node (lf 118211661586583) (lf 6493992586751244533782) (lf 118211661586583) (lf 118211661586583)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 12080185396) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 6493884492663606050824) (lf 13624713411) (lf 13624713411)) (node (lf 16107995304) (lf 972891879459389472) (lf 16107995304) (lf 16107995304))) (node (node (lf 139275) (lf 14362402902) (lf 139275) (lf 139275)) (node (lf 26940786647049) (lf 112162668904506) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 5534689831825006821388) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 7231979454286396899370) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 7674755338759085572108) (lf 132506252353681) (lf 132506252353681)) (node (lf 3522835) (lf 1071975472126869578) (lf 3522835) (lf 3522835))) (node (node (lf 120409073901723) (lf 819749698234925100) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 963886875335639124) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 972881983183503382) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 8633995059783214399540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734143692805) (lf 7453205256490795139080) (lf 46734143692805) (lf 46734143692805)) (node (lf 1071985919098699946) (lf 972874287541518372) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 1106040) (lf 1302667) (lf 1302667)) (node (lf 58827831877675) (lf 1144016568390189114) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448781) (lf 6272568601973985820684) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 7453367408067613327408) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670533) (lf 85769960865820) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795094032) (lf 17046683768) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916691) (lf 6051252713483388846100) (lf 14295916691) (lf 14295916691)) (lf 3326235)) (node (node (lf 88521223397525) (lf 11543707692) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115755) (lf 8412697199984778100822) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909938767) (lf 7305631313796454940698) (lf 52232909938767) (lf 52232909938767)) (lf 3293515))) (node (node (node (lf 9740205138888510980100) (lf 11275427880) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6641602578041397330052) (lf 1026919679140855860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8781397851398063046664) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 6494019617145101828134) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 125353654681700) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695749628042) (lf 125358016593996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 7010483400919983849484) (lf 6375989323) (lf 6375989323)) (node (lf 140204310388927) (lf 7674728344649111994430) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782145171) (lf 119858042454056) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 1144037459110920264) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708308) (lf 7453367392674450538516) (lf 118761551708308) (lf 118761551708308)) (lf 3227943)) (node (node (lf 4228112411) (lf 7896161321232462676012) (lf 4228112411) (lf 4228112411)) (node (lf 1482925) (lf 8412724223781565628506) (lf 1482925) (lf 1482925)) (node (lf 15101198496) (lf 855768597904474138) (lf 15101198496) (lf 15101198496)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 1026915281094344748) (lf 15100813471) (lf 15100813471)) (node (lf 860289795624386718) (lf 131949449314406) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 125909249589412) (lf 7453277327278972731424) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000834017453136196747268) (lf 12483387450) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 783718705347707014) (lf 8855355989767643299894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535120437257) (lf 972885280778911752) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788145326) (lf 7674737338654227218470) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82814444134824463330082835) (lf 774704905868115996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611185293) (lf 14362280022) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192777) (lf 792710506539778060) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 8781541999571487998020) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 7527082324569524437036) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499191) (lf 1026932873280389196) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 7305658333195195957270) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 5903624711100845686792) (lf 14161600707) (lf 14161600707)) (node (lf 7449960491) (lf 7453232293481722200100) (lf 7449960491) (lf 7449960491))) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314800843) (lf 6124985642184786214924) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 7453367404769078444074) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 8412634117704157593628) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966672) (lf 972891878117212172) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3293461)) (node (node (lf 8043618172539944263818) (lf 8855274919476792344620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161174) (lf 981901275053113428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698561738) (lf 7453376400973216923670) (lf 14698561738) (lf 14698561738)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063587) (lf 8043735278220454035508) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 7305649318299359805448) (lf 125907840311491) (lf 125907840311491)) (node (lf 876589) (lf 8781505953182282924068) (lf 876589) (lf 876589))) (node (node (lf 1433735) (lf 17046790270) (lf 1433735) (lf 1433735)) (node (lf 90068884532267570048622602) (lf 14630469704) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 7674737344151785357360) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 7527046293573482151976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97318390276241) (lf 112158239719496) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569923) (lf 7305631310497920057364) (lf 14698569923) (lf 14698569923)) (lf 3522845)) (node (node (lf 10537361557) (lf 1026915279751938092) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371814629402) (lf 8412724221582542372950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105784551419033653416149022) (lf 6493992588950267789338) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244369))) (node (node (node (lf 11342520453) (lf 11543830572) (lf 11342520453) (lf 11342520453)) (node (lf 8412526040113556504708) (lf 1144013269855305780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 7010555456314998652936) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 7453277330577507614758) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 131949449314311) (lf 5436219409) (lf 5436219409)) (node (lf 3288703019) (lf 13691191372) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 972865489837752332) (lf 7449862223) (lf 7449862223)) (node (lf 17114710206) (lf 7674737351848366751806) (lf 17114710206) (lf 17114710206))) (node (node (lf 10134659209) (lf 128654135607336) (lf 10134659209) (lf 10134659209)) (node (lf 12148170899) (lf 128650914381896) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 7674755343157132083220) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 6375858207) (lf 954857685848326188) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 1144034160576086106) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 972886381498515482) (lf 6913040483) (lf 6913040483)) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 8412679162496524402732) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 1026943868396666976) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 8781559990880253329434) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 12080734260) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 972874285662470152) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203907735787) (lf 7453340380972290916390) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715081) (lf 139647305891960) (lf 10805715081) (lf 10805715081)) (node (lf 3288702989) (lf 125358553464916) (lf 3288702989) (lf 3288702989)) (node (lf 16040714443) (lf 7674584201973245181964) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 972888582937722942) (lf 3219847) (lf 3219847))) (node (node (lf 10805747849) (lf 92367030386728) (lf 10805747849) (lf 10805747849)) (node (lf 12550824083) (lf 8855392030659290234956) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 118757188681748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505680) (lf 1053936878858616876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371806279240076607646) (lf 1144042956669255786) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13208400242012121219142) (lf 7453367399271520305184) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835717) (lf 13690830855) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663461) (lf 1008906380142968886) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 7674755336560062316552) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194321) (lf 909818390502785062) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403111059) (lf 10469572636) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 8781505939988143390732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293453) (lf 1071975471724216388) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 9371756731943835041836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691307031) (lf 1053954471044661324) (lf 3691307031) (lf 3691307031)) (node (lf 14564384981) (lf 7453250300183650320406) (lf 14564384981) (lf 14564384981)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 131953475846196) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 972859992011096072) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 7674611236765148987428) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 1106022) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 8855355991966666555450) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058123378647646346) (lf 7305577262904345001996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1728691) (lf 8781559999676346351658) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 8265105201110486532124) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 983142) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 6051225691885624573972) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 1080980466318491732) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034775) (lf 909809594409762838) (lf 53332690034775) (lf 53332690034775)) (lf 3408201))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 963869284357554228) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182341) (lf 6272640657369000624136) (lf 125908377182341) (lf 125908377182341)) (node (lf 827437) (lf 7674755351953225105444) (lf 827437) (lf 827437))) (node (node (lf 7600842271574581133446) (lf 1080976070084001868) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361715875) (lf 16107044936) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968211596) (lf 7305604284502109274124) (lf 114362968211596) (lf 114362968211596)) (node (lf 139654554370230) (lf 909823888060923952) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10671546515) (lf 100066832859176) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328744) (lf 1008923970718318664) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 186922681647124) (lf 8781397857995132813332) (lf 186922681647124) (lf 186922681647124)) (lf 3293473)) (node (node (lf 720662262378037388) (lf 7896125292435443646508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276715) (lf 1080981565830119510) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 7453250302382673575962) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 53328528793629) (lf 8412697176895033917484) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732696719070564040734) (lf 1053965466160939104) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 6493992592248802672672) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 98965375615028) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 125356540198966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263053914246) (lf 7305766411889671651336) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203907735727) (lf 8781505954281794551846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027071633) (lf 756690507358601244) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 14228062292) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 7453232280287582666764) (lf 53331750412365) (lf 53331750412365)) (node (lf 3318163) (lf 936853182406590526) (lf 3318163) (lf 3318163))) (node (node (lf 87970997764232) (lf 9371900844932887904296) (lf 87970997764232) (lf 87970997764232)) (node (lf 3557187605) (lf 963882478497087564) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 693636812295585814) (lf 135804250415303) (lf 135804250415303)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1144008871808794668) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 5903588682303826657288) (lf 5033746499) (lf 5033746499)) (node (lf 16175112361) (lf 972888580924456992) (lf 16175112361) (lf 16175112361))) (node (node (lf 7527046280383705464964) (lf 14228185172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26940786663433) (lf 1053942376416755766) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 972891877848776712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507124760752) (lf 1071975469710950438) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 8781532961585907662860) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260687) (lf 1071975471858434118) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 8043600165833586163756) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 1144026463994839116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139)) (lf 3244351))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 963869282075738164) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 972862191034384392) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857656139946) (lf 7305703376888051138596) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302673) (lf 15704612970) (lf 1302673) (lf 1302673)) (node (lf 792726454291169416) (lf 1026922977675739194) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921869) (lf 666609716973174796) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 972881984928333872) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925125) (lf 9371954881531346681884) (lf 12147925125) (lf 12147925125)) (node (lf 11215841098488869093392) (lf 139653681234026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 7305604288900155785236) (lf 14430150867) (lf 14430150867)) (lf 3244315)) (node (node (lf 1279039888305635340) (lf 11543560236) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 171531867439156) (lf 1053958869091172436) (lf 171531867439156) (lf 171531867439156)) (node (lf 53332690001999) (lf 6125039693076896153626) (lf 53332690001999) (lf 53332690001999)) (lf 3195211))) (node (node (node (lf 1630343) (lf 774711504212951080) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 9371927873127721943092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 7453232278088559411208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929895) (lf 972891879727824932) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 117655797940235) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 117661435084876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 6125039685380314759180) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640414) (lf 1071975470382039088) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14429708439) (lf 112161460944936) (lf 14429708439) (lf 14429708439)) (node (lf 1080961228892078224) (lf 1144034160575987784) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 117112149942421) (lf 7453340371076686266388) (lf 117112149942421) (lf 117112149942421)) (lf 3309861)) (node (node (lf 4228128799) (lf 8855355984270085161004) (lf 4228128799) (lf 4228128799)) (node (lf 1532085) (lf 1080981566367072342) (lf 1532085) (lf 1532085)) (node (lf 123709622460577) (lf 7231979445490303877146) (lf 123709622460577) (lf 123709622460577)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089471455674384) (lf 1008900882584829996) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 140200551866527) (lf 1053967665184194660) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789605) (lf 6494019613846566944800) (lf 15369789605) (lf 15369789605))) (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059377319) (lf 12214796342) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 855758702299824136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788374702) (lf 972885282792177702) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1543675923) (lf 7895981168451274506268) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 14362132566) (lf 11879686309) (lf 11879686309)) (node (lf 53331750395977) (lf 7453277316283856453644) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 1071961172301561918) (lf 3227913) (lf 3227913))) (node (node (lf 118757994446984) (lf 1144006672785391656) (lf 118757994446984) (lf 118757994446984)) (node (lf 12148170901) (lf 981896877006602316) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 7453223278585886048278) (lf 135804116066455) (lf 135804116066455)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 112162266251316) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 7453115184498247565320) (lf 14161584323) (lf 14161584323)) (node (lf 1867944) (lf 118757993988128) (lf 1867944) (lf 1867944))) (node (node (lf 253969) (lf 14362435670) (lf 253969) (lf 253969)) (node (lf 2751766537) (lf 116560715481146) (lf 2751766537) (lf 2751766537)) (node (lf 120410282221763) (lf 5682263784414951669772) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7453340383171314171946) (lf 811091) (lf 811091))) (node (node (lf 29139004465157) (lf 10469965852) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702699) (lf 15033368672) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 972888579582279692) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178773) (lf 118761215213648) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 963886876543598676) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 855766398881218582) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 8855355988668131672116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 972865489569316872) (lf 55531042086981) (lf 55531042086981)) (node (lf 925803) (lf 7231979450987862016036) (lf 925803) (lf 925803))) (node (node (lf 1433739) (lf 983051) (lf 1433739) (lf 1433739)) (node (lf 58827831861283) (lf 13690830920) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 6493929530858903093260) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800663) (lf 7674728336952530599984) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136283269) (lf 1080949680529866780) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524526761) (lf 981896874993221704) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 6125039689778361270292) (lf 14698602707) (lf 14698602707)) (lf 3375389)) (node (node (lf 88521223397517) (lf 139649520484396) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 8855419057754612645974) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7453205266386399789082) (lf 69825364451415) (lf 69825364451415)) (lf 3342667))) (node (node (node (lf 79791760605864921497911300) (lf 92368305700904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855906) (lf 1080962874132447284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 47833655337027) (lf 6494019600652427411464) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324327) (lf 7453250308979743342630) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 9329115238) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 13691043916) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7231844329804901122060) (lf 7449731147) (lf 7449731147)) (node (lf 17114775790) (lf 972885284402790462) (lf 17114775790) (lf 17114775790))) (node (node (lf 118209782210711) (lf 123156577386536) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 125352379449416) (lf 3959873587) (lf 3959873587)) (node (lf 117112082825364) (lf 7453376399873705295892) (lf 117112082825364) (lf 117112082825364)) (lf 3260711)) (node (node (lf 6375596059) (lf 8043735273822407524396) (lf 6375596059) (lf 6375596059)) (node (lf 1482909) (lf 8855446081551400173658) (lf 1482909) (lf 1482909)) (node (lf 123709555343520) (lf 8781505947684724785178) (lf 123709555343520) (lf 123709555343520)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 9371972904725949218860) (lf 10805813393) (lf 10805813393)) (node (lf 1144019321196298414) (lf 1144046255204073574) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 61029808365607) (lf 972874287273082912) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112709673787525) (lf 1053944576715079738) (lf 112709673787525) (lf 112709673787525)) (node (lf 819747502366670982) (lf 918834387595395126) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1477224663142154308) (lf 882780300064096264) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1144045712696787118) (lf 972886382303821862) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10134659219) (lf 9371720694350722990108) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 139652339056726) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 7231979437793722482700) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178765) (lf 7674755369545411149892) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 7896017206044386557996) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405351) (lf 9371972922318135263308) (lf 3691405351) (lf 3691405351)) (node (lf 9076770979996205891734) (lf 7453232285785140805654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309881))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 7453151213295266594824) (lf 15235342531) (lf 15235342531)) (node (lf 7181262891) (lf 972868789983297572) (lf 7181262891) (lf 7181262891))) (node (node (lf 385035) (lf 15301640199) (lf 385035) (lf 385035)) (node (lf 11342766245) (lf 12483084346) (lf 11342766245) (lf 11342766245)) (node (lf 129207314768067) (lf 6272559594774731063308) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 972886382572257322) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645083369476) (lf 8633995046589074866204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11745452199) (lf 15301804132) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 118756651810828) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162391)) (node (node (lf 8043618171440365453450) (lf 837764096744439852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107986125593821334) (lf 9371927890719907987540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698561690) (lf 972886381230080022) (lf 14698561690) (lf 14698561690)) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130211) (lf 954862083894837300) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182403) (lf 7453223270889304653832) (lf 125908377182403) (lf 125908377182403)) (node (lf 925797) (lf 7453367401470543560740) (lf 925797) (lf 925797))) (node (node (lf 1695879) (lf 128652189450312) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 15033172040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 6125012663782550487052) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986667575) (lf 972886382974910512) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777031044682629126) (lf 8633850937998068514856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030833321) (lf 116555078336584) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 7453205263087864905748) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 10537361549) (lf 1053936877918814252) (lf 10537361549) (lf 10537361549)) (node (lf 1414162721943142426) (lf 8855446079352376918102) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424664121374) (lf 7453223280784909303834) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342673))) (node (node (node (lf 11342585993) (lf 11543863340) (lf 11342585993) (lf 11342585993)) (node (lf 8412526040113757855876) (lf 102266795671606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151012419) (lf 7231916385199915925512) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826438291503) (lf 972874287675736102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 131949449314315) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 139651667968076) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 6272631652368769122316) (lf 14027448523) (lf 14027448523)) (node (lf 140204243271870) (lf 972886383914434622) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14563860629) (lf 131952670539816) (lf 14563860629) (lf 14563860629)) (node (lf 12550856883) (lf 131949449314376) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 972888580119150612) (lf 65427317907527) (lf 65427317907527)) (lf 3195179)) (node (node (lf 10805829787) (lf 8634031084182186917932) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148511) (lf 1053962167626055770) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 891797394923503642) (lf 7181492323) (lf 7181492323)) (lf 3211615))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 8855401020266358947884) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070832541742) (lf 9371972933313251541088) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15772442819) (lf 118757591334938) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 963869285632622644) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 117659958689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 792708307516522504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090831) (lf 7674701309857208188966) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456905) (lf 6715371533333206204444) (lf 11879456905) (lf 11879456905)) (node (lf 3020201997) (lf 14227914836) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 972867688861040652) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 909831584642318398) (lf 3227907) (lf 3227907))) (node (node (lf 14563942549) (lf 8633995053186144632872) (lf 14563942549) (lf 14563942549)) (node (lf 6863008549520194945170) (lf 954875279242330188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248573974) (lf 7010456384819777716246) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3260783) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 9371999926323713490988) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1144046255204139120) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 7453376406470775062560) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552966797) (lf 13690830859) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782949) (lf 1026920778652483638) (lf 2751782949) (lf 2751782949)) (node (lf 58829979639883) (lf 972888579313844232) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194289) (lf 8781559997477323096102) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013723795) (lf 112160655638556) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 7305793435686459179020) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162383) (lf 1071964470836445252) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 100067101294636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7986405415) (lf 9371999943915899535436) (lf 7986405415) (lf 7986405415)) (node (lf 15101272279) (lf 972870988067061782) (lf 15101272279) (lf 15101272279)) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 12080578612) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530236715075) (lf 5903651732698609958920) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411765419) (lf 972870989006585892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 835595) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879653541) (lf 918836586618650682) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478159274122) (lf 7453151215494289850380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135255098540210) (lf 118758665076778) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537312389) (lf 8412679153700431380508) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 17046683750) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 6125012668180596998164) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623145) (lf 116556286443604) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034767) (lf 8781559988681230073878) (lf 53332690034767) (lf 53332690034767)) (lf 3424585))) (node (node (node (lf 1122439) (lf 10470121500) (lf 1122439) (lf 1122439)) (node (lf 99517145063557) (lf 9371909858729212428340) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276964839618) (lf 7010510420318724866056) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 630829) (lf 972888581192892452) (lf 630829) (lf 630829))) (node (node (lf 1187857) (lf 981901276328181844) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 983112) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 8781560002974881234992) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282159251) (lf 8633895973994342301736) (lf 12282159251) (lf 12282159251)) (node (lf 8855234388183685070992) (lf 1144031961552699464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531270608053633044) (lf 7453250299084138692628) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178789)) (node (node (lf 1302559) (lf 8043699245025388494892) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 117655798071382) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 972870988335497242) (lf 193520556818512) (lf 193520556818512)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 8634058105779951190060) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 1080987063925211232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778560549) (lf 7453223284083444187168) (lf 6778560549) (lf 6778560549))) (node (node (lf 1663115) (lf 12214255623) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 12214648886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 7453340364479616499720) (lf 117661100425350) (lf 117661100425350)) (node (lf 140203773485263) (lf 7305793449980110340134) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027202705) (lf 6715389547731715719196) (lf 14027202705) (lf 14027202705)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434573) (lf 972868788372684812) (lf 62127843434573) (lf 62127843434573)) (node (lf 3514795) (lf 8781587032269226901566) (lf 3514795) (lf 3514795))) (node (node (lf 972865490509791368) (lf 963862687287787560) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557072917) (lf 8412697194487219961932) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 7453205264187376533526) (lf 119311441649815) (lf 119311441649815)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 6051162634893771505672) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1966308) (lf 909815091967901728) (lf 1966308) (lf 1966308))) (node (node (lf 7527046286980976582794) (lf 14227767307) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2751782921) (lf 1080963974181027894) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 118756383375368) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7453277332776530870314) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 10469818396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 15033221216) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 7453376395475658784780) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293455) (lf 972891882277961802) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 8264961094718503436332) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 8043744303011894837332) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 7453340372176197894166) (lf 52232909840411) (lf 52232909840411)) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 98964100153396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 6051252706886319079432) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857655943338) (lf 7453277329477995986980) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 1053944575440011322) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8781316788803793485836) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 8781505959779352690736) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 1026906483793362972) (lf 14295408773) (lf 14295408773)) (node (lf 91882494582086001678942224) (lf 16107110512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698586323) (lf 7453178241490100633620) (lf 14698586323) (lf 14698586323)) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 128654404042796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 171531867439144) (lf 1080980466855444564) (lf 171531867439144) (lf 171531867439144)) (node (lf 69825498701911) (lf 7010483408616565243930) (lf 69825498701911) (lf 69825498701911)) (lf 3244363))) (node (node (node (lf 1122313) (lf 11275395112) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 1008905280631341108) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 7674593206973476683784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574827) (lf 118758262423588) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 117657073287254) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695816810634) (lf 119860458373196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 6272613637970259607564) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640382) (lf 7305793463174249873470) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429905047) (lf 116559507521576) (lf 14429905047) (lf 14429905047)) (node (lf 1466419) (lf 1053965465221333064) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 972881983049285652) (lf 119311307415701) (lf 119311307415701)) (lf 3162407)) (node (node (lf 6375612447) (lf 918828890037256236) (lf 6375612447) (lf 6375612447)) (node (lf 1532077) (lf 9372026971011221946454) (lf 1532077) (lf 1532077)) (node (lf 15101264080) (lf 7453340374375221149722) (lf 15101264080) (lf 15101264080)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 9371954890327439704108) (lf 10805829789) (lf 10805829789)) (node (lf 140200551833775) (lf 1080989262948466788) (lf 140200551833775) (lf 140200551833775)) (node (lf 125909316706469) (lf 7453250305681208459296) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 100064618807350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617059360931) (lf 139650191573046) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 8781505937789120135176) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913600174) (lf 882796792738512934) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1812111379) (lf 8043555121041219354652) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 128657222615126) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 7674638245168773726220) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 972886384317087812) (lf 3260681) (lf 3260681))) (node (node (lf 118757994430600) (lf 1053934679835361320) (lf 118757994430600) (lf 118757994430600)) (node (lf 12148056213) (lf 1008918474770874444) (lf 12148056213) (lf 12148056213)) (node (lf 1108004270019068102) (lf 972867689532129302) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178809))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 972854494452875272) (lf 15235326147) (lf 15235326147)) (node (lf 1966248) (lf 7010510435711887654948) (lf 1966248) (lf 1966248))) (node (node (lf 385041) (lf 14630838362) (lf 385041) (lf 385041)) (node (lf 3288670217) (lf 117660227125306) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 5903624713299868942348) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 972881984525680682) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 15301656676) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 909804096851623948) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195157) (lf 130856380121182) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 7527109346167288709164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855784546461073558) (lf 9371909876321398472788) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558295504352788506) (lf 8781505945485701529622) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457347))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044227608580) (lf 918833288083767348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681079912863791333380) (lf 6272631650169745866760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 7453340379872779288612) (lf 876645) (lf 876645))) (node (node (lf 1695883) (lf 1138808) (lf 1695883) (lf 1695883)) (node (lf 90067113590792198824411146) (lf 14227767368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 7453160222693544607756) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 972885283463266352) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957683957892) (lf 94569274638376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 1026932871938015304) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 7010483405318030360596) (lf 14430134467) (lf 14430134467)) (lf 3391773)) (node (node (lf 10805813403) (lf 918828887084433452) (lf 10805813403) (lf 10805813403)) (node (lf 32439015923739) (lf 981902374564741206) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 972865490777276442) (lf 69825364451407) (lf 69825364451407)) (lf 3178833))) (node (node (node (lf 9740205152082650513412) (lf 1053934681110429736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412490009117514285188) (lf 1080962874669400116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56629748359235) (lf 7453250292487068925960) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076833839) (lf 7010555472807673069606) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 1080992562758418538) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 128656551526476) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (node (lf 140204243271870) (lf 8781532989073698357310) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 8053899336) (lf 12282405043) (lf 12282405043)) (node (lf 118761551593620) (lf 972886381095862292) (lf 118761551593620) (lf 118761551593620)) (lf 3309863)) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 1417373) (lf 1008926171352268890) (lf 1417373) (lf 1417373)) (node (lf 123709555343520) (lf 7453367395972985421850) (lf 123709555343520) (lf 123709555343520)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 1080958476085936172) (lf 15100813469) (lf 15100813469)) (node (lf 1144019321196298398) (lf 139646433427558) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 56631493189671) (lf 7231979448788838760480) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 102263910498362) (lf 112710479126669) (lf 112710479126669)) (node (lf 819750800968704134) (lf 954863184614424630) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1477220814650114056) (lf 7453376393276635529224) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974385) (lf 891803991993270310) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 7453340366678639755276) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195149) (lf 972888583340376132) (lf 3195149) (lf 3195149))) (node (node (lf 32437673615379) (lf 8633886968994110799916) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691405335) (lf 1080976068271980620) (lf 3691405335) (lf 3691405335)) (node (lf 1108004270018969750) (lf 972868789043773462) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 6051207670890045292552) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7231889378995314442276) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 15301927012) (lf 385031) (lf 385031)) (node (lf 97318121824393) (lf 128655343566906) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043708269824413548682) (lf 6493920523659648335884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 7674755355251759988778) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 918820093944234012) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 1071975467966119948) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3211543)) (node (node (lf 8043618172539877081226) (lf 11543314476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220062870) (lf 1008922871609426004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698496154) (lf 891795195900248086) (lf 14698496154) (lf 14698496154)) (lf 3260743))) (node (node (node (lf 73735) (lf 9060286475) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 9371900851529957670964) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 7674584199774221926408) (lf 125908377247941) (lf 125908377247941)) (node (lf 925773) (lf 7453376408669798318116) (lf 925773) (lf 925773))) (node (node (lf 1433759) (lf 9060679752) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 15301640264) (lf 129204361732267) (lf 129204361732267)) (node (lf 936861435992506508) (lf 6272586616372495335436) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783959) (lf 891809489551409200) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238822162438) (lf 8855211866882985787432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132503030833297) (lf 116556286296136) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 972865490374623252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211553)) (node (node (lf 88521223348365) (lf 1080958476085690412) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325099) (lf 1008923972329013334) (lf 12819325099) (lf 12819325099)) (node (lf 105785658228184424395685918) (lf 972867689800564762) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375445))) (node (node (node (lf 756683911430455428) (lf 94567329103916) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1368103) (lf 8633913996089433210934) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 7305703361494888349704) (lf 56630687948871) (lf 56630687948871)) (node (lf 110620845065368920025317422) (lf 8781442903887011250214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 131950724448368) (lf 10805715085) (lf 10805715085)) (node (lf 3020251173) (lf 117661971955796) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 6493992581253686394892) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 891817186132803646) (lf 3162371) (lf 3162371))) (node (node (lf 10805764233) (lf 11275272232) (lf 10805764233) (lf 10805764233)) (node (lf 12282388643) (lf 139646433427528) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 909808494898135060) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 10805829783) (lf 8855392013067104190508) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 1080983765390327898) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 7674755346455666966554) (lf 6913024067) (lf 6913024067)) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p38224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f32866c08d066a0392261c08f0985432e1d0828e86bf0d7c072500d8dd617823dec0c7201a0572395c0c70e4e1cac426883d0e221ef403980070901131e04784c6a19301ac19b80e4a18707cc04190c2a18f0e847e750c587523f8a861c119075240fa860c2dd001e068a85fc037013142f615683531ef63f3a85cc4e900be10b485c50bb80be42e624c8482a16f42dc0634fd79fae031a85bc72b208201d2834c05f007608ac83482dc8e631cc406350b580be0572859c63f095d3d862f28f60a1630bdc1a650af8e4e031a7e8cfd10511428685080c69067214441986b8a15b1aac1b550ab80be0aa401d8070a1530f5420250a7a0821e22852c0f1055a0c8c7f145258bca1492851c69f06d53f8e02f901f10061ddc143800f000a3f8a80fc05f0e321d1480f500ba0160a32850c72d0f5f20a43d7509f862e427635583669fcf031c7f38214a1370bd41b15099823207c404283d50752068c83f9097a0221d3284ac8030f05424e10383b8a11f07cc041908e8f7320f43dc47c38f661f0a848c6a706d5423e20281a30f62200c3a8508d80a60c44845c23104e51ca639480c69ec3031c2928f610e4d1cde39b8138a113410c108508780ae08bc139508380be03a48415085819a0d8a841c09500e642068208720a0ff04640ad42d787aa0b5a83ec5470b8a16ca7e2c06b1f8941ee19c8420a0f3021416b47a190a21e8283bc05f01e207ac108815b20eb40443b0507390521e02838c09520df1e0c4018724a0db040418b8362a0d702240808317206941a63c1801520cf200c3855065866e0a62387c70f0fcd3f1619b8fc4a0c7215c3fac8510fe94186808877e90872114421472f8e5e031a82fc7f1101e21723f0c8510fc13de63bd8f790699417614a83b8a0b714b435650598daa173c378505786ea0ffc1ed505581fe4002429c85510a63eb239bc737109e1c4a829c50101c941461c7824ea09f03f43864fc7819a034c7e3504d80c61cb43ba80c70cf60a3a825c2d91fe3031c7f8877ca09321343bd5047845a18841475045907a1dca821c761208320f438a503d80c60ab481e503f80c2031c80681628f3f21543cf503d807201c281dc84f0e3d40e67e5834ea06f040c81ac053015140960428063045a409416c87712067213c3be500ba0161dca818c063204940be0f481c5018e025c393884d0e39400e0768303069d1c36044804901511c063b787770e021c3438887c1200540b639580c6a007400c03a502b907a1ef2814c77710061f02813d005069d40961168288a04710b42bf8486a0430464804470980c203cc15b80c70e4e1cac38087090e221d0480fc0710006056a80ec04d1ec9406e04a834d0e3e40664278786a02f023c80ac4fd01c9404e80680c6a01340240635011907a1d02807c0f71f9940363a0900b907a1caa804c72d200f3dd40ad50058e1a1e32801c0070905400604481df1f8d3ffe030838f0796056c3cb873d909a1cf2382c0610e093ff6030803b01e23f2603880c71f921c427fdc8290e9d3f7e7ef876e9ff307c40ad4ff7909a1dba7fac84f0e951eee42687ba9fe7031c3a58ff1909e1ca27f7c75d04253fb6042832101ee3fa27ebcfd70e5d3fae03182ab050e08443b7884d0eb93fa610880c71fcf3f243ae41bb811606ea382c119018e1c9c394872b0e021c14384875d0e961d0410981a50b8a05727f2c74310521dd27f1c15b00e23f8639e8fdf909a1c427eec84f0e6d09f6046827c9fb708ac7ecc38f008a093a7ebc2871fab1c343bb4fd386860ef27e8c777018e1c34397427d867e0bba13ac275003a09f27e7c22d050d3f361a68fcb818e1e147e4c84d0e4d3f1e02880a89f8b08bc14c4fc38d961bbc7e0cf470dcd3efe00f8fbd806209ca7ddc04f1ea9107e28584dc837f022c0df441d883e037c20e4fb981c210827dbc51b1f093ed611c823b0d8d1c3e38788489f6705bc1de4fb18d9a1b9a7d7c19d03953eb636586f09f2f3e5c3cf479190a21e427d5c4b909c13ea608682249f4f1b6423d85808daf1b5c3784fa58bce1f8442888089f4715342d28fa1829615ca7cfc47b1e5920d641a86b89f3b14c435647598eb21f8e42287e28f4b1fe440787a49f371f7c3f9c8550fe53e663f98f9790aa20fa7cac10b06c53e4e2c087df0fd721543f54f91805a00bc3054f8f847e0d041764f8d867e0baa7c5c33d05d93e2622f84dc9f0f12e426e4f858dce3e0e2f3853f9086211440545358a6a034429f4f818a86158a7bfc01b005e11a27bec231061e0baa7aec4391eb93dee3b78f79909a1e123d4c84d0f513dde3df8f7590521d0a06ec0d701ba00ca11ac233046a1b1a2ccc5991ee701b4281848c891701b4281848a9ee3048c2af4f6f8d761b042cd47fb909a1fea7b6c0cb01b208927b5c9d307de2b027b4c0df04493d9e0338107058a01fa7b2c067059201fa7b1c10b06d13d8642687d69ebf0cec34d4f5d811e140c25f459f8b3e1af42cc4f5b9eb216627a8c08f08663d427acc4ff1eaf01b4218848c9eab019c084807e9ea7019c27f848c9ea3135427e84be9e9f13fc2454f4d84e209840194f4b86820bba7a4c23705d5204e42888129e8f20fc7a2c85510a53c562a8855300653a2e78a8eff0c423a2a7a1c237067a0a827a0c5c51e7f151c2d84f3d8a2a3ce279dc5170a362e5a79cc47b0939) (ReplayFast.packedGroup 6 0x323c079850fa07a1c44426877b05f60b62063c74321521d248928325018e143c6f08c4b19ce37946ea82ad01020be411682d9200e4442287c1f30a1e018c38a8c771a22385c07982ad006e071438fd08900e11c56041832507aa08b416e8715055a431a38ac32518a6448461a450f81060c9473a8c6d1c2234341ea80f3038a00dc17c8776818f44746f28d1102f2359c0e38e7518ee0ab4079806303e6020c01c8325207a1c443898715109a213c41e87270e3e1e24063809706a61324273869f0a1e441c75f511d864a021488e8de11896339c11680f3055a0be47bccf7905b144760428179064a07cc1ea9133045a0b743bf883d223944d661e81c7186944ce0428d0d1ac60be408b81c705b61d3c0d14749a1521d24892cde91cf61dce757808307aa0cbc11687728edf020c08b81c303451d2685487430e92379473a8c7703e61dbc70b91252263359c897c17d1d8144b6328912b8c0e00ca893c4db0a71449607981c3211240f23b7ce75055a03cc0318325011203fc0bc8d67074240f43888715109a20f43b78789050e0d3411482f51c86014c0f080a88e9342a43a18749224a449c6258dd5206e353c894c17d1c01449e1168085064a0f543b9c2dd0efe20f43b95125864a31b46f08e1101e607cc1ea8fcf1ac605f4751503783da0ab4079822d00c602141928089207a1c4438a884d107a1c9c3bd87610f12031c16c821504220d4c17a82f70a2607046ee90371bfd3f3e0e190c08e93021419290a90e861d241168179223a20f43bf82dd07aa312c6a791171fbe3f3a88ec3250ee71dcc7e7c063074243e47e7511781e640f23a4c0ff010a0c94854874318da378402f80f303e60f540bc8d63056e00e408b80710e2221343a4877b0346070481a50f381fe022418d80a8a15343cc6f48e7b1d5e0cbc3bec083045a0f5416e877d109e1eac0f983a1215143ce3a190f3222e05fc88e512382f6079288ece1701ee37940f9832507420aac4b2817b1ace070c7f582290592390a88bc325010a08b40bf911d222e339c6ea82f905b21df4427878705564442890c0ed05f207143c1511fa23e07140e18cc6a23f33e40e38d5c8f0702141ea82dd0f06200c392910b00060252888c325222144761168063064a445c6ea81ed01ee0e8488f51198ee620f48005117845a0214031832507aa0b743bf883d0ee60e8488b50c78efe20f43b98063064a431a888c0f7069943ee1d090faa21702140f983d52216068a879c3251cea378404281f307aa05fc70880f72032343417c81c505b61e0c40187250ea2448a80cc0f707aa07cc19280fd20320bd438681c121831d2c10850718bca3a923a5c0850ec61d7c414884f0f021d2c8605019864a0f5407b81f3010a0b6c3be884f0ebe05ec10881c31ac5401e80c877c8eef41c416d4743a1e61d0c7428ecb1d6a36bc6f7811903e20c8c03183a505563f3c80387748e871d0c6f48e7b1d5e36a404181f307aa0cbc11683a922211d0e3bb9121223237946d28d1101da1d0c70b81c520eb07cc83f907504211d0e08283a90e8544661928085045a447488c8d88a247025400181a2a23b08b40428063064a0ea489183a9045a0214031832507aa447416e512399ce0be416c911da23a1dfa890c3251cea37846ce8d0d010a07cc1ea811905f20b6c3c188030ea2068c0e281c71c2206146b14777a2021ddc6f28da5075203f43a1d07f0e8620a43ba8063064a0aac1438229203a390a88dc34d05ea0b241394777864a446c6c481f707521ddc89080f71ba944861d481f7045a018c19287771baa447e800911d907a1dcc88b5001810a03f43b0877f04220b640e082f50e191dde116808500c603f41558fcf0eee1dcc401883d0e8a1dfc0ad82d9022a0bd48008d4ea23708b4042832522330f5416e877f107a1dcc031832521ea445e1558fcea0ff07cc03183a920fd44068808de0a22b062c75151019b3a01840f98e7507aa03f41929115038240d4880877ea22b367408c806103e60f5404281a30e9a440641e874121ea41fa879d0f3220237ba889c031005e09ec7c48156a21f0084017848ca1e743cc73d8e7518da37846ce90f5220940d6042808905ba0b6c11582f5206a38ea882c1f3220942862ea85d32142103a879d0f5065e443c6258de91b1203cc15690f2a21f0cbc04181f3221e0f54116911185ba1df442787ab2151443e8878eae892701b4249510f865e07cc6d28c7722070ab4881510da0221eb2885c74f05b944262aa85c0a0e71a1437d474fa0e61d3a883c10d0a71441619282b701e642a480f87b190061ec2881c0f31fc543ee197806303e642a487d8fcea1f30aac87c51019d0a3b2c6478daf064603cc15690ff83e243f61d28fe2a1f71dcc41e87aca1f30abc64050f7a1ea16fc54450f587420e8c6ce50f383ee3f8a501c5cf14051f563d987d4a1e321343a450ef8a021382833c01520ce1dda876c11502b543ae017846e9fff04547ff50e9820e01fe033807e9ecf01347b350e783fe0392872c167025d438e11782769fe33fc416e4f4b811a3d2a865c06321951cb639680c6a133018c84c50e1821e13fc07250df854601fa86ec2cb00fd436e3dd8710a17b017c85e50d980d6124286bd0750429435621690b2a1a7017c1578071000a0a1a805d00b018d43461948fcea19f043c86647cd909e)) (q (ReplayFast.packedGroup 6 0x4284721817b03ca0b2448450a5901a179a850c323054a422607680410606406a182c7990556031c3cc867b1bca0efc1db817f06091eae0868536860b34441db8c77060a071c0bc8d66860b00dc0768323060a406a33dc79906460efc063839b045a19ec67382f90f560b6233dc22d064619ec3d5c77f208a0aac1434773a08a3fe233dc2dd05b20f5417c8d1e877f1e641df867b1d961dcc6f4467b877e1e64063839b0f56379463b867b1c2e20b4834d03d2262369233dc0f3055a3ad40f9808306460224031839b076e01a40b381791ace445c38887191fee1ea44079005050e0a3420684e706a6089c11486e90cf61a7c7218ec500a644b434950379c86406602981e121e53fae17a82728f571e641df80c707363fac3d58c8f1bde3884416850f0eef1ddc6d747ab845a0c8c1cd9019055a312c1ea906505ba40cc3d55019845a0c8c1cd8ff90ee240cc16e83d51896375481b882d1a9e44a46c44feb845a0c8c1cd8feb191e0ab47fc87711faa40cc38c82d905ea415488b8d6c9fd70e6c87c822d06463fe43b88fd520661c6416e82d907aa0bd46259055222e353a1dfc799018e0e6c1df8ecb1bd23abc19583d503e608b43a1d08905b90efe1df8799018e0e6c3a190191c2e0aac07b8de503d20c8c024817b1ace070c08b8feb0422089c00282290ec21d947218739200a04e41c4911aa0330c8c11690191bde37540f680f7055644647fc501985564062814c1172019406611683231ff21dc481982dd05b20f5417a8e21209e07a40e08fea877f031c0bf83b7876e1afc1df4fcfa052120a3ccc0c7073637847428e751cf60f5419587991a1a0be416d87810f5e41923cccde11d0a07cc73a832b07aa39ec063839b0112406463680f3220a367403490a11c2210147e787ad0f56358c3cc903300a2047416e82db044e003c11582f50066423c71d81c1206a02c4081906907120adc1e550a19bc244146ce80f303e60cac1ea81791ac60adc01c840500e241043d650898f021ebc20250199bc23a1473a8e7b220240640bf8e109f9f07a47e7508383f642827f5c0f71fd51c160fa87049ef30c847bc478386561e0a834c01f2225406e040901a9fa3018c7e8500b80c6402a826c331209940be075902ea08f03c48695025810a41a2811c32321791c0603287009ffb07ac7fe4f7388723dca806c32b22150b5e04282d68a4b13b42924855864a0d4a428c0872165213e04390d4909b13ec8064845865e430a41ec065208d20ee279902290730204841483783d643b241ac06d21b920c603690e0905f07ac85a482d83d64292415c4eb217520a604090be90470ca4812407580be01d2038c05f00e101de02f807680e7017c039407980be01e20d1c08303450a1e03182868133020404c409b8102026a16cc08505b1069604181a48353020c0d4448380ca120a04ac081012912ae04384aa89030194240448780ca121a242c0650909069e04181a68517018c145428f80c60a3a144c06305110a36031828c82c701840b1415d80c205720afc06102bd0586030816082b701840ad44a9810e12a2256c0870959025e040809685bb021416e44af810e12ba16dc08505b5207642288349037211440d47ef908a1fba3e3c8450f8d1d5e42887568e0f20f43834799907a1e623b5c83d0ed51ce641e8738901f213485746ff909a1bfa3e5c84d10451ed642687ca82371ed408d47a78f6a1e9a3cac7b50f291d6e3da875a901b203c40647f9901e1fe23f8c80f0fe11f9e40787e6885f20bc2174817905e20723e4c82f0f91205641788148e17215438547b390aa205a334c7b30cd120863d9882c900b1ecc40247dd8f661f72401c80310551e76401879c8edb200c3b64801905220023cdc8290f351d8e41487628e07213c3814769909e1da235cc83b0d711ede41c86b88e6720dc35c470b90621ae2334c8210cd110be3db842e82371ccc08d40158e160052383c70700291c0e38180148dff1bfc00a471f81e2017c38f506587aa07cc1958404a07b017c0f480f3055a00e40e1871e9ff3018c8684f8f823201847fc476f83d21dba7c6c4ff21b13e2e03590649efb02347c74f4f811a3e2a7a4c08d1f193d0e0468f7c8f1b016c7b2477b80da3d3a25fc08f097d02c604480b0815b0224056429980d60a62260c08f0981131604784c4854301ac150429d80d60a7214dc06b05350a7e035829e85e7023417942eb811a0baa176c08d05d90bbe04682ee8e9302347a442f1811a0bc2246c06d091905de03481768157022405540a9811202a2057c089015d06e604581b8836f022c0db41bd811606f2247c06d091d12460368490891710e4245474182124072386c06b1e85174e02480fd00ce437c6f080fd1cea174c17a81e10e19174e07e8e7b064202147bc85d30456070471d831b0e191c561a390528ba704640f88061069a3f343c4878d107a200c3a0875102ba06942e98ea4818f1d0c0638e851d9637bc75a8323010608b438a8e2101ee1d2468f82f905563de23a4cecb0e2a38846f78eb50e92323c28787779ada05f4782450f81ee08b404183230a1d1d2676587151c4203dc6f781e91d6a08b4041832301fa01240bd8d6d0556070c108876310521e0416c82f505ee1c3472b872787ea0b2413a827312f6181432847159bde05e46b68eb5045a020c765832302fe) (q (ReplayFast.packedGroup 6 0x45b61569130a07b0c8c8b14d7f855a42ec0f480f7045a0214031903d1ef2358417a805322da040c6bd8d7f22d303dc2f29168a2db02a405681c11fda1c7c8b6803d09b635ca8b2c2ab03d244c46218069040e45940e18c3d02fa329a8b4d1690429451e8a38ff8a2cb0aac04480f70646018c7f6821109ce1d843b29045200a40c41a9867319560d1c0728103195213b465250c79e6613ec7984727802a174c06391870e4e4624155804903d203dc116832300c6431c0bd82f505ee36548278fed0292400410884e7208a1d94818900506a61a7c3398dc7068e459434b51898ba60aac89885d2a30f00542e981c1209e0bd415590c6a30b40448c1c3a51f1d1c9e07e85d305561c9a876c2fd21d9460630a86c6a2ff0dcc1ec51558d3e18ca23fc22d00c601c4388873d1fee203c37f882f2062139c213857908fe45522e9cde10ba639d28bec103065208b40318035007a3b4c26d80ad05ea0b64411877f206641043948f5900f211e476c517b807207a404180f50652018c038871122ea203a8bcc03108d545de40787310e221f0c03a8007090145d62768ee4a2e715fc0b1517181ca0d1c773516f89da3b0a7b2c7a70d711d7e1a3869a8e4f00542e9875f218e0bdc3a087270306399a3afc22d009207a40318f6505ea02a405681c109ba3fb43c6822d1eca0bdc07b875f09da39a2863c0f7218d3d9607b8f64a12f17342e3815d212e06928b6cd7b09da35fa8b5c4ed195145a606680cf0642456c3ae51678736106a64ccc990835459632886010c1209ea00ac5d30556005285ac431092538b63a08d029afb0bd405640158ba608b4190801501e638b46be90b519f1458e388915b845a458a6bece2d002a03cc2e9822d064235f40bc9145216b0be401b90b49afb00542e9913105f608b419082d90efe41046be5155892634ba716d1550ba638b48ad51639fee41248b0c28722020b72716d1311b1e05f4716515f85ea45760f180a88e9f068c3a782dca2b7455400a85d3045a0c846ae91170e22412417d82d8a2ab00548aa85d2a2b3410403a51578a0e3d5a8aad01922a935f688b8d7d030235026bed1171af9455685d9153a26236540c08e668ebf35ec3af8e64a2a31dcc3bf514f883a106c36f8c99868e1bd200ac5d3002a03b464c8cf9186a45360bf9144a28705e46634c99802a03ec2e98c9918a638ac8a1914b8e82383a8a1d1311d96363c0bd8d5c9933174c64c9019228545263408caaa287450c8948c3ca2873b2c62e4c99830a174c80c8c98a27f44c46e04c9982fe1c9e8988d951d96350200ac5d3045a0c84393801519f2314c17c82d9212a1c9489f8cf9223e44f46ae4015845a018c1908085228630d417c882305b21dfc84a90110e4a45240bc8c4303e204640ae872f0af211fc2738c9f0926109c2188015008632628a4cc35226a44f461e5143830a450a8a3c7750f360f2a8a1c17f228a0be48a15145a262335a8a1c22d06420b6484a87252262350466b9141807e071c04a513d807e0252393c5d30e4e44f4629913f82f644ea89ec185225305e48988c428e4f44a462980491aba3b2c707913d0e4e413a89ecd5d1d960c6c707513ba262363a3afc22d06420bdc3af82d8a25344a461e8ecb2032317289cc1e101511d7e11683210efe40cc3c3834f0ed61d7a894d129226f0bd40f0904ea2673504898c3a5225b3fe47f28f8ea253174c863c22d1ecb02147bc475f808a197412945d38ba638447b2875f218d449e3f887b68ebf0a8c1588e3b009a03dc0f48321223a34340e282110ebe40ec81982f92243025400282d8a23b03f403f51018736406e1e8841a9ecb174c70880f71eca31b480d805f01ee07a4190808521a238ec029911b1ac6447417a9121007a3a4488081c10152040c750910b00f21c4438b8719101e1d8c80282150a260d4a880c05f01ee0c847f6821109ce1d843b2900506a61a7c8809125a08201e2880c05322164402890c05f01ee0c8404280710e3e1c4438b87190382203c3b19005015208541a981030a263a8288ec321010a0d347bc8789000a42ca88dc1e9038600e438f51198206444e26d80aca21712647518e99220f15bc882c619086211b2880cea10206449a879c22b007642d27b2c5d31c2203dc7b2901b9a1a071417c8321010a406c0028f78a1db0104115809521c341bc16c4f659c2203dc07e804921a23d9471d50df85ea437605687410f1a137286ac2f50382413a868c08505ee43422e9c5d31a1a0be407690d5218e06146b181c7022e00fc04a87210e7240440bf8d9d21b33e3c1e18138a1ab343407682f90642434c6b181c7007e406a869c1871d4543461158f78a18f0adc63650c3886e10d436350bf89f63a9285ec0711fc23e3a2e9c5d318da0adc2e98c6d2176406471d50bb81e60c8401d82f7045642d616c877f2167410403850af8dbe1bd22e9d0af0562174a857c1851ac63b2c2e9ce3b02fe36742e980fb0e823a82854c6e90d023a9a765c32105ee1e6602283bf84560e3c16c824f060b1dac3bf40c7818e1e641df83051d9637a47578d15045a42a470d81c501d61e0e1808782a1533b2c116867b1ad20cac1ea839b05ba1dfc8228287030a43e233dc1c720510c161df8799018e0c1433d8de51d6a344470b81f3038a0edc15590a918ee00dc38f50a98556344470b8de5038a) (ReplayFast.packedGroup 6 0x7043394e1b818e31b422380150ce741ac15a8e3a888f00540808089018e31b46f08e75088e384407886731ad23a1419c8e1b007600e471d8d6303c641aa70dc0f103d2017c04180710e221c5c820873d21e21d8c1098e1b1b3a046441781a50b8a3a9270dc069040e0394273902d065a3a9c38a90711d4135a6640871100e2000c002900c99030f5419590f120923b9c00782dc8ce704040e081c31ac60144225c3190151111e00a8101018e31b473a8de11c36111c74283390402406471d803b089602dc07a8ea10ce6077c6408d628ce735a4112444b80e21c4c7ee844b03be358c08b8672888f31b422381df1ac6045c01c900d1dce089c115874d1c761ce4029831702720e2416382729dcf0f540f981a29c37005408080c718da39d46f081c120d638ec2238e850402089422580f51d4235a62f68ea2889700ec115805f00e2112c3a8d0d31ac5112e38987691fba1c440418117071e1bfc1278255027a0bd42258750888f31b48358e3b0076040419583d5206a1dfc82080771ad240d43bf876b007608ac08b838f077e409412a82f5088e1d4605480551d21031e00a8e75020e031c7738d0d1bc21d4470881c501d63b4c74283391c3603ac15190ed065a42447534ed386560f5476947519a1a0a8c0838e75030a358c08b803f038e1d44742833904020d8c1b582f50d3e05fc6ce81f11fd61c843a68825012a068c05b80b901de0f4475084210d5242a27f5c1170e72404486c4751838e00fc08b832b07aa07cc33d81a3044e08ac3a687511c761ce484a804d02720b6c1c48fea9dcf031c15180150e77041c024807e818f378473a91151c22031c68680150e76386a43bc02910c221dc0a48fed04f11cee07581c503d2010417e80950e471c8c3b18210818f00546f08e75222a3844063873b1d093b860f1904e99030efc17a86ab06d11cee8348e3b1dc23b9c640822b022e01141c787270e6a1cec878876d0ede0b441275069867237a2773c3391902041c02283bf05ea0b2c1b14ee1838632066b181891d450c1611582d9060a094a063c32b07aa031c68681c501d63b4a063c3d50656041c77080c71ac605ec6ce90f50232423a063c04907aa045c3b78c81201a1d3471d8227000a1ce416280c69dc30f5419581c1038640d46b18ed98f0205ec3d790f520c93b4e0f490c09d5f00fc8344e4f8d0e039270dcf671c7537a6162906c9b5344dc1df4d699ac6345618c9054990308ac1958117008a403486a83be818f04e418b838904e5005600a8de901063abc73d832900c6031c8838c8121f244c46d482071c9e386c0f480f11ad2345401b81c500e21c443898717101e40ec3b1915b09ce025c10980cf0992178c28685371dc135a676981031dc245ec6b4817d1dc53b4e04480f103d2081c03480830652018c7698ed922d2203c388807100f245f424c8ee09da7022407881e901060ca40318ed31dc245f438a80711dce1c448b6880e9da703c40f4820701060ca4031917b22ea35a4397811d1faa3fe41cd8ed302ed3b9608e81769c9f3abc8988da90652393c07380b901ea03a47708d1501121c547738ee51db245c6310882320621de441086610cfd3b9627f84911da7163c7714e4f845a020c19480631dca345401b80710e221c4c824903b1fba0b6417e81791c9e35a408b81c70dfe04ec04b84270ac213242248ed322df016c2344ee5840e01a4116832900c63b9407f8089010607d48b784e709f645c28b7c729101e40cc38882d900e20bd401c90551ad145b627d8ee48e2b081c0348714a20f005473d8eaf065237a48838e1b22de0a9c72787411dc245d407c81e90106018c8169011230645b28b7c0151d5e39ec6f4913122db36a40c18ee2a2d3139c27c9170a20f005473d8105220e0a8c1538e4f22cb013403f5107802a3abc73d8de9226205fc6d4506985fa0efa393c0450ce70e3c09c45d3a18611b200ac5d3002a37943398e170e4e31dc19182ab01ee43fc8344d7d89b635f2393cde51c2e0c8c1558727230636940c18ec08e4f07a407b87450e7a40143ae834d04220bd40e081c5209e3442339c5d3002a0aac6f283230e4e03ec0798ebf18ee19cc17d8f8f0e8a3f54143822921771d0472147278ba600546f28727055631dc19190ff207b36940c08ec0885f10bc3994fed8c02194275dc08300c600d4028805300aa01c46b38e431d761c4c08b8229071e3f743b48703027a3de622582549d97025409c87390e411c9e2e980150556379419186730e4e07c417d4727830a359c08b808300c63b2c14382291c863de481690110e4d3de68b787411d7d3b2e3ba8f750e4f056c17d4673874a0bee0bf8da4802b174c116801505f203b404282ab1ef100562e98015055608b407b808505f63de2287c77f074a1dca00ac01519ce37542e982ab0ce6312c85d850e8ce706146a782ab1d96143e80c8ddc802b174c06380150e4e0aac8a28673186a143c797ccc702fa34d2339c2ab228a081c0f4820b0ce635fe0bd911e8ce70aac07b832300c63fb410887610eca1d74822900520620d4c3398d39068e456a393c0150ba6031c3939165055a07a407b822d010a42ec6bf805122da3de417a915d019e03340818f2f207a45a40388079007a1264883817d1e61441e6ca8db91b76441c6e14f2f9b8205f4797515d80a245728c3d0430425)))) (q (q (ReplayFast.packedGroup 6 0xda2640c0e509ce1d9241bc1e903e2363a205c17f08151e661f884208ecb0ca4116808500c640b43979045212a4582205c20106720ca420581c10e96335c0ef90191a82365408b82a70e4e456c39a474b84020ce4194822d03e204643a783d108360e6c896874b1f1d102e1008339065206142058cd71a8241ac8278d9505ea0a9c3cc440b865208b403181f1081645148c1874b85461cfc1b1903305ea0b62205c067010a022482780e505ea139c82541a7818e0ca4116808500c600540d381070202042c0878c4b191e314c61a8839194a0f540e2874b0e9e0b746408213000640cc38e87290a1a025a0d3c0c7065208b40428063002a069c6f78c4b081637540f68d3919ce20dc6c48ea1074208443b2875d0ec61ec4407840d09ce1ba48268e050d4e3d7a750c1c902f6353a41bcd3919ce102c6ea832900c60ea47508d4f039220dc39f903b20660c048904ea183123802748c329045a0bf416c877f208a38447fc4d39881637540f68329045a012480090451a72377418b90dc9b3b0ca41168063106e011408a873f0e8a3f748198fd502720b641238ff89a730e8469c440b8816367474280490742077c6a781c1065208b40fb811502b61cfc7ee90330e4e0b6486f8ddc8817102c6cecce71b3a3a160bf8d889b3b0ea40fb87838f06358e0c28d4e8f070ca4116808500c600fc08a815b0e7e1d147ba87031faa1cb4213828f09ce11f42468df888170ca4116906b209e377417a82a705b20e848a841a7818e08b400a81a70816358c6ce8783191d367619490ed1b3a3d9c72b4d9d845a19ec84c8e8502f63a426b1c091065208b40e2911f18a638841ea82dd0efe404483f817b1b1d102e1168ca90816323c33d90991b39102e19490ed0816395c026817f1d41102e116867b2132102a654c091065208b40e38781191e44d41ea82dd0efe404483f817918851e063c081851ad91e06194822d07aa0b743bf901120fe102e0bf81851a81069e0638329045a0214031840b1ac620e47538c8f18a60f543a582dd04261e048198ffb0e52069c2e38ca89d4f3a9c68f8ed319f13a9e00a80491d4b0b2c03f4ea19cea36ba74cc33b20d93a467698d5c9d0b3b4c6c74d638816031c1168d63191e403484c81171b3b310c0bc8c3c9ac7102c0638d631a3e42646ce4d6383c2358a73ad1311c230a8c03f4d0da02205fc3a14447845a403484c811702fe3502205c015018e0ca4116808500c6111c70888391a1a323c1ea82dd0f0240cc3d7872909ce32a427684fb194a32ac354869b0dd2102a686c329045a34340e08329045a413c17a82d90efe404473a8e21038635b40bd87429ceb070482782f5009201fc116832905b21dfc82282a31c770e847fc4e11888e07040638329045a02140318d63191e30d41ea81f301120b743bf903320221ca483f84e71886378603490e69ac7031c194822d002a358c68f83d505ba1dfc808907f1b3b05fc66b4d63865208b4835904f05ea0b643bf9011208a05fc3a1907f21ea365469cc2a71ff11d0e8c18dae888f070406380150e86111c61a8d3786321d42223c329045a111c686cd1f223e0f5416e877f202241fc0bd8cd6888f0704223483983e607a471047518382413c0548c5300a2070c61e4743802a0cec194822d010a018c3a18c8f195632a41ea81f309f63fc23a1c01506760ca4042806302fe0edc2238d1f1a7234dc66b83d521ea43dc27d90831089111e827804906aa01fa168c3d503e60e843a140c7802a378473a80c718da111c68680370ea20ce477382d11ac603440878ea11b3a0c0441c4d9d893612647488f571d31358e1968ea701d200dc812871320760c0404a42d1802a378473a80c718da111c68682d11c2207a477380e9006e017c04190ed1c76358c0878ea11b3a01cc38887130e2e203c81d8763012e14341094d9d81d200dc02f849b09323a4474c805b0c3210c4752846b0e3a132404b4d63802a37840638c6d088e34343a88ee701d20b4470881e9006e017c0418d630e221c4c38b880f20761d8c2738097042613242f1850d0a6e3a826b1c1e91dce0ce4074803700be020c038902505463a9c1b182f5012a1c7485f880e85a300546f08e75018e31b42238d0d0ea23b9c19c80e9006e042c6b18e8501820cb475390250e221c4c878903b012a0b440d1811902f23672742c0151cea031c2238d0d1d0a1d426b1c10b1bc231b4773833901d200dc6b181171d0a03041968ea71fd6409603882a321213a166f08e8518d93a96041880f09da3a927f5c7110e2643c481d81a305a20252742c10b1dce0ce4074803721da38ec74287132076025417a86729d0b042c03882a31c351d460638c6d088e343407480371cea378400a8e8506560f540f98feb21da32046b4874b1c761c7438882a3012a025c03982f5099240946b190351d421d440878e110426178c1b1907181c614da81ac0570936442c74847519bc239d42238d0d018e31b401b8e851fd60cac07490ed1c7635a41518c810e3a025c3888073012a0bd43a8902599021cd408b867b027204ec1138389089a09cc02d8e909fd737842238d0d1dcf07140e387511c21386e18a83628ce70b1c1b14447818e31b400a8447054619cc19c82b520da38ea339cde11cea386c7088e850ce6031c63680f11da5386e0f08e1a8ce7111c00a80c718da) (q (ReplayFast.packedGroup 6 0x84e1578213067211fc13a80cd08160ff401b80391e5d0ff619483fc88170ca48a2803707fb458c0384275845a0ca428782d905ea0ce413a871107fa081c8ad43fd85ea102c339903484eb01c41fe803d006e00e46948cc7058e18641cb827488ff084c23ec339065208048ad871100e200dc01c91432289102e194808500760bf466b8cf9023211fa1fed0ab00e200dc681421384260abc19c808902020ca4031808507fa1c4440784e7085e08b482482d905ea0b741e88ff70e7a3fe41cd847d0816446c753440b8672102c20d447da1fe363a217c069040e0392205c1e31f8d0ff615790ab02020ce4205906d01120ff2205c2c70202022419c83fda06a01a41038c8084270ce4194820107fa1c448ad82a904250ff6100810101120ce485582130eca139c072806907af406481a421382020ca4116808500c60a8c836836306d60bd435586a705b239943c68e6a8337010c0cd8015018e084c6f782af19ce00dc03887111fee38ea109cdef04260abc0f68dd507ae1c4485580711bba00e483581df1a9d0f5e194822d1fee41247fc83fd05b9084e6f782131baa0abc0808329045a0e847fc87710eea3f5481987630e320b64108807105ea070401a80a8842737bc194822d055e0e847fc87711faa40cc38c82d900e20bd401c90551a9d069e36f86f88337010c06380150336040408581a71c420abc898911b0eed069e41c8329045a0f5416e82af0a1d066e02180c7055e066a0cfccd70cf635020cdc043018e0ca4116808500c60054205821303e620e40d38d1f006e01c43888713209240ec7ee82dd05b2066c0cf82fd02f2025c37f8e571ada1324213813b0ac211248b78ef0834f07cc41c8329045a069c82a8d6d022e00e403887110e2641247ee82dd03361c9c80c8e5684270054063804308160ca4116808500c611f428782dd07aa0f5c68f803700e21c4438987171fee203c81d8fdd0ec63fe481884e70db610bc6b681791c42071404b82130992178c2868f030d5614ea217d0f1085d143e194808500c61dfc8199041208a1ca403880792062139c01e803708f234a47ab8d2e88fb0054063804308160ca423e81a70a1e388488d915d1ad9143e04480690652021403181ff20aa35b401c80710e22203c27380e506763c2427d8f0688fb0ca4116808500c60f546b482dd03821dfc819906b2082411439490ab00e201e481884e7007a11e472e8f571cbd10be08b81c70dfe069404b813b0bfe11f42a48449085d102e194822d0a1e36bc1ea8d6905ba07043bf9041215601c46ca80370815143e19490fe881741ac66b41a785ea0c5c8798e568087031c00a81a70086312c287840b1b12081c0838339065208b4165836305ea0b643bf90451ff20e6c3c1c3ef08351c8e34786f48817143c20545cd874a056a287c2a71ece3772205c40b03f2380a205c329010a018c205850f1baa0e947fc87751faa3dd43b1872f02c2084c2e68e028a1f041c033833904021d9427380e50112339c1d287828817041c19c8329045a07042058ce70e4608046ea81c91a9e012c28747238382102c673810700ce0ce4194822d0eca139c07280190a1f0e947fc8e910ee2377481982c52001102e194822d209e0bd428782d880870ce4194822d010a018c02180cd020e042c0878c53194a07a420582a322d61ca4397903310060b7416c83d105ea10841b286e90d3e1a9c8a4440b83d245ac3b2404386720ca4116808500c6010c3918c5303d2102c151836306d60bd435386ab05b232ac652878da06613bc394440b80861c8c62981e90652102c621820700d20ce43c68c35038a43b46408c5d00320b1c430478d83d23b4a391c04308161c166218181194d102e19c8329045a021403181f1230644c439f8f75054640cc39682d905ea0d9c35386ab195613bc652404386720ca420580911c0a010c38290ed0f1a05ec39181e91ece383a391c32921da3d9c1518e0f1ac200fc391909b01291e361038339106e383c0f4878c906f019c162804d02f621840f280e512160c541b386870c9d1e36103806706724092382c0911afd010e7028329010a018c41b8e7521da1c146c78d951b8a1e343a08db91b82010c26884ed205d1c167b38119065202147078e6923061c1484b873d1fdd21de00c807e90c3218443b81e4a06b44c46ca4e758122071488f8d8f009639d2702c17f06720ca41168e05054606141b182f505b21dfc84a90110e4a4504753d1831a81381610083390652456c38e8d3721da1d2c6ca82c5030a0d8c6a082f5227934de0e381852265102e2058d371d4e38142058ea719f207a41038067067235fc812cc8102f6079416588609dcf1a143274ea7840e019c19c8329045a0214031808901ca139c77382a31d4e07a439790952003426c16c4ee79dce3fae0f481f51c5d3b9e033820706723b4e0448c809a6f34dc8a28e05854e3d9c6814d37906e34dc7028ed320d2371a769cea70652021476987050232425c10991850ec13b4e15390691cd13a9e8348ea1854e383a702c329045a07043a8906b05ea0b643bf90112306371e1538d949a6f20dc19c8329045a02140318d372262363c6e28e05205a1cbc3969045212a200c3b18ff905ba0b64109839b07a20bd42f2841d06d244fc374869f0d521a046e34e059b8a0ce427d84ed1b8e44fc3548d398632) (ReplayFast.packedGroup 6 0x1dc818847705a2389a09dc09b018e0abc021809b01ea02cc05b80c70276066c22581811e09066e0cd811700720c5c8988dae862f08b403183d505ba1dfc8209011208a1c1c03b907f2062109c23b8dbb05a313fc246419b9ada0c5c6a0413b845a19cc781409b808602d406380150136312c09d8def06720b4467380ef01d637fc6ea84471ac6066c1d28e8485a3067c09d8def009202dc6a784490cf6375407c8dff027637bc8348ddd1a9e01140448339016e039c1df82f5209e0b440e0842f1b120e946ce4449a0d2377402282a71b5104ee09d844919ce03ac0c28dd48893067c09d419b9ff21dd47ba817f1b1204540ad413b9a9e3d9c6ee83a1071e0a9c8a3409b8086031c00a819b0672026c392813b186a03bc652844701361c9409d8c3501d644a4629413b82760614224413b830a05ec09d47398a9a15c2392c09b0672039c0cf87250e760a9c6528c5d01f24064629472580a2022419c80e72262310c103817918a603e46528715106232ac64f87058c42457c411467b81ce38420cfc3191dc1026e19c822d016a02dc0cf809b187a44d461a811701de03ac3a78ca518a60f44100841b08420e6c3748705208a3fe4223c2a308f9026e19c80b701ce026c88f8447089204ec10388370cf603ac681804505fe0efa33dccf91d5e383a224c4490cf603ac1538e2c8cf70a9c8a54449889203ac07c8d32889333e40778e2a82774514075913a813705fc19c822d016602dc07380630cf60a8c1b182f505b21dfc84a873920221c9475381170ea203bc0e3803f0e9604ec383809b1b8211247dd8db88ea3460c66b467b816e039c8a28d370e9635047578f671b29067e19c80b9016e039c044819f0cf6314c07c8ca50e7644c462182070e2a20c46559171193d1cee15182a7213e3172382c0b9016e039c3bf882505b20bd41b4869f0d52452233dd01918ba0a9c898870488ff20743fb85b085a3012419c80ad0a520da20cfc04901ce3a920cdc043018e066c168819f0cf611fc61a80eb18a5067e0cd80c7045a010c05b819f00a2039c23f8e11226205ec6d7447f845a02dc1ea8ed905b90b460cd80c7045a010c05b8185033f0b44647419b818e08b402180b3016e039c00a819b08fe067c39d877d1ada388408b80f91e063d9c72b82a7009208b40318045077e1c9c17a8735015a1bfc26d84271de23d4c2148ef88e77111c08b900d0cf7347c0758e20888f35740758cc6833f031c1168015008602dc0cd847f088e05fc0cf444b845a19ca0cfc44b033e03bc6d78f0322620a9c3a08e56888f08b42238d0d0efe44dc16c447f991e40a461e419f845a42640cf444b9a3e426466b419b8382066c225911f20d611fc0e18ea088ff0a9c6b0444b83360704654844b08fe05fc61a447fa0d605fc1538c5c889708b423f844b045a41ac82782f505b21dfc808874320fe371a225cd1f0896335a23fc22d191e310c225c3d520fe418416e419b838219ec2258ca9033641ac8a6444b845a19cc23f419b8cf60704654819b02fe112a33dc22d191e19ce1ea83a122a20b72225d03508964514022904f0a770bd41df447f9ada070c710444b991e310c18bc3a92259066e3c08c3c812f1a2c37a404380860054063819b08fe025c6b38de5055e0c5c688803700e21c4439e9183225e369218bc0971ace078c1578de502023aec2254097855e379401c80710e2640ec29d8317012e344218bcde5055e00e403887131fba14ec1098e430e221cf48c18da5040e410419c808300c60224080906b062e40642178e1709ce07a4816833106d21e643458ec48a770abc01c80710e261da40e081c71a22040475d906b0152390c17a822920a111fe0cd80431bca031c00a8eb5065e07cc15783a121fe09d46d28e43058e11fc19782af074209d4721803900e21c443898ff720760a1c113853b1a22071c04b453b855e00e403887131fba045c75d831720d609cc0e08389027111fe6b3847f1a2200dc0388713207614ec04bc0950cce025a29dc1c502f2385a23fc32f055e0e8413a8e43062e41ac82a81c11c2e1c7c10880050ec241141434275845242ac7ef82868337010c063801518ee066c13a833918ee041c6f2847f1a220b2c1b1853b07ee242229dc1c7038a359c0c28e168a1f141c246447f88fe1cec63b447f859631da0cdc015008631dc063819b04eb0a9c180419b80863ad400a8c77020e3794063827508fe066c72182c51c3511fe0218d111d6a031c00a83a11bca0cec762847f1c860b142868e17038a41d448491231b491436162817f076e193c4b3447f83e60cbc041806304520a1c7ea872f09f63b0a13acc771d6a379413a819b1bd2390a13acc7704ea0c067b38e4284eb31dc02483a1065e041c11482870ee21dd47ee8f7520fe369403f817f02f60d546b387510427045c393419b87420cbc11482870eea3dd43cd907f079636941c7817b1acd010e06380150086066c109827519ce0abc180447d821e42b2180c037065208b4038871120920c0416c4275855e084c13a847d0e2242ac0388ddd007241ac0f18d4e88fb079c19c840b8652456a13ac10101120ce413a871121563774163906c84eb0ca404280631fee203c7fc84e7074a10bc6c44213855e084c0fa81e91c5e11f410981f504ea3fac80c8e6887fb4064732427583ce0ce419491632155))) (q (ReplayFast.packedGroup 6 0x37c471181c51a45397e047808b2211397646b83f5112a0f144424e578e1e1592721c08f011213826a4c6850d5933866a481c919c138c60e181c5198138be0e38cfa9c5b0cf411b829a9c573f840ad4e27866e08bc15c829a9c4b01540564e218d5e1ad42c04e1b82de15342cd4e17847a08fc3634e0f810a0c843974e05845e0af414d4e0383ba0c4c05846ff80c608a437f4e018c4212126ffc1190f7937e669784c69bef021c279880e9be703b407b8c2c9bdf0aa4114824e9bd308141f481b69bcb1b4c3774ddd8216375610080e49b8f141c2484dc58d5613fc29c4dc1866a0c246ddc23105d536e61008d9490a7214c41f4da980d236a26dac4cd0996330a224c449090136be83185b29b5301b42cf4da58a0e1bd26cec10d01fe332229dc4eb093214ec2424d6586460c9c6b24d958672106a6c7d08101293636046833f01c9362608a811919691ef603087bc9b0f016c0194d8186420d3480390789aff0c8411582f705b135f607180d11aeb0a6c00e807e9ae71a8c1a94d6d840604940bb4d6983d6404c0b04d67840a0fa419f841a86db0fa47a4436586da033c1b24d6385a619bc75c4d619e8e1bc26aec5390be5353e1d18d9e9a83150c2b24d398bf61c2a699c5431a6534de406885c9a6741642b287e310b134be2aa85bc9a53047c0db4d1f8a9e15c2238c3411e85119e233801f08e1345608180ac9a1b015426c843308d1340e2e485e899f3153c2b94ce78a9e15d266bc6a50c9532ae2a7845f0ae932a61348398994b05bc64fc6e30b41323e1bb8c3c99031b8c1dd4c778a9a15ca62ec3770731314e25c85c09897117c30d4c438a5a17da61ec6e302de0eea61ac6010c95259e25c85ba92171f842e788619012179a41cc545106f1fdc3f1856490630cfc210415382a615d2412c6050c0600ca411c54f0b75207635e85ba86bf0d5c1af479b8d1a1a2c07282190f1b14cc2f942218d1a039210cc221043203923c0c3470d2d1df635e8777840a1be23b7c37307b91d4628286968e9f15142db474b80c61f048158fd5205a002c1444743810e13d4407473b811203fc0724735803609ca399c6270e4f205c399472580aa02aa207c3d5081d1c1626184c70e0710cc272467b8e0607c433d47038e06361c0fc8df28e0707dc0f981fb1b1919ee0fa81f31b6919ce07a80e901e6345a2ffc4830a77436c03a450d80c215fc41d8f7702c511de1928404889700f424b84830893436c03944479dba125c76b43fd809202aa1ecc33b0d520f5e2808696877f080c09281b6862f1b7c37b4301858e427217dc3a302b50b1635383688427041c0278ea4834707dc1d4815a833f15542dd419b823e07f40e981b6827706dc0dd812d0b7504e63888074818f020c031832f03e63f5a059c6092255026e37086f480ef10f421d86c6808b1f0c2404043810a0cac1ea8ff0802b0054063804301ce02dc03b804518ee03c407a80e91c2e3afc6888de5206e026c19c86ab1a71026e15482291d6a40f41d4907f1fca0a1a022c077008602cc05a80b7018e005404d8e17008a03ac0cf8d10808b385c6f280631ace3d9c08b81c31c8608a402282130e6a43c47fb86ff0ede06942a482a704520a1c14485ff06ea0e841d38f6507b1026e0c280c7008601dc04d8d1101de3afc09d8de5016a02dc00a8d67038e04e419c82010602045c11482130e6a43c47fb81a322020a1a09dc2a7217504e603b8de5013634446b381c7007e010c05b80c7002a0bec75a8117075241fc39f87451fba3f5409c82870712089c1148e43058a013418a82728137061400a80c7008601dc04d8de5016e359c0cd90691c8601141c781e1045205fc8278da505ea04ec8c1409b854e026c721419b9d6a0e846b3819b03820c5c721822904260a1c7fb8734862f0b1474c850c833705fc835904f1b4a390c17a907f045201141c7813b849e1db43a2409b83c241aa03bc043016a02dc0638015013603c407a80e9027637546ff8ce700ee34546a74077855e022401c819b06720804418915b1bf21c4403b84971bee380435584db0bda14d20cdcdef033636240c08e0083370ea408a8ff91fca056a09dc043013603a407a80f1016e031c00a813b19f234cc0cd8d1f0672111c8a281811a69066e157844a8277010c04d80f501e2039c0638015011204ec02882af03360ce468a8e2b2276081c38a88311c621c14713419b8276010c04d80f1018e08b405b819b0ce638820cdc22d20aa0bd416c877f202241147fc817921ea1d0a09dc0430136031c00a813b055e0ce404480f501e208b405980b701ce018c0cd8d5d1c56045c01c913b040e1c544188e311c4e188481888230ee20bd438184291c4a0154889419b8672022407a822d016a02dc073820122b61c4439a87670336045c01c8077062e0efc1fe81c10f321d3c1eb83d10e2a106c1d986f487fb41ac8a943bf8672080405b915b0072045c39a806f077e070439343bf84020ce404480b701ce08942f68193085e149c29d80ae862f045c1fe8213071e0efc0e0813d04aa0bd422880a900aa3c720cdc201067202246bd9019106244c46b08d751a8200ec38a80771b02125c3108d73104601546be413b8086026c07a80f1018e08b405980b5016e018c00a813b1c42357471583d5022e00e416e874f0efe070482090450e0e41ac2138e0f0552) (q (ReplayFast.packedGroup 6 0x14f2806d00d098d46e636986710dd946de19790fc975f17242e78baea36b19bc33a8a74a36715143ac51b18a8a1d647cccf991e0546be2b18581092a179a8d6c033070a46ae2ac86c69f3715143a78f9b0ac546a61e3897aa34f14143564ee59dca06528d2c47b0c49468e2e785e8a34311447c0519f888a142c272519d8fce466e4248f02a3331f7c7a28de4a32f118c8cac26f0c3537963388de4a32707f40724d6980c235a28c8c8411e05463e32a8c16a31b25dc1e48b3ca3170f244bd5189967a461e1e28a8ca30b01fc0c6517d846e0cf4179517b83fa08928bac3c5152145c6610865d182945be1668630a2db0d0434c510181e244023e9c4f50fa5010e0f98042a1ff0abc87f509781ea425a841c325210543f615790fc9ae703ec6b9453b81ea14ea70dc5a51c3514360fc850c881f0cac20751038646440a811c0f32045448e3679122a1ef010487b502983ea40a26f7c03b1bdd380627c8e009b8b043c6e24ddd86723772180c10f06010bee0fb82fa85af0cac16b452581f2149242ac0f710a9214627a8850909f13c4427484d83f6213241ec32d107920ee032883a84ef016c13b430d82020c326f9c0f31be520d60838834905303a4414512f867e44ba88ec04922393df63228f7c8e930cf43a444c3898613042a784330ae945ae31085fea2d306bc2df51638a32179a8b0c37d0771457e19b829e8e571cac000800d0891445619b8101222944e607f9138a2bb08bc14e515b874a45328acc8491f61454e1db88969f8b1b141de42b985723f12772cee5032d454608180aea2230bdc88847018a0a0d0432386968bff17fc380514d84520a9c1435001845a40028a5c05702ad2f2e4fe86611795448e2a185849aaf355c6f84e2fa24638bc6eb51498db21b3c36a8c1ea28f04dc6994d8f806e363a1fec229065e0a1a07ec0fd07f92466488891908aa244a13bc2c7061218641188276a237153c2de4fc18d963f043764f4f846e3d3a6c7c0e91b1e01c273cce79055a446a8a2c0f100e1450e210809b0835450630384b70c951a5611782a08d271a4c0718694a27f1aec36082c11f6a44f619b829aa27708a414382550ed21dc2186c30d226f0154054513585623f643c3834ca0c7188483151338e421dac12951318a8a158a894c8410a8a44a2873c22921cd44be1ef8f429c1f41e484a8e0ea2570e6c6b351298fc2158a893c55f0d8d448e0e481c319d144860fc857f02b9447e0fb8dd2a2370aa4726511586320d8a1e0c6e30781444e06c802103ae0f840db510b8d8215d2884c54d0ae9441e06d80cb06160da2880d18700e143de1818098a1eb176c4028746a1e71c3c37350f18e1e158a876c0f3055a0c8c40787bd0e22000c03850eb845a3f42818c329206109d615482749c371b8c70d47878ed21e1a873c2a520fd437e3e484a0a15b1b8485650dd90821f842b447bf8f7e40ac7ba902d00120572862c6c10d7616726e9c32f218933de01b8fc899cb33946e981c719ed33960e481c319c937fe39e815a988f1b2c3764c3b8972192a61cc3a9065e35a2616c1f11bfd30ae6158c3b1852071461c4c2b985630b40e38c46985707240e18c2aa1b70e3c30845ff802600142ff50d98262082c0c650d58a863e9a225c429089539e671c82b31cf1434e15282a9190943060338cae82c70a3c7f28162a17f0edc1de837d084136fe036806b00d236fc1d28e9ea1771bc4852d0a510b942b6035806908220df41e050a980d601a41bb83bc84f309e41f98276a13f1b648938fa6a13b150c7d385e70fd6201a84cc01d0531425e38b87bf09321204847c00700e511de0f68476a1070aac1a9507f86463f42380c701051141d636086c5048141b617983ef05d941a6114906386620a22830d1590fb51ee63dc87cea0a30374246504d89b240f621984be9fd307b47f45037822e071c0d250358dc21bda3e9c4ab0cfe200c3e9502f87e202a2814c5af035140960f8811902c5404e03081f90e5d40362ab900788821b1a800c329051d3fc602c846a9fdf07dc0b14feb8b4e17ba7ebc5050c86110426047058e0a13827b2c06b053600a407241d1812607427a9c54d1e8f1b8c3634f2f82de1b8c78ec5550b763dcc2d04f098a9e17b42de819b19f13c1e1008d8c9e071b2c37344718c023fb4238864a9df312e42714ef18c020b7c3264ee18dc6165a3acc5c90b6107460e887590acd3b6600d90ea9daf16a467c4e7f8c7e39fa769c7eb0b053aee047808d1fda022401580191d753b163db87e70ac53b0e2b28ebf8fce1eda75dc46d09c53ad62d18c769d5f354c0e28cb89d4f023c044852d09c13a96047808b0b7d3a8625285b09d3315142b24e85811e022c7424e918f2a1fa2742c54f0b8139d62a685a50ae5238e01b807091c3023c04686550cbe19744718fed11c1397e2d385f09cbb0b4c6f34e31811e02347734cf38112022c670ccf319c1373e72e889b01a60354044808b1b9e05f40c08e310836397c433819d19c1397e44a889b01a6009c0bb8dcf01aa106c2c883ff0df2236a718c02701a605dc72f88b89b9f034c01381771cbe373c45c4d579ade071c6914cf39c62355c0e38cf29b9f034c72e889b01aa106c44a88670116067473a8df099c333846e74e7581aa00a404583a10542378a39bc0e90e6e01c2735c53d09c139a62e485b29ccb) (ReplayFast.packedGroup 6 0xca97fc3ff12d107661a2829a83ab07540ec8196a5fb1bb43698b44a1db018c87652fb95820ffc54a52f9877a4b2c1dc4bd78a2a17aa5d8c5cf17ad2ebe5d78bb0a5970cfc1038420943328645215207a40e28f28eacf371cde3bac7988f2b1d5632bc79a84f50c420a9407992ca94bb29248ea8b5294b71b8c2ac83810d8d292e2b48a591496297452d92f78a8e17547d352dfa5be2cd22abc16f2436167c2ab848ca5eb2ba457e844d161d4bce0b783b6a5e31b141dc52ef994a16aa976caab0dcd4b7e97292dea2532d4c5a38b0f165644a47d852eb8a2e3ce25dcce6f05623baa5d8cbb10baa2ee2395c0650e554ba655a83ff15094b9e0ba8c9ea5cb2ca42e48b34956f2ae42ea8ab68243048409186c6a5c704941db51c9843a4722970c20108414b7e57d8b29161a4a4c57352dd879225f2903d2071669010e1168042a50b145494252db947a28cc51d8a35146e172494952d980d2036496bc421076d4b562ae85bca5a728ec2ea8a38a50747ec9415285889a3c82941d285148d47ee94191faa5a3156c26052cf9e0647fc37352cd8d961b3c5f752cb893217fa964c6d317cd4b1e218848ea2eb45d452152c388f61612588c5450a862c4222ac45525854b1610f85f0a34b19b48d2505f8daa417c37652c388a22d6a3cdc79b0de94b062a2854717694afe297852701c94af68c38a3ea57711642ba505fa0be160a95cc6b70b654ade0ac83b69da73b4c41f52b584b6099c01952b394920f1454b52b18dc63eca957c6650cae28928e8d1d11475383e1908e0ea55b1fac41f52ab8dba0dc43db52a98e5a20042ed52a78a1613826d7c6d50a8e17546d786f0a54b1ac42d94bd58b92173c5ea4a038b92280a935c5c924d54a8e33a89cca54312c42df529f8a0a294c263529d8062157a78fc077092513362268f211e3e1334695529b81c214da94cc5571e994a5e2ab91e6883f128c20f486190c216c294ac5570d8d242e4858f80a527113428a8fa522614a463fb87e322614a3e2e791b8a1e71b3c8798f80a41b11347c04b838cd61bd24fecb830cce19644fe4b839706196c4f1499fa41a267a1e0c16f07814a3600e803108d14a2e56d844d15dd39a62a28e68a2b31f9c8ac4bcb9796195432d89fea3f747ec51752898c0a097430d4f5b82f23d6a943d283250b2a541e1897ea5070f241e28964a5030f244b74e6b8112023c06480d71cd549fe04f8d0d09b61424072527d8a621382555c6cb0da21b34555527ba0fa17144304a6d829615d2533d27b14da1714533527b8b9e172453052798a9a479a1c2c383070a00ca93bc605048149d636886cf150d49ce1fd86f8a3c347842715271886613025d3c3830c0a1b1a513ca270cb2196c4f84a27944e199c5d34a239446196c32a8a2a93db17144308f4093d727ac32c865b0caa27b2810c061204149be7d18bd697472e8c32d8655145149b693686590cb627ba936ca250cce2e92852c5cf214a311a935c5cf162149a6280853ca4cf2cd41e28a8aa4cb173c7e04c23846a09ca5d1cc210cc22892511cc230cc2289a4f5c9eb1746199c51149eb8cbe19844f552638b021fbc3fb52618a5a492292fc359059947762e491dca4bb1afc04b525b80a2040405452598baa17245ef52579392271c7a089c4a4ab14542f3525386fa3d4a5edc5d517b53fc62a78ff0a4a3196c4e9524f87de2662926cafd01262752925cfb1166d484e32b92129fe315c467c84331fe149262d485eea48f153c02d80570ae93e0e7c18f02a48b1514921c54317ad092e125824912ad490611285ab1dc947968f286e6a47f087c2f9523d88a2158a91dc6750da61bb291cc45115cd48de07f80a8a46b00747c552338b9e1bb220ac1b3082a48c62de922f8d7a1be2916c847102e1892915c3710db61c2a914c5fd0cea46928d7c80d0fe21f9c36a85430b9e46ba911c69d0d59485690a9223244f196c5a5522387de274a90ac3ef242a488c91383c90cb618b44bd5227879218b44ab5225969a196c4ea522387de266432d8a42a4431554770521f9e5e16aa90ac3ef242a2ce490ec665139d486e371816f0b3548662288568a42f14b42f952158cae0fbc909c65b1395484629685eea40b0d841ac80e49433481452449e993d22862803c0530161294e21f9006933f294c333899ea41f06642de49e98cae27a2220c031003e1102906c65b0cb2266a905c10f06c52e6628280e494332864332866313d5286650c8667173127a632d865913d1110622084330c3618b4139520988d2186a8e9cb0d23a628da903c3c912e9481633a8a40a407196432b8b9aa403040c05551ff8d9e2c728fec4410c1547ee1e38962a3f30f244b651a789fa469a8fbc55d036a16f28fac4fd098147ce20891f18dc21be28f7cf0b1dfa125477a51ed868e1ab28f5c6a50de947a621f812d01ba131a8f3c6df0d8d479642087f51e81478e356835d0c69478626384fd09c9477e0a190e48a7f17a429f86e6a3bb173c5e9415388c2054a8edc8d3078a22423d2c7a507b94766102842090c31fd443051d7879225ca8eac3c91301474e1e28a84a3a30f1454451cf8aae00ca8e6c61b2397099431b51c9842e0392357c6af0dcd471e22084c6a38b104481a51c18a0a0d048e051c38dc20ee28e0c2f30062131a2cbc5a70b2d46fe3388fc2a37b111430d51bb821a))))) (q (q (q (ReplayFast.packedGroup 6 0x6b496a4f478aaa3d1a846c0e321194a6619a833b0c99380e30083f107ea380c0f184410d4e4824326801d25270cd4175527f8d5a193429b80cf05d549be066929aa10b037c8424fbd80b63ef42345129a356446619c8362a11b03441b14fb384620bc2701cdc11a2b18043ccc6a70c991cd610281be887f00b439a423d886600ca119c433234e12fa0f1cc350c0241340eec01d006248220eac44d16e104fe31f82d8815b10fc25f40a387ea0fc4051813f015a078c2d48576815b028c09f80ad0c361b0453640ada5064c34051813f0112014c84680ad0c020fdc921864d04e611043438689046608bc0ee84bf03c6027c2ba80e50d7a05ac1de40ad814604fc0a585750d8a014c941930d14ba481c051813f011215d435e854d0a9e3c5412f822f015a0ef41dc816b07f61e6419c86ad0a1608f40ea8235217508f636592ee83bb153c53641d5a4b249bc2e78bf6815b285c94980ac81470fc40514175a232280c94c40a387ea04fc88e808914ba4a0c98681e102ea186c36085f90d86180c302860103ba078c984818d02ce00cc05181d514ba16f411e41d5a60e1b2c7818a19108216f49698b11079220cc1b9896882eb05d40f083f700a607542f9423d95f62ca45738a4715822d14586844d06e61b4c2a28ec4846b452496441d58a5a34520bac3f522520fdc09f911d01124a0c98682350c02186c029924304e64234980822f0c9a1a1c34481d524fe027c07281e32032380c37181750779075625c80ad23560ee411e86bd03a908d694183f7027e08d430d86c10d86181417893091f664a8a984c16f2562320496dc34305353ece88e9308846b4a0c986912907ee022434f805304e64234980802d0c0a08bc11a8fb31e8e4a8e52e92070b5649ac50c8ec713a64b6c5a54fb3a5061af47d9855e846b014c139822f211a4a0c88e92a3046a1b8c984c5ab03ab07542de52a3a5060e6c52e92070d7a15541dc83bd0b560fec103842106720d1c98490232546173c32d8b16a6133f0c7768ead19620ab44bf52f5868e1a7296dc2d3158129365268a3ca58315fc61652938d4a4a7c26e527f815a034425f52438c0230d43288231209944a61fb813f0062007c301861b07ea09ca88cc3771e8d417e25e8c34a04732bc7638eeb20463aaa76dd2f522513b566418ed5092e3b6a528d2c124862eea50ccf031f8220fc50c8f4523160f2491d8978949b173c52c8a51250a2932828ca5d240e4b6c96f9307079225cc4b5896d20a24a4a09fc3f1027d41464ba85c912e5067e2c586c6827f067c17a911900aa04fc08080ad06c6117c22d80db066e0ce41fa81e3227217cc02a911d01124a0c980823d032d04fe1fa813e9e6b10c4828413f833e0bd488c813f12b301544ac413f833e0bd479a813f2505292e97f8964827f184c0cf82f522320154044813f08be117471280cb019e46ac9808f5314963fb49844a4ba40e29744118e2d05de0edc61a81590cd6292c9728b291636151c82f4a4ba4d63f0209fc19f05ea446409f87491fda292c1a1842101c2488a913cf0321ba4c1a525c19f05ea04fc52587491fda111452e927f244e4c4678188410fc24c1c2b18543261f28e4985c3c912e14c1e9408a36a4ff022402a806b260230f28eacecd1cb20bdc75b4a4b8062116c14d80cf1c4904fe30c8613033e0bd402a911d0112292c8d580ad08b64754986930124fe090401992cb076604fc0c952ef8dce20fc7a2926b0de14b2e1de81290d8d49fe41892cb040206528eac2f500aa46ac056845b011216ac371816f077a4c3498051ab819e03342104a4b8c32184c0cf82f52232015488e80892356292c22d809f24fe123c52e9207076e4c3498083b90d7a4bbc8ea824102ce00ca8eac2ef063e0d048ea85bb24d54bbe0448c350d0e1a240b580e4a4ff0224371930d26020ee2525c19f23560bd402a8445223a389423480cf01fe00c421a82eb1fda49b452e86cb0dce210441f87e10fd64bcc0cb81310b7615a49408a4aa3574bcc2d5423d878216aa0cfc3f700aa08f408080ad09b20d8c19a8fed0676116c22f91190c2618641fa81dd227217cc0cf4a038dc646aa0cfc4d90b7e29749419207033e280c2d592a31e6d4136328868905d508f61fb823d1e6b343426c8e2501a23cd48264fb98b5217da79ac54f177307742de423d87ea08f22c5c37906f600ca11ec23d0c32184c1fb911900aa4c2c625845b0b16256689c85f28b17022402a9283261a4c0452e9119088a44749038bb90a1e07742df89c70b9225642d5858b25dd2ee688c86ac92b33cd46578f2b177212644ac419f811201549869301088a067c37189c70d8e17242ac803304820a5c2c5927f0b3e32047dc848ca4ff02242c9817524fd162e2a0858b260e32046b0c6cb1e060fec6b0530186fe4c02986c06b01b64b62985c23d07ee44647129309942e1ab288cc055223116462c8858b0d8d4a8e95189cea60f289451089bd134628042fe86d3260b0dcc762530382d2063250bc0cf01a21a7211ec6190c260fdc02a911d186a194433586a50d1238b4175823d142e312c1fa81e322724a0c97c86e30be6380e2d58196942f0bac11e80311c5a015488e8e2508d2033407f842107ea380c0f18a5d25060ee47a986bd032e17042d48a171f82274a50bca1314062722509ca171426171450553018702) (ReplayFast.packedGroup 6 0x40141a65387886e11aa9c2ce171e914e0e0389381a14e0d329bfd01105f54df61598070a6f703340708538a4e313f4938537580364dd29bcc37507b53f2e1938fcb1ae5360611582f71b014dde65f8cb921a232f29bac02f08d54dce018802f070e430a86bc1eb21ae056a9b8c08506420bdc7e64e83874a3a0a9b7c237067a0a629b6c33706d54dae00680131fa14da689f8e270c354d9e27d84ef0bcd4d9627d8682a6c70d1414f536195060f1451a535f82de06529aec4e90a454d6e2a1919d0ac9380e1bb8e0326114d6636686750dd94d5e36085bca6ab1b1435f859a8e4f1c9c31253538d8a16f29a8c4e50a7a12cc271534d8cd63f0a99fd1a70d0e192a42dc81710b54b6685f85bca2e712f42dd516d80b608f28a9cc152183198c5d2501583fa022c0869014a17f07f40db50b780be42da436c08d01120c74436427384e60fb47a44dbf845e0a626d0c08d067a0392699c4f1085a1202177c2ef05d608fc3254c9d83f245ca475c64722d9135e08184fd09ae02ac00f84be91d3180432640238046234a45dc4450adf099430d40238ade220c4598d61117601ac03486cf078a224485683b7267e0ef444c83fb0d8a008c46786e710821e843fa904322fe06641678655119619442518f4111d5008e2b78883078a2244856933f01b6008c47483f710f60bac480865b11952406342864c91d322ec6b0856f110622cc1e283c900d601a444883bd0d8a22841db83fb215a226406c8021036e23a42e288eb8b7a22da474c86f0d9e18b437388bf118a2104423883f08f617ec3d088170fd6161c3149043225a45fa46fc7e10f89225e07980748adf15bc6b0888301b601ac03483c511224d4496c456f9166430406c8d611176036c035806911d6454c2b790bf112d15be48086d50262019c6df8d3311d215bc46f8da12176126424a8c9c9a6724046d08d32a2a74d3445d48eb917601ac0348067031a082c48088eb0bd2201c7a2905907f636848a9535186fa0ef29a6c5cf11b1430603480670326236445d8021002e4d340ab88b30b9e43040348dc900d63aac0338195055e0e940e981df1c0e34f49a7c0e9006e42f29a6c0d9019601a4033814b044a06526b0c8d31106358445d934d1166173c46c86e123b54d3637191da9ac301ac0348883078a224437083b71ac223629a5c4f904523f3a9a4c4a30c954d1e0db85bca68b067483e504386e60f6a741c3a31d0536de0788211208601ca6ccc06d00d601a46db8d990c4236b2475c9010b9e23aa6d0c06b00d20e8c1d08da0a687055c0c95341826e15a299fc06b00d24cf636186bb07794cee1b9870a827300ec37f8138a67306340a885aa9caf395c37353378afe112299ac68518694cce3f08f80a663442c30d532f8682385c83650678452419c1fe4d73864e35ca207c1f3081d440e1d29102814f029c27151c18c8e470287bc0ed21ed30e60318c38a013018480442c586760b123dfc0610f7d425e1d083fc9f9f18847e79062905f126c01e80728893425c24c8f75105e00440018448a65b020c616532b8d9e1b9a994c05908d14c9e0869052a64b16a42b942218d160882991c4b10b754c6e98d8c210cbe2e9298dc6550cb22ea2429c8531e051b5e2e486d6a62b022404784e2a623022c04785c0a5ab3dcc16884dca5a747641dd52c9a602280a962c16707794a5646b83c511294a460b7921b0d8a320293fc6bd0d7e04ba051c62d0145489e9338a3ca44347641db521f8d861aec1dd51b18c0a09745fbc293048108d6365823481470fdc05141bf8a9e154c0df4bb1a4b22ec45fb41dd8c0a0772220c37d2561078e371929481470fd40f180a3250646c422f84e3088229b422f84e50d7a1b04362854f23c21a941f8864d1c5a4be28d8c1e314ba41448d8920723af087c2d485f0a3633e8c8d888611e061454424880d0bce173c98741e387ea078a8d8ca33079225aa0f1c1e3236214b491f51b183c629748d88b0d043e4b142d38ae7168a4c5458d8f810fca1f2479c91b38a1617ca8d8d307258a169c4308f0310821f84333931b1f022712430d1f91469078e52e80a3240e078c58691b110c2467e9288b4a90c34b2425184b9165215142e491b3233e21828d9d291236546c60f1905193a628663338afa83c7481c9418a5d0146078c82891b1149a28642e78f2f261d46c652e92070b922862828d307240e297496484a3097246c45264fbd84e6380e11792b0949b475c51d41e3a40e297482881e30f564c1c50c93110b9e4b523d5cf2f2505078e94180a314ba481c82883f1261a1804701921f03c63ef4921808f08823dcc25d8f0310922034913927f04161eac2f485cf24424c2c52652279e0621043f093070262015c9138d4125a64b56576844d15b149fe52e8f031092414425d9207250607942dc927f194a19ac7e092d50b9e4c863338aec83c7180430d81e3088a3dcc9109310a43f4a0c90f9050a63f1a2494c86aca63b1a24326531b938626fc22689c0a63342348d3531788f62fc298acb0d15ce113457d5313a262271a977c45d0aa215d2758c6b307b5391e333865b15ed08f6047823c9a0f341c7588d1905fa394a683cd0705ee0c0c6894d079a0e0be472352d5938626fc4e491af13894b4e9808f46a59330d435284e0a4ff49fc118864ca547032406a83629e4b3c8c3758f24a537)) (q (ReplayFast.packedGroup 6 0x330433f83af0c4232eaa00c16f15b141fe15182b51972016c30c940aa08f043c664810b196e039c6618db5105e126c38d87dd0a4217946664d6587360ebc8238cbb1aca0a3213cc1ed064a203a01accbf056e039c8a2937d006a001465c93fd0c3241fc65d822f057a09e2832c3af19820d14a1c816702d601a41cd808f0a0a03940738ccb030232dc8329401197941960f6808506561cb47f487af038241942028cb507a206daa1fc085065640b2a1ec63926ed50e60b7943902de44cca1ad43b1989411e1d78cbb02de05ac0348181030632dc6148ccd208e13dc2799434a08f33340f782af01e21404867839b208e50f466350cf86460ca465f90cf1979411e04381ef01e2018c6fb872f0e223f54823543d8a020d1c35287010d2e32f431c8764a87713dc6665439999213ac2749435998a438e2458cc69b0f430c6c3498380d64df40388cb9006a08bc01e80332186330a1a8c06509d2021c07c8983092a330c665804f042632fca199435101e1d743c282150a360d4c1a882ab05620bd465d8cb90c32438aa1ac1eb030632ca4c1c0f900ca13a40438983197e50cca1a902d03d650a2a1bc3af1975260e28584a30426137c6da81070596407403f898319720074153913d197550d68158d33285750ac6665431810e12546618213197e50cca048cb701f213ac03281ef101e50c2a19c31f06420c8c65e8cbb046e0b0c14d5431a81232dc2f281ef01f250b2a17c32309d6019407d8505199a331c0439405196e07bc2f28fe6a85b1d7410a542b8afe50a69f48cb2a84f50240328cbf01f60acc01d80750e221eec7fb942719760c8c11493f3050e333c1cd8505199a331c6fb8d3303f207d42bc8cb31ada32d2a13d409197e03ec159803b00ea1c6480287110f7650846678505199a331c699857f284b32cca11c1811995508665f82b301f60c9c9f686a31c5a0d3c17b8cbca83f04146ce8c2928120acc01d940ea83b05dc659541b81a200c42465419845e0aec14d541799860b0c7dd5415801e0a1aa09c3d1084950461658cbea81f03d403a540d864a3302a05c22f04f1502624c9407985250160c58ccaa803191ca005099a13201fa91ac2bf246a01faa01c16b077550067a783ef22f94ffe2158e2f198543ae04290eaa7fb07bc66653fb810a021c65e8cc709fa36329e0c28d20163fdc00093c0a7f30a941568cb918524fde7bd874119913dee1558f7aa7eb1e246b94f7ba7e630a419886211996060c65983a51ae63dec14653f381f60cc415693f1893245aa938c4d524e14fbe0fd8ccca207440c65950e38576438a9f6ccbf064e03ec151849922d632ec35182bd197200ec0af8074a7d730a49f4c18319954f9e7b382a719714f962c78ccaa7c7188421484f9090d4f861ef83f71e914f7e2b98fa11a514f7604b80e499374f7464d84991e414f7624a849719594f6e332866313e14f6654683ff15754f5e2c685890d8d26d64d389b507fe275297dd2fb16a533569eb82fd05ee33529ebccd105f2364a830c4ed265935ee5868935026e291a268c5950d8d133e9808c808997132c6bd84cf1991132e26884cb198d3abe07a90611d5d4f5600f848ca7a71cfc81982d6a79f05bc2d5535d89f6203a262c4c1098a038490a9346a68701440ab47d989963abc31f87d90f9a12aa989c05902ad3abe265935c9c5f013c03f4dcb886611b2688c7bd0f7e004424048378a8a20dc2d84cdf8cca11449894963825606da125c963049625da466c66313ad22761f091aa90fb00649a14093812621f244dc0d301920892433cc730d824c42049c867119a22e4454889b05a6023c044808d0116024c6888cdf094a067444e4d559c5e35526a9ce311199353622f93149a8b0fcc1b148f38cba195447993c911f133b67578d4499d733ac6e581c71aa533960e38cec986733946a64c2fa79e4f4c61782f718654f4e17c82fd18b14f46064887698e7023c046865098cb319431f8c72a79f30c462b830318e90e1e018802f070d442e22f910b18954f362ad85baa797116425a84e2a79302340478feca32b11948ca53c78c0a097c62550d7874a435a840c5e503de0852414d08110514f16259864aa6174c2c58d415fa14e0d4a08ac11502bd4f0e11482a905154f0638880708e4b136c39253bf85420b329dec21b0be14eee1658192a76f14cc9db53b98a62119a9dbc2230bed3f2e07d8fcaa76b385c1765179803a45e29d9c45f0ae14b269648032a76312e48b453af8aaa02b29d6c49d11be44c29d5c05f01e60c8439653a9a6fa0acc9c051df8a9e0df40da91dea74f15347704f858b92311a3dcc6cf0b8a3e1222bc42b09561ee422b53a59d6a168c02c85709f273e042a18f929d43151c75053a382de064a9d0c36105354e7e3538700a73b047c09185bca73714b426e5327811a0d049934cdd8392070c66e52f18d7a4bc29cccb47157a0ffc547516b89f245aa9cbc1ed01f21cc29cac6f90d254a961a082f2a26713fc2484dd18b923d143f992a50dd9357e2f7810d0be1338e67181c7038633d2671cce3039237426a6cd4d1989351e6a38cba9aab332c6a881c51abd35366ad81c51a99351e6a381c51aa9237631f88dca1ef0104181913321ed4df601d937ca7271d8c3c5447980ca11e44075391805611aa9c7c11902b94e3670b82eaa71708141f4813aa713) (q (ReplayFast.packedGroup 6 0xab4a2b82150bc614f417f8cbb065e018c0f3869f0d4a2154667935d0f09515e1fe8cb303fe32dc0788203196a020c66682ff19760cbc03181e70eba514e40786a989ee1d5466243fd85fe32ec1d4832f03ce0ff43548cb701e243f21fec2ff19761d147ea82af05fe32ec1d481e701be374c1fe8ff901e632e4a22ccbd197e0c0618483009c2f3f8403c4c2d9c2e0bca3aac4f328350bfe17f8c2d0ea9501e07080cd0a7930b6616937f81ee03cc858d407196d30b617f8c2d0f1241049bf8d75858630a2616cd7505fe30b415e8cb90e1a32f419090b0a6ff0bfc16082bd197e32e4888c0f326f935d617f82bd05fe32e46ba87548d5307fc0fe86a89aeb35d4614803b073630b40f380f300e21c443d4873d1f1e10146604f8f840e0814354cf8f1965101607983252752101417a82f70d5135d616182fe8d5332f41e8874886cf124466242ff85fe0d9c614816b1ae90d9e9bf82ff03fe32dc078805f199a080c65a8207198230b40f380cd01be01c4388871920824124802944505324dbc113822f197a32e4888943f05ae32fc27d84ed05ea0d9c66786a9199151160b582fea6ff037c01d8cb9213308bc14d42ffa8ba033400e807f19660bfc84c8cb285ff037c14d8cb7040233040fe8d89196a089c1178237197232f417f82d726fe1dfa84ccc29185a03c484c8ccf28ba08bc11b8cb9197a00ec03887110e321cf4802944528ae3302a22c1e7040a51146c4815ca13330a4a2d90990076514c65c5099985a516407881e7213201c40048e2aa133017c61681e701e2516485e8fc9196a0ccc1028cc09aeb033406f9098985b30b415180cd01be35d2616c0df18523814616545d81be0a6aa2bd11128ae32faa2dc4fb19990bee388873d05f551661cd80df053d515e06680df212151566b480851c5a32f2a29c0df1c093e3e7c78cb4a8a30c241b3544f841605640c6544d80fe30a2a22c5790062505c83f8cc4a82f141c249512d840e05da840ce27185b0ad465c440982163782203c2a30a160b0c16082bd185232fc3398cb9007610246628499281e1c4438b871920921ea43dd8763200a101ca138cb721023332203cc290ce632fc1a2869b0d2e1ba431c8d7f197a1c34380839b198e34cc83f8cb3075e33041928407069a0f4417a8748881300ec28585071eae102466186390936503c38890490f6a35fc65e8701198e132c274842b09551d561608cbe88130d142838696879f084466084eb051632ec1a183cf058635d21e7c28b1976501465b80f903d601940838cbf26e232f41618e2c8517501465b80f900ce0a2c3108ccf06a2331c2048107197e0c8c1e7914c88131414047834701ca3334102857f196a020c8968c2d197a0c8c9cf8cbe851708a414583cfa88a1dd21e5c2cb08f9092e1088cc105460a9c1588cbb197e0d0c0838d748423501465b81eb00ca092c66484eb01f2512465d821105460ac465f8107066e35d2108c065280a32dc0f584eb01f2512465d83a3288a505c3a290110f621e743b0943f079e0f2c10a8211197a179411b840901061cb41928333197e333c15f81d88813073c3aa8f450f3e1dbc20284090666311aa0bd405196e07aca0b5445a80a32dc0f59444a8970d446635449874608a4153832f050e511e3ba90451eea40b4004815a84970e8ca028cb703d6092c65d8229054e0cbc1438775288b3dd4a0bd07f02c1092ea0b810907460fec1218159088a511462e921f0586511c30d8cbf0562090c1258e2d0639511e161833708f9511691a8cbf05620b0c4b25443874632caa20c7a9081950de19d9090a83b453465c541b9ee6331a147c1f700c20ea40b1902d207e4114007828e82c700240058162a8173dec65d5025851e3f94812540183d607b48adccb3224b0ebc660506584560ca415482889fbf3f7c03a4ffd821e332483c80e7020e30a40858cb720ca32ec0f5803b010a03440679125198a506c14d82a105460e6c0388ffd0e220cac39e8cc102c20eac1d885791e3d44960858cb7020e30a40878cc901ce112483fc57f199941e62768ccca0cb07ac19490fca0370c8417b901b20f13d862bc857f283936de0fc81ef196632dc0bf94271851359639e870d07360ebc0b08cb2918f13b47b0484d8c720bca3eec57906621f743a0915b19711f763ba8f75074a05823afcd7d09191c6e033810701c91496374839b07a210442048cc084f31d7c6668ccb030232dc0f78ff728720e6c02f80e704f233041d78cbb055e01e438d87dd0a4a203c00582868a4b039c06880cd0196433c66485e50a4a197c290427983de1ea4a1c81670736017c07380cd109a09e44078cbf065e0ccc0878cbb199e332483285e5198e0854823876120fe4492426c083017a000465a84051b6e0f443e5c1c1036d1d7e3af8ccb030232dc7fb943900be039c24c847b1992043c65f82b71aca330446382788ebf3334a1c805f01ce1d7ca008499199236740878cb70f9632fc0f78cc7010e37dc13c8323286e33023afcccd0ff61eec2f18223196e07bc2ed85df0b5a1ba43af84811a6610a46638cc31ea217ca3afc223196e07bc02f80e701a2125c24c8cc31992043c7a88533197e331c0438df704f20c9c660875f199d1f2e3e587fb28720344a0084970932330c6648433021e3d4426a85350d4a32fc2d684c10d3e333c31c884d064e) (ReplayFast.packedGroup 6 0x18ca2d872f10063f540178ccd081e18842478cc4881f1bac1458cbb017a00b49b2863920da32f4800839b024a32d41458cbb024e02f4016906d197a0e840f983fb00c6020c16783d520020fac53f8775208a1ebc8168679081d0a2e0b3828a96ab12bc426c3d1109902fe15e8cb8817b0c7c01680bd05420e041cd8b55199e02fc05e80b7063e00b414d82a3058232fc1908325197a330432283af07621b1c659812d196a35d485e803b0f952d5605e831f005a0c9c501ccbf0ea70b0414d428b805a0a8205fc0bd0516333c1968cbd22fa0ccc05f428b817a0c7c089802d051614042838505199233146668cc705420e6c3a68753196615fc64e8f771a651d4e01680bd063e0a8409483b5075e33049978b548e9b1264a188c28851702f418f8021004e00b410180e505160bcc65e8321197e4e8434b428b804e0c7c010820301ca02f401682a10d2e0a6c34e83610822503465f40c587de3d3c1f540bd99760cbc1948cc1197a0f7c65d8323197e080c013831f017a1c6c614832f198200846ee8cb71fce33241948cbd0662333c06280b7005e00b41798645083620c41c08a031f1e3334094941719664cdc66240bd99760cbc660831f040602f42108329197a0cbc05fc3df198102f61988ccf0a0a331c2838cc5085a33340108fe719920ca465e8323197e0cbc66080c5018202fc05e831f022600b4374868f05da0bcc18483d107d232e465a82290b5e40a43a687530e0e201401d85dd185217941454fe78662333c1018501219d3e3e37986450d8d385e28286431bf108e670b823904764f5c6654e178062123a6c4c3310afe1884812471f996e039c65f81eb07360d1410182b7203e1ec4292871f02b63dd438b8c39a6fa1f2e7028cb88e3f07ac08980031b121f2c38f4b55865632f2463c06307fa0abc1d08ff9208a4fbca1f4301866a0c0244bc2ad112d20d6283820306761c6c00c883490ab32ec1148cc520c61de482287c3285613e4198862100c64f8c2438cc3001a013c6669405196e07bc81680e701ee504403f484585961aac31b47dd8676414a2e6d43f19790a3e14783cb83f207bc65982ffa84632da147c49907fa13e4032832d010a203c388828f0c4232ec7138cb90076420403a428f810a0cb427c806507fa1cc43e1880f0e221264847882a827f0cb409f428185020ac465c4281a03a033c70282ab19750846a028cb7196607ac3ee4203999a0f2c66482811852501465b85e509da0ff417f8cbb00c6079c1088cb3040e080c6608cb5065e020c7f342118796332427682811852501465b83fd0422331417f8cbb01c20a3c1028cc1065e0ea42488f730af2331c0438d68851f0bfc65d8281185232d41e58cc9280a32dc2f284ed042233140f380e123061d1c40284911ee615e466385af0bb50a0614083cb1992084466280e109363d5c66142818796332483c83cb19920ff42e68cb7050233041038cb3199a17941028d8905fe435c65d4281879633241fe8281051e173465b82ff1976018c0f3832f0e5a1d8c3ebcccd0bca0852147c3cb19920ff41088cc505fe32ec0708087010602f46638cb50872080c1028cb319820a3c2bc84928ebb163c65945cd879633241fe82ff1976079ca0281ff040230a465991b719810ff607a80f921610a2ea028cb685030a046149405196e084466283cb19920bfc65d80e1091a12447b98431087615e466384df010e36d40b68cb3187233041028cb50b8633342d78b548503084466282ff1976079c0708281091a3dcc2188cc71986021c01e82af216d0a0617f8cbb065e0a141408cc11c2e3e3a108c2ff19760844659820719820cbc1e58cc903fe32dc07c828b1852126427585210c420ff46674521855e17fa1fec3cb1992084465981ff196e03e42758203196a020c0f382ff1976018c1038cc1065e203c3eb8ccd0bca0a2c61484990a421324463869f0e5a200407080df0d361ba42ee86370b5a16bc1518cc7216e40f401e8cc2851750a4108d07f079633241fe8cb701f213ac1088cc1040a32d499682ff19760c8c65f821119820f2c66483fd196e13ac07c844918520bfc65d8f6719720a9c1d2828a84230f2c66483fd196e13ac07c84491852033480e821119710ff61e58cc909d60bfc65d940503fa08046148cb5199a330407a857f10890f2e1fe8c29280a32dc17f8cbb079632fc19180f70b990f2e06f83ca8b9b0bfc65d8ccd0d521d740418009196a080c1028cb3198217341d48fe505fe32ec1fe8c290e8250723aec3fd18521d0465c82ff1976018c0f3872d0e5e3dd47ea88550eba32ca42ac2ff1976081c66083a122991d761fe8c290e8232e417f8cbb00c6079c2e68d89040a512466045cd85fe32ec0f385cc87fb0bfc65d83fd1982081c1028cb3196a1d747ba91828ebb0ff46608ccd040a080465b80f10eba33143aa8cb501060bfc65d806303ce1c5c8558cb90e5a0bfc65d80df06520c8ca22475d87fa33041028cb50106080465b80f1199a081c6598d8905fe32ec0f380df09ee15fc89090ed25823dd465f83290e2e32f4855830119710ff617f8cbb03ce0384066832f07fa32cc10181ff196a333465b808301e2215465f86ab28a61d7410a85e30a79514e17f8cbb00c6079ca29535d8872143a42ac3fd196607fc65b80f1040632d40418ccd05fe32ec0f380e1019a)))) (q (q (ReplayFast.packedGroup 6 0x3fca0d0c013017e333c19d8cbf068a32ec155834719820d0465e8e3b002602fc66783451976018c0928cb5068e33041a08cbd07aa08b419d8cbf26fe02e40718083017a044c0178771208a40cc7fa902d05ba06a42788639051502fe1a88771002602fc65f833719760ce46608335197a068466283a110790d460928cb5002602fc65f833919820cd465e83d5066e32ec11680b901c602f4089802f20663fd416e81a90c7218fc145c5ad098e331a05fc28b19760d4461482b7024a32d4009834319820cf465e83d507664dfc6c080be8767049465a8013051632ec1a18cc1067a32f41ea83511852049c15b83eb12d10d460928cb500260a2c65d834319820cf465e83d5024e0fac067801b1c224dfc6c08cb9057625a2145c013019e006c14582a3055a5132145d37f0172004c0718125196a020c0178ccd09f60a2c61484ad05ff4dfc31090e727ee32e2145c0b900c6049465a8083017a1cbc7ea81a1198a418c0028fc88343004c071910e81730494021ccb503d20bfa009c0b90026443c66240138766331c0d08ccf06a2009c010820301720394073804319820a2c65d8063024a32d40418129017a044c017862109f2124c65b81e90e5a1cbc805874b1fa23fec4018ccd0fa20e6c0098639090e1a0c2ea86e9282606a21d9c1a1199e0d440138021040602e407280e7051632ec0318125196a020c05e8113005a13d41d986e9084a33143108493196e07a4396872f21d63fec4018ccd197a40a442686828927039ca028d9d281245ac6144425817200bc24983b30dd2068466784f5004e008410180b901ca039c1458cbb00c6049465a8083017a15e466681f50b5e1cb440085e08767068466784f5004e008410180b901ca039c0218cc1051632ec0318125196a020c05e8113076605cc2128ccd07a207d47f9902887670ecc66280b9005e124a1d9c1a1199e0a2c65d86210fa906861a880270042080c05c80e501ce010c660828b1976018c0928cb5010604a409380bd005e1d944138639108a331c1d987af0d8e19142118cbd073605cc1168ff90ee2411481987cd205a0b740d086788767080c02183b31981211632183b30d8d209e3b280b900864bd466047d586a2009c010820301720394073804319820a2c65d8125196a02f408984f1199a018c04181f520161cb41cd8ffb084a0f44814476586a2009c010820301720394073804319820a2c65d8063024a32d40418129024e02f4089802f005a1ba437986c7199a07d43b28cc709e616bc396872f0e623fec4008fd50faa40a42f083d10af219e41798cbd22ce3fe233cc639095e505c2168cc486a302e40178351095b12346624351804e080c05c828b19760d4466793f9197e1c6c4154351851632ec05c8043198212b465e86790d361a7435386a50c8e32fc6648cc7055a30a4a028351196d19e60938129005a3e3c33c44ad805e049409381290172009c010820301ca0a2c65d87af01ce010c6608063196a020c05e83b30d8e33340fa87310faa12b466387658c861f421d9c6f30766108a256c42d0b5e211205cc28b1976018c0928cb5010602f42738827017232f43b28a7f198a12b44274a7f8eca0a8c1458cbb104e02e465e84e701a2018c0928cb5010602f42818507199a331c66781f50b5e1cc43ea885127fe20ae1578c288ecb0a2c65d8827017232f427380431982049465a8203105633142818507199a331c66781f50c7e1d92415c28b1976209c05c8cbd09ce018c0928cb5010602f4415884f999e14146668cc703ea16bc21687310faa211631e84ae9057139c0928cb5017a333431081f521d5209e4138c2901e20bfa413c3fd1992501465b80f70bbb211465f44ada7f232fc15793e7185102e60928cb5017207d466640b989ce03440218cc1051632ec0318125196a020c05e872d0e5e40b43988ffb1faa200c81587d50172333c256850309fa331466486210bba004c83182a327f232fc4138639214619fa413c02d0cf30f7c17945dd90564faa256c125196a020c05e84e7051632ec031872d1ff61cc43ea80b9022600b466384ad05e60f448148ccc895b331c2738083017a018c39887d50c7230d425685af199912b6273802f003612bc256842b099211ac66140b989ce044c01685070a0a33146668cc70b5e40a42168b5480870a2c65d8063024a32d404180bd022600b40f980b9081e19e47fd804309ce141c2828731198a333466387d50b5e40a421683d50bba12ba021c0b9081e049465a8083017a07cc1458cbb00c600bc09381290f5e1cc43ea86791ff6044c0168ccd0086331c2d7902907aa32f483686450c721b1c257842d198a1654a0b4043996a010c3e8c5bd098d010e03186390c8e010c65e47af999a13dc2798cc5198e1346a0b8e1709a119e605c840f024a32d40f9828b1976018c04180bd005e1cb466684f70a1e3312207c021004e080c07383fd01ca140466440b9824a32d40f9828b197602f40898021004e00b41018ccf081e039c1fe80e5199213fc27e8cc5199a331c31086eb0b5e332c05c88270fa24d9442785dd8c7241b465e40b987fa332466684fd198e16bc05c8ffb100206942ee820f030232da207cccf024a32d40f9828b1976018c04180bd28b61cbc8168fd52056103c2bc93e5198a188424380132195103e0928cb5010602f40f9828b1976) (q (ReplayFast.packedGroup 6 0x333427d8741197207ac030806704064dfca19829d04220b0c65d83a5229a51248228cc127f640b2108c125199e4fa4084807f003e1dec3af8210853b50cc9bf8125199e4fa46599405196e333427d81eb198a15f42bf801d009e1efc66193e319760b0ca2a839b053917869bf82148afb049466787411972042403f82a3058621521e7d3e519890f2e282833b0e350a06239818319660f3c65f828107950f3e0838f67246a32e41cd824b079d0f2e662940b280a32dc19384eb00ca0ff41618d73200a060c65981eb10e21cba093ccc51976049c65c82290afa333c831904527e9049e191806507fa139c068801304063dec6678505198e3334043842d0e9a0f2c397880f205a3f54388902b09023d841cd8127203a30a22bec323069614146638ccd0e9a021c1fe84e7285e30a401d9427216e120e0f78cb687a70d2c6678505198e33343a6842d010e089c03283fd09ce004c101827f045e08dc65c8cbd06420bdc6db872f205a383c84a902b1afe120424186411ec215f42bd857f0e6632cc1e991248a4b07e40fd915a88ef0f4423b450d997e02341498295056e4dfc2868cc1064a149417582f527521f2a292d40107364dfc00983d106fa11dc3d687b12082407c4c183b519651436105806f075e0632278c4f10582457a278ce27197200ec0858cb7021e332402f80e728020ad403882c1208238b483c8cbd287e3ff48ad44d1844e406c65e4211842232ea202c6010c350ece1a28f64824b049465f86a50a02142c1d980c90196033c6ce8109196e30a42028cbb1996134465e840f27fa0c8c15b937f09e2330c01e91450e3240141a6866106a513c6191937f073609d465c8231056e017c009805b047a00cc6638431010e33142788fcd0e5e0bd43d8869b0a4a0baa207ccbf196e30a465d840f19660c8c9bf8013040605dc66685790b1e1aa40f78cc50e56125c31b862f1986186416644d1824a32fc28583b31b3a32dc0848c290a021a942028cbb06460adc02f937f010a333435481ef26e23f2465c803d19861864317440f874a20b2202ccbf056e32dc067937f1c0a1a6c34b8cb90c724df49bb87110e1a1ea41cd94010e3e10148ad43b399961a94280853d197e4dfc10185ed199a32dc35481ef081e32ec03182ab09a20ecc1a38341198232f41d08773287d0ece34b83b301c9134603380690927440c614440f997e4dfc101806b068a3d946d082bd0d2e0a8ca1e412584061404087833b09a232ec1ec86a5199614f42f68ccd196e07bc2498c29081e32cc034812489a30b047b244938e360b2c43b440f840603c487e90cf0652441c65e4125824a0ece9e4862e85ff017c3868695197a32e4042832b00763f22145c47d1991058e19c8f94825b0b0411c829a82574f846f44125821e1f7205fd44f196d004e1458cc52876333405f8013073600b40928cbb017b0d0c1504013824a32ec05f8343002632cc0fc828b198a15fc17f8cb5025a04ac05e8113005a058c81f8085010e32f466383e922fa0a8432483b10d8d058e016937f140502fe0928cbb005a124c660828b198a044c0098cb3017e32748088125197607e42bf82ff196a04ac03080bd005a40fca1f8cbd067a17841508ccf0776320437086eb11e104961d9850d197e0a2c662840f199e18840928013196607e42bf80bd022613440b1903e824b0a2c66280131966044c19a8339197a33041d481251939103e2868cbf002632cc0fc828b198a15fc05e81130676103c3de85e185fe32d4017802d010a021c65e85e1198d14360098cb303f20a2c662857f017a044c9bf850d1852501465b8683199e1ef40168085010e32f466386450e5b191c9524683a6fe004c65981f9051633142bf80bd0cf318849fc83ea8c8b0bfc65a828b198a004c659811307a20fa466083a9193a443423b450da6fe14322f0c5050c8e0bcc0da84c68a1b004c65980bd084b07e487e43eb8e964dac24342ff851633140098cb3017a020c17f8cbf26fe33341a8c4f725810bfe17f8ccf07d632ec0098cb303e202f401382030676103c1a8871b21fa30a21a8c2ff199e004c65981f101060a2c6628061017a139c28285010e62331c6668cc90f8610b42bf874d09010bfe1f58cbb002632cc0f880830516331405e862109f214342f08cbf26fe0bfc2128c2907520d4466045e18a1a0a2c66283eb1976004c6598335067232f4660822d07523624666450d851633141f58cbb0c42004c659850d074a1342286c01319660fac65d83a5084913461458cc5002632cc0898021004e080c07383fd01ca332427e8ccd0a1a331a1f5c02d07d6124e9bf8cbf066e1d4a1f5c493002632cc268834319820e8c1f544d18106004c65981f1017a0184249872d1eea0a2c6628113005a0a841cd84ad993a3332249c28b286910961458cc509f20fae0098cb3010607c408980bd20110ece00983a519650d4619c833f197e32f49bf82ad21d50a2e017848d05160e6c0098cb3005a038c15082dd874a32ea145d10f199a004c65984e703f213fc66483fd022602f42818cc7010e4022093c12700e906861568897024f001414341259fca400205fc013288502e62818ccd0b5e331a009c0bd022600bc0928127025232d40418013017202fc667833b068e0d041a28cbf198232f465d937f07aa018c0d08cc5199a1344663902909e6) (ReplayFast.packedGroup 6 0x4dda09cc12d067a32f41a28ccf0c7e04fc08d937f069604e49bb829d8c3218d209fc12d067a32f418f811b02ba30a4661803d092e04fc11cd37f02ba30a415182bd00ea32e438c82f7271104fe0ae8c291986125c08d82b712d504e60ae82b7185104b60358203025a332480b8cc7199a04b4664811b024a332c667813903de07e465b8181196504e6193937f02ba30a402f87430e2230e2096c12d198a046c1a5815d1852080c7028cb900760acc1458719200a508409c829b07a63d9209cc12d198a046c1a58e051972057461482b300760a2c38c90052842333c9bf84070d3e04fc65e81390e1904fe190829c827301ac08d834b02ba30a41018da10a1a509c65b412d82364dfc0ae8c2900be381465c8ccd00760acc276812d199e08e419382a10a4a3dcc66380871f9104b61018507069d046e65f8139023604b465d411b82ba30a415782dd199232fc09c806d023605746148203060232e41968cbd20621dc4819813f0612331c04780e506760ce46678cc109de231a184c30119720cb465e8cbf023640c43b89033027e0c2416e8cc9027201b40ae8c29040613a44638cc1067221d4072413f845a0c2465f813901c6140c2838cc7199e426c09f432d86120b746648cbf027201b40ae8c290406433421682770a061a7c6618cc7007a126c757430185ba332465f813900da046c0ae8c2904060c02184c2dd199232fc09c806d02360574614820305460b1c1608cb919760c0618087111fee41948348cbd199e141c866430182ba30a41fe90aa85bb32fc09c806d023605746148203024a1aac27f8ccf219a14f465e832d05ba32ec116830105460b1c1448cb91fee00ec3889145066232da180c203027213fc16e8cbb00da433465e822d0d560494667811b06ca0bd41808771206604fca0d430182ba0cd461442dd85820cdc7b2413985ba1aac09c8cbb05824db209cc2dd0d5604e4662815d18520c24663836b1986125c662813905ba1aac1848cc706d6330c2148125199e0a3c180436b89aa14e2184c2dd0d5604e40ae8c29061203c41b58cb6860313e47e7934b045a32e41808cbc86d714f4198c5ed19950c2604382dd024a333c1988cc509f21aac09c811b0026080c147853d199617b46668cb703de402c1f5839b1ec10b7609c8cc502360574614820319920ff424c84eb0612331c85c902b0fb60dac65e808d219232ec16e869f0d4e148c6678db50662102c13b82a919710dae1678309198e33140ae8c291992126409c820306d632ec160913f0766432432988dd199d0dae08d815d185242e43e08fd5066b0abc8184309998a3324275815d185212641fe81390236080c04790c91976109416e84ab19790b7608d815d1852080c19a90cd06d20dac0348309054632cc65c83a505b912ae194852088ef50fc8229000885b0cd4a2844258272080c04790c919763324662815d18521a9c6678331055e102e0ae8c2907fa4fc2147c15d105504e608d8cc50272423408d813901c60574614943708fa333c664830b051e32f209cc15d18520a8c16382c1197232ec01d8139199e41a43bc8ff70f861c448a28cb70516332427e8ccd198e20eca12428b8932503a09cc15d185200ec0098203024a332466683fd0a7612647b0839b05b9046e0ae8c29051632ec2ee82a3058e32e401d8425198a1884311861f199e049435382c519920bd41fe849909d611dca078ccd0e221c4c3dd8ff70f6a1da484b8def19820e2c2058505198e021c2168d33027215ec2bf86b9095e046a205c621199e0cec10186970c72102c1858cbc884b10946648dc51eb23dcc271442582ba30a42ee82c7197200ec151828b19760ff42f084e70a06141c6668cc7199e0cc42558cc30862123c665858f084a32ca255c50b0936132c757842b281e19b438887b5095517860ae8c290bba0b1c65c803b051632ec15182031eae330c24d940f0e223fdc84b8cc106720d3a257c6570b5e12ba2eec28b197650dc6678621198a3dcc2ee8cc91b8a3d6427145dd8bba0cd418583628bbb0ff4a1b8ccf051632ec3108cc51ee6331c27a8087066205746148cbd045a15f466184311eae123c8468ccd05ea04fc84a8ccb20261d722bec63f0a1613d401e849b099610ac22b87d90c1a455223bc2a9045200eca07825307971db438c434f80da0394015848c85170b0419b828b058238b465e834f199e04b4662815d18520a3e1478ccc869f0b0419b9090825b0cdc09642dda78600ec7ef429f9f6a0a6a14ec2f7069d0a0603f8d7d27a9092e23b81b684233f2c667415da80a32dc9f48cb300c207ac1088cc907fa057415182cb05860b2465f8cbb197250cc1d2914d0eea41147ea8f750ec61e240ad85e106a60024289872e82bb084466483fd280a32dc9f48cb303d601841258cbf286605746628f73198e33346fb85e5285905769f48cb320fe501465b93e91966084466483fd049632fca1984eb03d605746888d69092a0e6c6618e2f019e0a7c16e415da7d232cc1088cc9280a32dc0f583fd0012057480887610fad092ea028cb727a2084466483fd27d232cc0f58061020e0a7466784ef1ece01fc65c801f0322092c662875f19760e9419894472299092e1088cc927d232cc23982810496215214ec2111992501465b8203106a0f2ca258cc4842317740928ccf27d232cca028cb70212))) (q (ReplayFast.packedGroup 6 0x30e03a8083196a00241cd8007196607dc005815d1852004c10180c31b3a32dc0ad90770e8a07043d8824a81870e6c0038cb31bfe05746148711056e049a03ac007196607dc0ae8c290736010c3848cbe806b00d440790090e22000c417807319861264022cf57198900d6005810f1992001c65980e702ba30a40428009197a056c13b8f7519861c5c417400f800e09fc1db400d8bca177a003c0070016057461480350016001c085800f02ba011400687bb0016001c0858cb7021e3324007857901ce0574614849909d638046998ccf198e4e7c65e832927fa1caa022c1970b1e3312006c00b000e0574614800d006b13c465d400d8e22057461482af0016001c0878cc9001e039c0ae8c291996163c662849900f1001e00783cf1996001c3888cbf006a32ec191815d001e15e40058ccd001a04fc0c08110800f05746148cbf006a32ec156800f0016039c003937d00e201e465c803d0932330c6648d9d1996103c30c85a52771001e65f80351976003c2bc839b199a0c8c0ae8c29055a002c27b807503de32dc6ce94090516068400380450ef101d600580e702ba30a402f83eb027e332424c917700020a2a01ac00f0016033c0b78075198a164c2ca803480eb003c0b78cbf0016039c067815d185201d4388937d0d2a32e205cc2bd053101d6007816f199a05746148cbf056e412400580cf040601d46608e050e1a0a842688cb8801b13dc3dd800b01ce0574614805f090a121c24c800d1b3a120c407407589ee002c07380cf02ba30a40fd82fe806b3ed4150400f8016039c064815d1852004c1018177001e331403a8cbf006a32ec1da83ad056e02e44c1403580ea003c662800b02ba00d409f9423022100d603a8cbf0646057461482ad001e3314009820302ee50e41cd800b01ce112c2ff828d2782330c24c8ff7017636743888035196d01d60078cc50026080c0bb800b01ce0574614810f1992126403a8cc1075e32ec1578079017309e438840758016042c65b810f1992003c6628013040605dca1c839b01ce0574614805f03da010c65d832f04ea32e403a8621199e1a9c16380b91986411c4178cc720821c042e640b98c3218ca03ac00b01ce0574614832f04ea32e40858cb703da017c2258cc304ee11dc65e4043801605742788c28801f004c10181772872002c068815d1852332c0c090b52266044482390e2801708e40928cc90186010c662806d023601d465d832302ba30a4156937f040604e465e800f198600f424d8127216e1c44043800b1fee331c14385031b1a0e84660400f8186010c662811b00ea32ec191815d18524dfc02f8431001e40b40218cc5010e331c2818f56801f010c662848d208a010c662848f02ba30a402f811b26fe030c03a8cbb0646010c6628503198e021c3948ff5055a038c09c8cbd040606e466082110dd2108c418839b07a20fa41438cb5001e02e40d44211823601d465d832326fe0574614805f0186010c6628503198e021c3988821055a04946648507199e1a8c81c82f501c604e465e8681199618e42c4858d276906e608d807519760c8c9bf815d1852017c0218cc50a06331c6668df70f0a04946648507199e1a8c8414139824a33240618043198a046c03a8cbb0646057461482ad26fe017c042902d2082049c66184310a1e0842093c03d0936503a092c125008633140ae8c29023601d465d82ad26fe3d64661803d024e42cc3e741278086331427f848d084e049c6638ccf040601b414e81391b1a32f400988510b5a33340f781f5196e32d40eb81b8853b046c03a8cbb06464dfc0938cc7010e0574614805f0186010c66282ad1eb2330c01e8fc882734fbc660412780863dcc66240c3808633143aa8ccc8087004c10180430186049c09c8579287205da021c0430473332c9fe8cb7030232cc116c1f91999010e03a8cbb0086332409f811b0646057461482ad26fe004c1018127027215e40bb839b278104fe310812c827350ec0218cc9023601d465d832326fe19e4096c125199d049e08d807519760574249404388e6046c03a8cbb0646057461482ad26fe080c9f98127093213ac6678043197a02341a080e500d232cc096885f027104b60fb822d1981010e03a8cbb02ba30a408d82ad27e6333c2398127025a33041a3813f045a32cc217808b008508b61a3820303e207ac65a8cb70116444c072413f80ea32ec04284eb02ba30a424c811b06460ab49bf813980be04e2096c075197608b40964139901e04e2096c15d1852126408d807519760c8c156937f025a0a1c7fb81398e2201e2096c075074232ea03ac15d1852046c9bf812d063e0d14667833d197a04e46648239198a126403a8cb906964fb414e8cc3007a0adc0ae813f185108e609c8cc9025a0cf465e8345199e0c7c071811b26fe05746148f5719863dcc01e849b198e08e42be413f85161c648028d7280eb00ec15982f7270201d209cc12d067a32f4042834319820d14667831f023605746148139198a3e341688f73087a331c27a863f027e0af48ae839b03c60eb465981f70e1104fe65e937f02ba30a465c82b321a104e6096833d197a02141a18cc1068a333c18f811b26fe0574614805f09f204fc09c8cc724e210cc26a863911d211ac9f7805b0e5e32e484a8d7e827304b419e8cbd068a333c08d937f069618fc09c82a3057a) (q (ReplayFast.packedGroup 6 0x1abe35787088e3f24b409b8b048e13198c1f98a3f0cc62cf41fb86ed925a2c1456f844d26821f9c424924a8d734f6459f46af899215542d28ff10b751aa669786df077e3c72351c685215d1a5635f86c518591a0e2a385d50b011a062e792548cf31b3c2a385c50dce4ab42c0466f8a8e498c75046539762300a324c0e101c6035c1c29301083519160a1814f0065139e08684e68c831b549194633896a4f32042c08527550b7603382dc85330ebc14c46238b4a4e9a2ffc33925c108d628288ea83bf1ba411a40ab83be02aa2fac6df012d17862a693a48bbb040c39245cd988e4bf22dcc3812595165636591fe8b2716e48f4458f96c62db42e78b688b1b474459441eb83d608522c4c1f1271d068e8089045282a068a1b5c4fd06d515f61028d8c8af71af47e240c19936030478b453b8d761b0c13c452582a239d2291c81510921abc308441f8bce107c2d8452190863ec2286ced30dcd141e2d48fa0880f16a420345039a3e49c441144f1840a06ea273c501001113460d38009215d101e75a854d080e15c2265d2170a5a086c11182210dea1bec35686e10672485420d44af80aa44e2256c5a70b3d12ae2fd86248183030479444939abe14e42f741cb826e072a243c46708da015427044858a363ce2241cb4b2316290a23bca4515260f145a7444b8896306c33a8c20889719bc3388c1888934acc5a942bf983e309c3368c24850b020402f80e919ed0046074803700e21c4439e87bb0102017c0fc84f7224215fc7e4801102c20a14243428182120afc140443f8cae4872216cb0f026e24da214c5bf0b76081435e86fc884b039434785bf0b7604ec35e86c1238a1bf46b3865286030c0415882ab1c6d108e328864b06821a6a207c08520950c261848cd519a5102e21f914a880f17bc7ad85f087fb0ba412043eb86e60e421f4c3bb077a0d0c14f417586ee05d21e9c16f1f7e015c9808fbc879f15544b343b380e61b0462943b1816619421d6c4eb08910d9e2a78966869f14442e88f82808b180403984051df208c4029831100890cf636c8e210c510cd67d6833190ae0cb63d087f525720f6a18bc5bb03790c260488cd51b220c0c6d143019c960ad463d42ff83d6440217dc0590ba50bde18182f91c7d0bb607f80ae85c701542e942dd820a3c1a0afc0f302be451214ecc990df10a66103834308350a3e1ea8d808247048c8e7428d8bea13fc2cf428b88f648b47d8428982a215cc36285510aa64ad41cc428780a24802055c0ff00a202aa13cc077091d09de2ae855b1e9909d63428316849719ac7e042398cce198c506422d9762304a108c03105d60bc41a09140840712e477341f78c1201ca0e0c6850ded06e63448e4e835311842ba41a186ee05341cc405780ae01340c9415d87da10820adc377256104fe18e83ef2382138209cc08f00d60d145cc412d8b8a2fba095cbf517aa3002093cf510bdd049635e86c50775046e23d862a818732bc65886eb1925030664d849b194102fe300862e817730d49c3864a8173025c9db80e4810f15349d9407585c61942039c4b90ca1011605480cf02063e1c176404389ba00d62718013820602a2007cbb10dd9002e36186bb077100261a38dd4800f1a4c34d85050ca1000e26c8e248003057400180010016030c65f8111064e04b2001c00100160574614810b197e0c8c65d80070566000c65c40078002002c0858cbf064a33041908cbd064632ec060800719660024662800f0e2241fc6b2400f801636740ae8c29021632fc0048cc50932039c03c400980020c946608321197a0c8c65d80c10016039c06880c902ba30a4009870d07560ec478f85791306359438840018016000400490791b3900260038cb302ba02fa001c00b019e08bc151829a80030574614800f1976000415182b7056a32fc65c822f2279000611c8001001e32ec01a80071966002c073815d1852017c7e480030076402465c839b001100d60098085010632f465a82370255003e1478001000e32cc01a822d001e32fc14780071966002c07380d102ba30a402f880f205a3f248768711208a00142bc8079051211ec1b34035800e32cc00580e702ba30a40428083017632f465a912b1fc5003e0038cb30016039c0ae8c29021632dc0f590fc8003001c659800b01ce03440ae8c2900be33040fb8001197e043c664800f19760ea413a80351971003e0008043197d0006007815d1852000415982ad00ea32e41178cba8003002c073815d1852001c6598cc103ee00046e98cba8003003c0ae8c29000200ec65c8009845e002c06780b88003001c6598cc103ee0574614805f0016039c7e4800f1982001c65980850002002465e8045197208c403a82fb00e501d600580cf02ba30a415182ad053232ea039c00b01ce05740388c28808b33040ae8c290012001c65981f70016039c1d1811a801f001c6598cc103ee002c07380cb02ba30a4009839b001e32ec03a8085010e002465e8cc7046e01cc661916d19720114664810f023632fa022c013010a32f411b8087198e002c065916d197200241cd8007196603440ae850b018632fc08880450e221cf47f78579216a12b4662404580160344a0f80448237056c7f0937c8187001c005815d02160632039c075001200041cd8007196607dc00580e702ba30a40618cbf021e332424d8e2b00e5) (ReplayFast.packedGroup 6 0x178c8a781a707de13141fb81bb1bd637c419283f300924a0c2c68449054637c417a80851bae05fc0c28e070cf6362c6a885d701020e8c6748fff0636377a040c08101da0d348029012810b07b43d8404987e60fbc26283f703764a0c1518deb05ea31340798049063e021418d8ce92702238a042c31f1bd6313407993a91bbd01261f783f7037637ac62680f305ea012420d831b1be2377c19293a880bf169c9de40498376106c6f58ce9189a37c415b80ed006e0c949c140158b4e13141fb83f31abe17c46d493bd002a017c0d3804902de05fc07e80851dd63b347718c8503f6135c80b92830b1a112468c831f05460a1207ec5a7009205bc00a84c507e602142138eea810b169c2f8804902de0fbc6e793bd1b52357c0428de1257e14ac1f986af0cbe11da042c3f30f51012602f80150b4e4ef46af84070bc615e41fb83f305ea167c27f82d100920c2c18c8315010a0c7c1aa8357023203f47dd84e3092504661478f0481fb066433d834b0f0a08ac07e85891b92336462280e90f6903f639f87472066201416b86eb1e2102162d3859f09fe36a40728019004e055c9dd847c80bf00542d38da90be2357c2f1857907de02142cf8f6f09fe0b447838651009217fc1ec90ae80933bac77181f31b5500562d393bd1b5217c46af8199080e178c2bc83ef00be02149aa859f1ede012427f82d11e62370c78381f50b123b043a287471faa20148a7839b03c603f42108343068e3a8c00a90c71e66400433a85de81fb143c857408582de373c38a90af083901266d484c50af20fcc9aa859f09fe3c1c1a580491b9207d42d784f30dd61ff44008ff5010a31140c28d4308f240dc9588cd906861cea024c5791b52167c27f8f0706960c847b784a30ca213141fb83f305ea07c42c4873f0e8e3dd48198769100a1bac07e8119265a02140768caf1a7a0614024807f063636141518fdb0f09046627a84a71e6e0b6c273819d10d103f62c4873f1fea07c408c81a501fa13d479b84e70032009c473888902ae04dc6c240fd8b121cfc3e68f7503e20c84996808501da32bc69e80fd0bba1324791842b09510d2e7638da703e707d42ed405f8b4e17c42f184c50af20fdc1f982f50696135c189831b090207cc02f828f0f0a10e476385db1b4d1e167378d970bb716bc27990f50b1110e62bc822b05ae1dfc80885891b9216bc948858c851f3b047338dc304564f4c2c4405f8af205bc0bc817f00be329c7608e67056e03cc147405f864a07cc21c805f01e6176c6c28ec71cde08ac89a45db810616bc27992a889033c447828eb703ea16bc27985db0ffe200480880850b12324c0bf8db28697169c2f881990bc615e417a834b1e2207d42408db30b3e162416887471e0a2014375c5af09e6176a240cd2302f205fc6ab8c93056e363a1a5c1a70b4e4ef42f88d5f098a15e41f982f50dd603b4948834b090211e40bc817f0872163415b85af1b1e071c6c24481864a16243a2900525060a8c1a64479884e372221cccaf084f16bc2c6434b8b4e03b419281f306964ef46d485f11abe020c0cc84c50af20fcc1f782f5087205a46e7817f0f763dcc27e90170f7e109c94184490b1a4e64151834d0f121e14815904111c632bc65085d708f212023dfc5a71b520fcc6fc82df063a4a0c3dec25904c600ca3ddcf31194e11242c682b7050b175c14244398b4e13142bc83f30b3e0b446e184490b1a4cb42eb8f3085a310e416847b5810616bc27992a9265a017c62246eb9a7a36a494892830892163415186eb0b5e34fc69a93270272344c87d8d0e8f6303dc1a6939304291dee3bd89368f5f3dfc98947ab8dc63f4c26747a986aa4a0a3bdc3ff12411de607488e28eeb139c2f847738fc23a623b8ca3120ae28ba3b6c83106391d9607580988ec32b9c1e28a808c7718ec16c475f95ea11447d8870f26811d76583867516111d4e51a91f915f51d369ab861a898b13142aa83f707de34bc1df85bb1ee6327a3a1d18d147d13161f7874307e6131452383f3098a28bc52482f507de1d34697819920ae1e848c844c58ea613123aac62d167913161f984c515f615544b38b4b0cae195459e8725169d1d4e2628555078a2a0c1e4896512ce1d543a9474d94fa1d345184755952218b432a8a928ea72a3432b8a908e9b0f147b545998aaa16623a5c51b1f051d0e69786df0df2081414e472f858245f418e46afa6c22bea2ccc5990b75131626285a50aaa0fbc1fb85bb0d5e13142b8845d0b311cae23b87258c5a4a0a2ccc5551a5e0efc2cc47098e1a0a841a288e8898b197c2628b0b098a197c5a784c50e121abc32f865907ee0fbc96e826516921804392861b088a24cc9a087e723362d42262c7090d5e19641fb83f307de131439787430c5a1d2c30a8725079225ac226872a8e971014241474387e618b498347319fae16ea397cb0d05ea3dac26287090d5e19641fb83f31af62b9c49a8b4b089a4d0420287e904861e541f544c58e121abc264855507ee0fcc17a84451efe16ec98984331a1a1314351862d0e562c347b5872f1af615a474883ea8e5f1c241f983f70e562c346bd8ae712fe15a400087e509a60ad486f472ba60e0f244848981233a4d02394ce9107211c962aa8d2f0dbe1be48f3820512c51286226851509422f5c2b4806f21b11c2635783f30cbe1eac1f9862d1489)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c2a683f7126a0bd47b5819d11a6235c26280b5088a118422c823f0c6a0d7435685290a623d647a88170847f2d142fd866b0d0a09345a982491ba2204430841718c9e192c11f82df0d7600cc07281710b4109365a285fb06e6234446a866b0d0a2d4c36985c90b9a374442b885910221e84419832d1036184482b854b0a92189c1269066848b0084122865d1679094e2d28570848b00840e58b0d0d3e195432f8b4b15f618048e58c4a839702d401083f707e60bd40e58f6b033a24d20e7c5fb08a23b120e5c5450ac23dac49a88d11af60d2c74c90430ede1f7c3f4832b0fe61d6c3ca85b30e9e072c1f585c70b9618f4107822b081d046651d891f033a28c205ac3f30042291a043c5a5010d02461fb893480930c4c18d861b1a1a1942010c4c507ee01240108091125624bc7d88841078a1f844908e1b1d3224a2048c4c500420a141b9804907e60f24048819d12e647445918fb1108220fc3c887e107d6090c05a8b211c362c042b484450c5a10145938655164902d636688b9116e17ec32b860f0e162c942b48541160239d42d28143029e188c08c8324812300840248285098a0f241228b2312e60dcc17a8fb110821d5c3c887a1039e0fac1ed876f0122090c02082cf065602d418e835d164d09160108049050a0b541e283c906e60bd4122825310821b9c7818fb10d922d1c547834d0f4e49cc1ed425386e61d5c3c887a11f5e073c1f583db0ede0104115832b04a60c143b586590e421d92122c3730cc609d41f58245049a0f7442087570f423ebc0e783db0ede195c3b2832b21c10f761b9827507d6093433183c51e063ec4547834d0eb61e9c7d781cf07b61dbc10687650656510438e434d8fd23a6470d8b0684eb1e3c3ca879f10960f6c7818fb10cba195c1fd8b47168609d45a042d58042012400a84c505a90d2e3d187e31d310b5658f9267165e1b3470d8b030a8a395a147c77310810a161f78abd07de13140248285156a2ae48ac8e98850b0fbc01083c51c3629f20e6c54d1cea16943118645023310c42b84021802a0fcc1fb8021110a0462010c0170042019c0348f6d031a06542d2815682330fcc1f78a310232005426283f300920a14913858d033a0a3c8e98e990fbe1fcc0e68e690dbe1122147c11907e61314142858d033a0fdc1f7854d1cea050c2d28571037a28bc5208fb110821e849bc8771074211246f186df1f6a4dcc32242859c3613141f98a3b002a1b8c08c8049033a07361f98a3d146e3a643ef87e70fe61e7c4248e6914921be41fd8eb10dcd04661f983f7123d01261fb83f30092247c0e681c30416046437182d5002a13141f98049026228f451d8a3702de06341428a491f3239a2142c3f3146622144418a3d14823ec4420884710921f843fa87c9101a44c43a784a1088a128c51a84dd0df21bd40848419044249a20e6c04907e6131451d8015147a0a140ce82d5146e28cc147884110921d5c3fa880d039a1d3c5eb85eb0122128c9538a34866b04148b2424f8ed2093a08cc11907e601245174325a60200cc3048f5285ab04c473a413580324e42024c1311cea0122099c48d25cd012608c8325150a1b8c14284c516020fdc494819d116222b4024834d0a821ac40998b090c02109c19a86c708664c048cb8f5d194904ce1428015098a0fdc024832516062c04494834d085615243588119150a1b8c17a8407033a04cc09a88ab115e0dcc82183dd07f60cac16a834b0e0e16d43bf87ad0ff21fd431d885d1012311c2f4820d081910ae35883f7125206741b984a3084e2c24203863d07b9109e7f682cf0ede101e7cb86e6869b0fdc1928119150a1b8c14284c5160224a40ce801516060d344208fb1160d0d363d087f5208616cc1fd834b8b921be4587433587e6186c1329306864b0fdc024828506e6131409b892b0a8a0f244848265125e1b347d888410fc220cc89885f92379012626283f70092158409b871f1256151409b838f124a48f422887e50fce148a024c1311cea0054262811916062c045828a850dc64a0432e865716162c241ae8049161e0b6e34286f4809317247c1850b00910a161f783f707e60a12168c563088a101208cc3ef07e60fdc08c82858262248c51881371cea2ad208cc015098a0fdc1f9828502320e6c09b8a3d14760b4422483ff022b172408a42d1833a069c1fd93790f46210c147cfb114810a161cd813107e639d48e9428184020a72125c089063907ee210833923d907d627f85ee83e733cc43541ed87de41ec3b641eb805e007c0ab41a5952e0f1c4c04119878a247a08ac19d066903f609283430af503de06a93010f55016e02d9104810b1dec491404984961ab200ac5a70bde0fbc26283f700be06ec2d383f305ea101c00a804906160c6418a8de719d2377c0208085229e4a0c6f882a306ba0cac23b80b58cba195418240858b4e397c0b78da90b3e4d547b7929109fe4ac452d8ddd050221f2024c015080e0fbc26283f700be06ec2d385e31bd60124042832506420c8c1938df11bce378c704808d00d61dd2042c16f1b160e6c2bc83f707e60bd40428c4d022a03f405a80ed01ee33a46eb831b030a377c7ff8d5081fb03f41a6411585621d046ef40fd8f121e2c8088763022a07ac6a881851bad02160b7806f01e64ea40c98ddf229602062ac921a8093169c1f7805f002a) (ReplayFast.packedGroup 6 0xfbc4df45218e9e2b7c55886650cae198c4df8ae315aa0fdc00a875701b2249456c8add15b64d1457085210fed1dd656f86650ee920163e6839890074e5437b44e789ce1bd2400c15118b91ffe1aa835b01c91ff62f9937b05391fe60678f688fd31bec10091428fc71f6c57347dd8b5208923edca81078a28ca3ecc7ad07791f5e7f8882284fb3d2c13e86fc8b9b081c2d042ff806e0bfa057c101015d005e00b85cc881f005c207459d802e16722cdc0170b35158600b856089cf005c27341e3802e078a1eec01707b9073600b81cc8f7b005c3de4645802e191207bc01701ed192600b864889a3005c26843d3802e0f4a2bec0170af9132e00b84ca8fab005c90243b1802e0ec2144c017051109de00b82768247005c091419f802e067a05cc017017106e600b81b88f9f005c80b47cd802e361a3e5c01722d9002600b8008899f005c26747c3802e4f723e0c01710491efe00b91ac8f77005c80a4221802e08823dac017239108f600b823c82eb005c0ba479b802e1e6a2c5c0170b151ec600b92be8f5b005c98047ab802e4ad21c2c01707091ea600b8f068f4f005c6c6435f802e0d7a39dc0170e75086600b82188f47005c7a640e5802e0392019c01700651e5600b8f14858f0b1c35644298c0e4a5a212c37d082230f2101c5bd25a216fa06cc0170d0a38c425c820301b21e3c21482df06be3e74212478f8d0a12e41018c3b05de1aec19f81c08f171b8406d40d9802e038c06880e101b11e2633288cc8f0b207437a477f8d0a1bd41cf90730d7a1b844808d670b791dee09d85be8eeb0fcc4df47738d7e1b0c1bc876d83823d2448047658bfa3afa3adc65715c51d5e296868523c51d3e56f865d15c91d1e0ce876e8e7f00b494e47298d7a1c8c056409d813a138238fc3e30b811c764b393b10d821c5625c8073271616fa1efc3df11d111565af845516e9141e00b856122e600ca1cfc6c10d7616ec32186f4873b0f7c48042d78d8e02ce00b80b281b7005c75284e70de9036625d84248197104c34886f6812b11642b8406d80820bf4115809520de0b5a035c4971d2501a62fe91a480cf1a5c37a40258b5a12fa011c6c50ae9005e012888300d601a403388d323b60edc2bd83fb004601b445986cf0dce21043d087e1002e42b444c9043033216f445b819d10ca087c283818d115a04c474c401791a6009444191db00d201ac1db83fb002e233c46c91bf118901b6034806b0af601b46524023804a220c8ed806900d615ec0368ca50045009600b8637002e009446782690cba22fa012c01701b6032c0358067059a0fcc1b4401781b60364036806900ce2284462839f1122476c44183ed1132106c1ce88d907fe005c6208dad1b321a9424c8db0802f234c45088c5073e476c4418891078e21bc1f68899073a23641ff80d901b6106c036806b00ce009400b8e83074a11ec63388b30c5a125c7448e810b4a11b21cec39f23b6220c1f680d901b6106c1ce81c111960fcc32d887a873f0e7406d80d900d601a41de83b706fa108437a806b00d20e741de837d1132036c1db80d9084242a444183fb06de15ec46988c50d9a2284036866b0d0a232c2d085fd116611ec31287271032151c3d088b7241e410a1cec8c5073a35841cf80d9019601a403383f5044a4ce40ca439f91a635843718891078e21bc1f9887b0cca18b445f439d873a22cc2d38da8873b234c35d806b00d20e7437083b711b24c341fd8fc30cd619d446583df0c990e76450847b11a61b24036806b00d222441e3886f073a3a746cd862d0b520e7c38a439d91a60f1c43788a108f601b403483a5073a36f431685a90e2b22fc45685fb08a21c2e2a18ec48e0f30ec360896685670acc63845cb8b9636ca378c19d24f51bae325865106824e32358c105031638bc2bb467b8832069a0e4c1c919d918f64a589450baa253231dd26b14b9103e0459192839333ac0e481c319b50aee533840f14d1013602682bb00fe033ca0c45ffa68204dc39445df946625ac1e48ae68bb7020c81045d7833a36ba0aec0d302b91676371859d218a1b140f140ef81de03e467d45cd9e2a15d20f1c1e325910d4604183508b973c442bf8efc8b8f2a1c58d83c712e116d60dd812e8b670ddc1dd45af8a8e2c022cdc6c70ac315742ad80328a972a3459e83c712ed0d364848921078e24d2076c0ed007f00fc1a64549878e2a4a291c2b5228913fe300842289eb15b47b844e78df217c427385ee89e7452c989861a89af038425f44c58c024732254c07d04460442253c5330d59128606680cf22861bea240c7e1268111f65f6847b183511e623d8c3288731824170864c88571d2413e83b8884f157409743e7840a0f9c4b1440f94e21754531440d97b6301a203c5c90b8a2d9a1eec6070c1219121d7c3af01790f6e2aa859a869b045c0e38eca8697043c29e42bf88960afa196c4e1226e1372195c3251736199c50d43258cca198c4f74305a55e0b5650d865b18290a167c088df093909d62fe8ec484a70b843048bf6849b0b841204249a7661b0462542458a8e171484f423f870243920e5c66b0c8105c61708609048102d63f38e9880431b4c2e486f0802b008400a8b35098a00845948021048a2d3c0b8862d0042072c58680b51c364a1a0b8c02103962c342a6825300422cf40e58b0d0cc62bec32b8b4b048a)) (q (ReplayFast.packedGroup 6 0x2ca07fc53101fe137a31fc63f180d31ee79d8ba90a2a303a615c9610cce262a0e4c1c9185501b66268c93195a30dc63c8c6118aa03bc0e2806c89373c2c24d8ef4892b31ec24a849709363bea63dcef3191612647774001986630ac24b8ce3000231ec0e28d4a99033dcc2878c3498fb40f42114c7b9ab2125c6ad4349869203925eecbdd0562321477484991db931be04f853c8ee32df45ad851916e10aa6302861a839307241548770892b323424a8c9098db122c6e38c34984f4dbc9b188e880d701ac1558c2718fe3b5424a8c7c98d3101411e8fec98cb0c8c1a84c479e762ea45e79285181d0f2e1e58dee988b001c32642b38c9a193c04780b2855b0acc8698c61055a394a159ce7d056638f2608c6f30dc92f766308e6d09323982223c05908d901c6223832300e200dc5ee463f85560abc31f4c07980e0adc6084c4198820aac1578c84988331c415b8e7c985b30b463843a598820e941d08db29883353c744407181e60ab41a990a700e1163e6e3844280d701ac2c74c399f02281a5e5c569179530b674a84971d3930a61e5825496e717f433687268f4b1f2c219826108d9163e6148c6e880f1e942c7840716e530a6634849518d518fe87c8c890c7e31d2613c2af00d701ac24d84991d1d01ae0358e9a982339cc73f8e7a980f31946364bdd807a34aa096c6fb0dc904ae096812a97ab1b0c22147b38f661f7a3b2c2d3140104ae5ee8c110baa04aa096cbd5025a04aa1bacd410a861b741ba876498070cec34b45178a2e2fca600c51717eb11341424bf3889a2fbe23d828487b71b8c2d3816f07b52f6e3e087ad1ea52f4e5e9910a97af2b549148af497a7353422f92ef23c2014c00b93c70152034408184c71f112e6601781b6928718cc3d646cd8d9a1b3c58a472b8d9e250a392c7250e562a425bcc3450ded2dd66a6910b1896050c0a787c08e571cac1f987250cb6269a395cb750caa1caa5b1cb6326612dd632b92bc8047008c1cc47e39a9a1f8a392cb7916ea1c944e78661169218b48d447e382a21f8a5bcc9d716eb0fcc392917496c709bc00b47258e4a2c8c3928b75078e18b45b14b758e4a275a39cc5a50e712db62d384e696d306747cd496d878e25b2392c0150e492d9e1af86ac95bb0dec1bc861b08b6118c01949838faa1ab2421cd4d278e210c9d949438bfa0a2a2d7cb110b5d1c9639283c712860fcc5b1862d1645250e1f989d68fc7117c4668273130615d2392c6d1078a1f8c3738847102e195c4a1872515b92d9622d858a96c7196c4ab4b5988ba162a5aac47b0c512c9e32c895a9647196c32a89d0963f196457c4add947229040348a44919b312c6a688cd22152b6e23d867889cf1b7c27346838daa1a0a006c4ed00190eb607883ac87cf1afc1f34abd8a5a139227ac43509e9148e01d852295731b7c6d242738aa24aea0f7c23104e5057e15b815e801b07bc00641bf837e4f7a55aca0d16892ac61bb930880d31b640344a939612350458b4a8f904613040708d2922350f9e36283e70b7929fe9bd85f294e31b1c861856d265129a636285530aa21eac1cc46b98d7219944da4a67a5d22c3a531c17b0599057606a815c83531b1495d8379105606a42c545af8b5e2bfa140c2810df1298674c8bd292fb00bc26045498a9225f2337c5c50cdd1e0609b8d40834f069c3c090ae94b7065c08e8194946f3a646a08bd8881b477420647719a8e33746728dcc823304643b84a0d951e0f145204a03a2623e045ec49dd844603924ebc43f24262ce24b4c3c712d1015e02b827a930f196c4c347318d761cc24c1c5530f4525c64b889d70cb227724b8c65b0cce2d621f3c3e70df1258e22e8379105525362d2854d012a191473a494b92962de432d89de9297195433089dc928b292c377474f86ea1d3a4a1c3c5147d24f61f6841c925f196c49e492b91c61b8443b85a901711cc636087310de9249620c9402924723a47f6868f097d23c64848969033a25ca475ce47138219644e748e78d860fa2256c16f0959238e20b868d2069237e2a988d291bb2be433389d091b315842dd48d384d6097401948c78f2a231a467c1870bdd233630186051055232e1fa80a8918f191499245ff8bfe158a462c60114b522fe5758667138522de69e8caf1b924d3c70348b39a7a381c0e28e34915f38b40ec864c915b1a1c81e48ab82e60fa2450c29b03b23bc235bd2e1076d17fe2a2854314c21adc2a285430bfe250a44cd26f1f51225e9358b2e912305043d1488383260cd40c8487d89ca14a6298852901c921ee06880e1044921de37084190df121d67c88a5a90df33e488d939d077e42fc0ca440d881a2fca434c2ef0c9d21960c68e2f0ae9217e2a786c690ab4ccc42b485183020ef2427c16b076d21365d78c4690570554415484b908621162b9857108b21912421c5510f2a191423085768f1b1e3407242e389ba0b8c270483d8f6a051c0c6483b8a5a121c9cd482f843606522f0c5e1105d20d67ca85f6905f11ac39c41bd823e06f2416c223001120ae0a28032904f0e049624427835a109a412c26703411b5e54083c712d50cc61ff86d70b92067419847758eea1f8a144c5a9051120760a083989023169c90848098b461ce23fbc4bd0c951e962c785c90baa2d923abc5d510a51d3e16984a50a8e06743d285b68a432b9c2908adf0cca) (q (ReplayFast.packedGroup 6 0xfb41f9862d00461dd435c8467083a0bbc2048183004616ac1f683f30022143c36286bf0b4110261f683f507e600441b4862d00461dd435c8467083a126c32181970326241443d87f91132102428792228c870fd41f983ed083a004401183690c5a119c3ba86b9015e126c2d589e90a1e125444c86a50d560634981864304ce0e4c05985908c870174166870d05650da6011801107da10741f98141029a18b4233877506d2062403e86b913d20bbe28791ef0a6e035c07184fd0d0e0bbc1d8436987e6008c00883ed083a119c3ba86b906d224144f4850f9ee6329c0188cbe86d30fb41f980230d721dd4233814d02820e5c1ca8011083a16ac4f481a9011a023c1b4864e835302cc9eb84950d4a1aac64440238022008c0d481f39d4e0a220d4c02302a20fb41fa850f03520b241cc41a9883a1b0c0d48c730e4a4bec0f9450f87da00440a8862d0eea008c05882731cea10741f983f5258e1b9424d8a69035215cc1cc86c704b61eac2fc860b0d72259c2878643030212bc097927d22f5190e0c683bf0486111415e86430a1617743528ce10fba4bb44a9822d1d151f76420884710261f24308849d128e11ec4a74643858e299c335822d0ca62aac7e1828b17c61994505450f89aa190c163449b9b9e226c0c640b1a62a2e02011c01102a218b473a83f307ea0fb4011813522f24dd4534828913d21b9440286c3072602ec375849b009e02c40c6449b90f642fc88d903c81630b140bb402382a22e0401185770192034c6e787dd05920632057c0af22a202c43568495003e143a127c24f0e250da63538369059a0d1411d82a086d31a9424a849b27ae371a0a2d29906d1004656e814507e61dd4134801112952d667b182cc95bb05143ba8269080a1c945734ac983ea1242482cc991de91d962e98add08cd051648283f3028a0044564423588ca2d6205fc185031217c2008c3f307da18bc300801107321b1435f837906f6330a008c62f0c0200441f983ed017e30d47f68423198232f43a485010d320b3205fc059072a18bc05f801107e60fb4219846909aa08d434cc185180d08d63008699046a193411b82e5059a3d8c2f94235846a001c14882408d3318043848c7b17d102fe05f862f18e6125e232845d0b1605441cc414587da10741f9814519221c9434982bf25f63bdc317861b25121b0c30182f107323ae43b2844d092e3c0496a8afa892f125c64b81891e2505161f683f3004605540a28c910d3218bc3e0861a9923332431746998e4a035406b8698980f06242fb4b8194d215d25b2c3bf0b792b7623686bb1989299e1648b8080230044482c2690c5d1266658857480232414735801107321b0c56e862e8697118c5b2401187da10740088c0706961c9434985ab057e4bec789434b980e004409889051cd613241f6841d07e60fd40a0814d01661264648904f02f601f40c49351088a4b1c6628033088e1834533834b1941324648283f30022301c0a68141093239ac05982cd19364a640bb8f630b560652008c3f300222b263928ba28023301c00883f30c5e10140988445199a122633089be802324147358c0707da0fcc244862f080a118c22d83f50262111453381410066180424c860d09921074008834b844e0a8c72c834b209e0b2c69190f71d990d2e656887f06960b32008c905180e0fb41f984890c5e101423183f5026211145338141093239ac22d80330c020e542c8818910fe0b3492d834b002112663868ac8802310741518f5f058212645c08ccd0d4232446d88d211df600447434ccd969e2aac37388410fc215a45854c07920a23343174ac9980e0acc1a28c44920b0fb420e89051591332e0bb818c998710143848cb317d2013c63dd299059924161f683f3120a0e6436186bf0d8a0dec1bc8be9253218bc3848cb317ab01ec166490587da10744828ac98e4a4bec39285350d260afc787877198f61dc2482c3ed07e605443178601080a0164234928d0866330a244cf73194e10f42448422913f34a4657487f81c603446228369046e0b3203bc07701ba3c7a34cc699011a107447c887f113e241447f92fb1ac512667808f0f0932325a3b2cbcd0eca2b22128c6c517a90016128800504ad3326134840485ab4abc16a4cc78c0e331610888969987108c0718be89983033c068869a997f181c64e4cbd86760da265dc07d032d32e6164849497130b24060480980fa088c0ca46539012194a5abcbc1176e27b45de49f99d32350411c8b8893b727e4331866513c51e263c48b570cce276a65ac4bd0885299e97d8a671556325686e86e69703325477f84991e19113e2278cb5178527e64fc8667170132de332866313810b5639282d49217146c4854cb5889a11445cd444f889e11445c34cb3880a08f437541f3913607ca646c0df019a3232658c6c118e61e52657ce591a463a247668e65214132b67858c9309323bf224dc49b1925329e246850f1ee6038c4344ca1874a2a0264ed04d0c9502ee11e904d0175326e06f80cd06d1326664984971df90b1606f80cd05d6193415082c5059932361b493be991319343a482cc981712f441147238dbe1c8a5fdc6331d4a00ca5f4c2eb1889173635f86c50b99225e25b86509013225c5fd85c517d1194e44b8c0a8bc319843328c16845b2ec411686530b8a2fc22d1c5a3101210c42f04c079cd6) (ReplayFast.packedGroup 6 0x2a16aca6714c6059c413927f076e1aec44e820506da04be0dc864c80030b1450580c3064e099c12d862f00020fb40a8849908d64dd411e8cbe81870ddc647815b02de298414a81410ab204bc1f691d880030c9c1cb800080e3158465a400194160b14193826704b618bc1f6800100e2030c28782c90cd61a943c480c10b560bc47e183fb0be606041db40c39db211bc3e58cbe80e30af41934001858a0c9c13382bd00020acc32686bb104d000631782c5064e099c1f6850f057a0fd4505900704b61a7c0468dc11e920edc1648167077e1eac000846705e2030c3c48071185900060c082f11e0621043f0846713b61e24000889f05de0b5244fc44d08a224ea3b2d04f09c1031e7148dd71c2631547198e231c6a13dc07a80c689f70ddc1de9093113d0bc69ed82f0881b0b043564327858a3174098837707ea0fb4505862f104a05440a087cd14c216544fc8a670166298c662829304820b94534850b0a52004c296816b0eca0edc27186e707f6128c42087e1064e214c5d7840d2432101a193ca3716ad019603284fb0c42384c6f18e3d1cfa343c0418307064e403a534ca69238211b426e4a698d5a496c3b284e494cf00ac236931494c702cc662803294c320941bb8c8f02b6057414980b303c527e650583ed0c5e0b141bb8c5d104a05440a085950f9a04c44fc86e6919f233c2f949f993b61c3c4fc47498e923d249498a63076d1f3643380b30f9a1af42dd84bd097600cc149824105ca28741db817b02d61f541664a1da3b216f250bc033097a0ec23fbc2b3011a02cc3fb8032941718bc162837707da1b847188a0b04b6099c3a882bd104d282e31782c5128f317437081c11c621a141f68377104a05440a082b30ea21d249c2803125621dfc2af42c58c5e00443928a0b058a0fb40a88773128e0e62505c62f00221a8c39249538d460042162c2c50c5e1c941f6894f8022251e12d876d8d0a0b6c35d89011e921bea162c62f00221c944a3876d06f20e64098877f0eea49d437388410fc20b145828d4114c1252e25f86fb01c2450a3b6c3ed002238c4342876d073205340a082b300661d247a4929304220b340bd83a5151a198c541494787da1a144a3801d005a0de415983990e92061c0c482cd0d5617cc2d5494787da1a143b68399029a06240a082b30e92497c175476d8d7e1b0c3b649198c163d4a415cc0b1055227e1bb83b918ba0fb483d878691331b8420b905c8f57096c2b091730f551f761a3833f0c991f362cd829325f209023c3ca6307791d46059803314a6192c328869105d51c56742854f22e600cc4b393748e0f29a400b86c71f222012321ce8510be339c7c887cc8bdb1b843ca80170f9a059c87283bb083206ea22bc51b08ad126e24d85e1a3e221dc04d84170ea21dea2cbc56112cd126e370837710ee026c752839f0ef6166c380825b17ed12361f385f101b60e6435e819b0b791026694819b14fd0e561cf89670e2a48ba1b4c3690cc2199459d436993a219744e54303942e129a17dd20321810bc65ce866714390bbe4ed86650cc644c44f342d593b644c411cc239171d0b163328cdf138506a65bd8b5b094a2daa0b4c601048231a20afc66b0e0d03b67b991570c9502be2f682090f61017e2f08a290cba286a011cc47089e3c82008c0110c5a00440b4802307e60fd402f904f00f601f405780bf8a5a13946e5832c815f017c16582c305920fcc1fa904f07da004401181690d721dd434f841d0546119c0578725089e06a468e8e551d023b246b5822906460c0c7ec8787200502be011846700be0b2c16483f307ea413c008816907da1ae43ba841d07120a8c28780af0d4a02fc1cc86c306f20dec32682eb01be0c7c0db815f01da10746ab82f082bf413c20e818b19c20bc468e8e5521123b22074c1850be102be20e91ef031617ca02fc023002205a402f86e507da10743ba83f30d7202bc29682d507e60fb4287849501d20b1413383930ec903a61ca82fa815f0fcc16a83f507da10741f98011004605a435c877508ce02bc34f850f120a12542f6852b0a661a9435580e9072e099c0c683bf1b9e000417780e5063e0bc468e8c8b1c3e3b2401b815e85e3246465b866712750bbe06f81651e860aca074c2cd0e1a193432786c30c0e08ec0478399097e05040a6850680bf0fd41f6841d07e600440b4805f1022008c35c85a701d20b2416182cb05aa143c17783990d8a1afc2cb40ed9a3a39547648ded1ad60c0c07642ef8b4e10748278185113d07d60dc898281d31dd434f82a308ce02bc482850f03ea1c94246844f006200ac68e8c8b05e21f543bc80e91d663b2438c832105f2409a0d4c189030a310c22784671de905a600883f30c5a0b541f683f507e6004401181a90c5a1ae43ba82ef083a143c162825b04ce0e4c3b293151972004c27184b700660b2448285ab02d21564981812f0ff21eea162c3990d8a1afc361837906f6331463986eb006612cc03d82c50faa0b34386931d054106a6008862d07e60b5401183ed035206240c283f307ea413c008839706d205341ca82ef083a1d9477c81bd05860b2c65741a9802218b41f683f30022008c1cb8369029a05041ca82ef083a1dd40d482d58e4a0b520d4c50f0eca241498a81a90b550da631686b885df00441f9862d13d20da4008840905920e641bd807d00f6)))) (q (q (ReplayFast.packedGroup 6 0xa545f4402387e6008c06e86a30c5a27a206ec9eb0046037431786df04d2180466481230aad0376011800101ba180466493c9060d008e1f98001004649b2088c74d0c36022c3e040b78d7a1aec30d85bb251a08f2011c3f305b205341138497044e1dfc11382d9028205440a6800104aa008c13486011992044494684350e1232cc35f80b684ab10242de86bd04a9089e16c815102820534165830d0dc2089a186c2d9029a05440a082cb0c5e0b6c34286bb0c960acc03286fa85973324165928d0e290b6618682d906ee0fcc65489e889af1b8443b80970faa039429984a885b30c3416c84d707e627a226bc26919521b1435f86c30c3616ec21984c10937141437a42d9861a0b6224bc77f09350c361f9830d0dc20b6c01b862e80e301c4019402388ce14842d5853500450c361a8830d0c5d0d461f983218ee6253c1cc430d87e6180466486a919510bfe328864b0d2236ea17eca8f14a6208a178c2050d4a1bea16cc3f30002069a165ccc904af248c2198fec84ab0a043fe422785b618ba05ec2a1017a2de20dec97d217d069e4e98935152a2bec58d8ac116521d3c5a540ab81560a1c2fb416da3d617ca0a2c2010df104469948cc881df3d247be86fc81cf1cd437d40dd967a031e3318afa816f33240b49329251a10cc2d040af803e0074348868f05d612fc32840a98eee06ea032cf49067e106c01884d6800b199c3308ba880030fcc0008269000a0ddc62e83ed07ea019405780a9016e186c98a86c10d76180c02884fb052a28741dd811d03421f0205bc0a9000209a405788cd00ca001462e80c70c5a02da063c14102b60a4c17840b7888a04c42ca86e710821f845e540a9800209a4057800518ba02dc30d9289262a180c4128141006501468f08051002602a426e80d1238d02de000862d000209a40028c5d00ca02bc1f683770282116c02c88cd07ea02dc30986e10d8e17842af40b784d231740a0815b052603740d340af80ca000431689ea8133184c3634065800209a40028c5d02620ddc1fa83ed0c1a0a8c1c493c919921804316844501da016401b84c9119a116c02086c90dc21b8c0a08a63044e0a4c12082e5013201f40c2817b0596062482783b707f620c46f480e103ce4ef434d853d0dce210442387e10f9215a403288b310a6250204cc2e50526089c151839b01da1114098887f059a1a6c64d8145061a3d8c83d810f036e039c1db817d018e1b9c42088470fc21f242b480991ce238f47308621160d026612b8789186d010602c86c70242298c14992b10f0e09042af8145061a043c7d5403784d23174664805907da05440a0928d0e9231a2006c56d0d8d00161f683f500021c949e48cc9092e116c231858b04d2132430080ed0c5a18e4008860d071232a40a08a63044e02bc1e781bd000a00340bd859e801b1c9430080ed001a1c3416088e91fda135426c859f02f205b40888138801b1b7c31682cd19360a72002c6df0af21ba415185a7030e05f40c4829d1936501c7e382cd0e1a03bc002800d006e30fc62c8c5b1892318c6f9832106a100de33980370ef21c44389873d2076026418482f90b12376a006ccff1a0a336c6848cd11be60c848304005800a1d9c3b59049001a1c8417e8041013202dc16c400584aa001401d8c2e801b41243fd8d7f1a2e346c0068cf081df03bc7058dd91c8a33f462b8d911c9217940e282fe81df03bc87b8e150f1231d2077ccef0f1230c2057c7250002332424b84632792116c2c58ca90282298c113813104d22334264860101da111431680110c1a0e2405787cb0c9a192c61d870d05ca135426c84b301de44b437d40ef837a49d409882a30f5601f40c282cb01ca079c3738841108e1f843e48569125222cc032c0ef113a39c47308065160d227687b825701d63872077cce91a7634646988d0f19b203bc63247cba4ea1c9423193c914c6111430087cb09aa136425c91c104820b042f786e71a0e21043f087f50ad227cc4dc891313ea4d144fb47cb8d1e1a4431693c91fda1c343e580cd00fa05dc3d547cb865a03949de853c8f572d640ca40af8e4a0004664849708c64f2422d858b1952050413488cd0c0200442d5818702fa0e540de86eb015e192c26a85f28f13148c01d8c28815f1a4437980af0be5125e1f68496860f08d493c425780820c1c12b876b0e42026432f84d3143e281c79c89de8dd7430c89346a98d8a1afc375843307ce12fc070829c892f0004392860104d233249e4801107ea125c36f85570246258c2b691e68247016430093c9251a3dfc0918cb28aaf1b7c1cc86c50d521bac391903c892f0004134872519924f2424b800104d21c946648011251a3dfc2ab839900b231a438ac23d0b430bac3488c348aaf1c94000826919924a343848f7f0c5a180436286bf196601640278c8d059a05dc94c8f63031913c600c8a6688df0504178443d90ee0882181c36106050406054810106050db6753852d0dc2238c43b809701ca088c2f940018002275a193c5050ef50bc63718377104a323c0b7815d03c6048c019843d0b410b162d38556816313c41db4001864e099c12d8a0b0c5e0b1400082f107da05440588715057a0db4344846f14c60bbc639446f82ce209c910927e86db0b1c7a88c9d0c9e3d2400542f18002282c16283270c5e0fb4133825b057a0e5c16a42ef82ba) (q (ReplayFast.packedGroup 6 0x1b841de817d02f217c22d9c7e30125076662e81510dc200042d982990dee076439f8fb48b670ddc00085b307d21cfc96d46fd84761f0406a829a8de31f042cd463f969618fc43c46178c2e1baa36ed3c90ea11b6e683886c8d533a9c049455f81421f0a013c0270056157a34dd3c90b151a663d884170df119ce3318af68c8724bc48842a59cf231ac1528c7e80830fb402046338d0a1fda252cb9b17f2129460a46318282053401945d3932e196c4b045a1889a11ec693458b8d221a3c07245578aae2e1433389fe8aaf198432f89e28a6f199c3308ac480830fd4020446fa406454a020c04107e611ba020c0bf0d460102263c0010a91121e2518fec88fb26c43338a9a86eb1b0413b861a80830fcc02043518002152a11aca87268a29f2061c0c315421b6455440c38db61b745f34041800218d402080c3072608d2133ccab17a508d636186bf0c36118c22d858b01a60a72061c0410726010436186c50002030c05f861b034e16ec2198350818700043b9863680cb4f2411a8404808300040618065008207cc392878f03df32dc2a540418082019613380c300ca07bc09880bf05aa1c9454a8b4516362b04586837516950b563c7832084ab09544af86671311099e0a881ee8187000431a82d5017e019413380c308df1c9492887251695030e00086010d0a0db4061840509aa16ac98f86ad210a3e541098ee484cf099c05f42d5817e07bc0008267072e233431a4065851207bc0328001022318dc29688ce80cb07bc0a08151029a01940d38731072e044405b8a7080cb180405f877f06da019448041ef83de0a22133c2d5034d07be0f783990002098413880bf04ce030c2d588831b9e0efc23785610b7911e688e9139032d11be2d58fb300020d343928b2913a62b045a5819d1cb9099e05f839904e209843f1846f04ce069a237ce310c32005a236c6610cbe270221bc661134d07be1448399017e07bc29684370be507be00081ef1d4a09dc3bf85bd0b7635b41a8802f217e06dc0c680cd203907be0f781a78e4a069a21bd0190c3213920f7c00104e21a1447481ef20e50db63428ee70c961aec13e43218d0a18044748c3505ca12ec1904351a6321302190c0cf0a6e4c7a172cdbb03ba0baa16ac685058f0b6c35d89010c96019603290728567037c1754289800218d2134c4b908e1099e30c8ce684b727f4333865b22622e42002c00513de197c51442558cc2197c4ad40c384c21db205fc0010c6d01060008630806b146c5f7400187da0002011c7b109c100468b88657231d00061fa8023006a00441f98377008202fc00080c30c5a095412d826710ea299c21b425580221b8c12a8c5c818700d400880c30003000402083f305110006134839704d202fc0118041006a00441f98377000218b40a0814d0f9a299c53180b300620a4c1208a690a1614b422385ab045a3c8c1a882798c1e39ba134c0bf0046010401a801107e63174316825b04ce0af416a40bf80460fcc05f800103e5089e98b8b7e83e72cf40b4c66513a501061f9800100822e8a05fc2691199010601a8011018618bc01a80bf02a2008c008837707e600041348cc90c0231b49e4845b08c60374020814102d21af453182e503e6259c2d5822d1e56162423e8b7c83e703740f980e11936108c16684d50d3107ce3d88831076e05e40be85f6817f00d42ab8010806b0fcc01a40a98d0a38c42948982806b02a405f83770dc2008c2378151006a18cc04b8397044e05040a6805114ce1f5401982930f0d00d623780bf0dc202a401181f302a20ddc2158227028205341cb803480a31b8449240358dc20ddc53385d300a200cc529803505c50146018829300a20902113c62d08dd07ce1bb88990dc2070420c8227128d02a605f837711321b84011846f18ba18b412d826703e602a433d822710ea10dc015891914cd089e3428e310a520b1a0f9c78f0c66190c3058a670b3502a605f8c5d04ce096c237862d0dc20ddc01180a90eda07cc11385ab0ba6148413c8b890026478452984e2844f0db401141f38c5a1b841bb80010a4209e40f98227011223bc43588f5113611e20f9c1f3004502fe23780bf12a60a260008288817f00042378023017e1e3c14440bf800211bc05f82898c5a0c1205fc321017e0a240a68141004611bc00086850ee64504159862d167a29a42858665137a246c5048a110de22852144c46f000218b41444351959a25445fc8be10de23012190c00100461f8c237815105130c8418240bf804611bc2968ea7051218b41a883e70be6233c1cc822304ce406405f43518a5a233c296835108da4e6c55e8487003e48dc2f94487898e485c071868b0fd111b6753862d051214b4236843312b21382236c46d090e099c263925d073111be1f9846e886f078c0198a6323fa10dc02145898cc2274a2b6c6eb0c35155e1bb8ca90c5d13ee2288520891b05040a6848d1d4a061c3e085f30c3613542dd877b0efa16fa24bd2450acd11be000845593a619845a7444f8d86162c21ac4630c3509f616d827c80470fd41f68022881316ec26080e11a5216f2186c6bb0d7a1f7450e43078cae2d2a16ccb65076d0b2e5da8bc708f62d7a12ac4fb052611ba113c37718ba096c13482670e0d008e000802307e649b2091c663175900de22784548047008c00883f3000200dc19540dd8526) (ReplayFast.packedGroup 6 0x169c0ec804f05de063a1e0c07707f205541be840500ee11141e0862d187a47c40f9c5950dce21043f081f28783055431b83c10d0a40d21e0c60102aa0df4202928d115e0f0430bc405088a01dc086d307261e043452e42a59cf20a9462d45ed8d82239a2f2c46508ba2f6a2e9c45d0ae1165e09084f2832f065c9e7818c875b267c1e483ac8757063416683ab14e114de0b781931dc2013c79a452582de169c7b7450d8586064a266c6670cbe28aa23ec4cd08f9069e32f81a686f72d1c57e8ae925d62c72190c37b04790b8e20280a305c60fc419043bd877a26843338a54899b198432f89a8889f1a144744409888a3cf21dec65f0cc2266a1d6c3ad164e25721d6c667130d0dee02782cc83e7155c0f980af9f0202ba03ac4b900ea108c070877a86f301cc170859686eb086c2f9430190521de20aac07702aa4a0a17ec685129630d20aac0770c5a0552177c21b044606e2172c6ab253220d2171c62d0d0a0762156ca17047a158438f425b832e064c0ff8176848338bc0828190815f02bc5c5423b897230ec2118cc10a020cb20f9c6610ad23e0448a81ef826e26720d3c5570cc23e044f240af8aae199c61c4093880a18049468f7f01261a4405782eb18d1068611490f682ab11dc32f936080ef0fcc1fa8076816f05ac418407787da009c0aa81ef0c36111462e8131034e01dc05b8f0310821f840f98c8f07f606847e141f3888a04c478188410fc21b2c54985690e0e1d7412041a18ad21d7205bc027244a01de0aa8c5d0342050401381ef0002186c31b80b7026207cc12d88cf00ee056c6478e2d07f64d3447440778002186c31b81f3088a01dc0d385ab055a12e43b2823a855b3c0c41f8f4510821f840008569175e2134737866b054e23a47168eaa84b70554000802703de186c62e8445034e0ddc12d815b1e8e38b47f684a3126e2c3c5618b691655096e09880270b2a1b9c42087e10ad22c3a05bc44502aa069c1bb8027251a29c405d80b7144e3c0c387825a85534234356425b84b627f489889e70cb2283a11dcc3b00e61a9c71682ac83df1814301800118ba06840a086310dfa0bba03bc1ef080a01da0f7c077088a05540d3860103de11140d3815518ba04c40008f0310821f842b4896e83e713543528c3483df0ddc0138001131a26547d888410fc244c47c089931e8e264203bc00100ed076661a817d0d5a423481e41a7900205520bec6a51ea230d20aac3ed00ca00343928405088a331c22788cd004e00040d280ef07321b2c0988c9480cb4f24392400d82aa0194006800102fa069c1e38a830cce269a0d3c72514963f0c33588e9080a077417280931efe037c2aa934682fb14940064065804e00040d2400d801a0194195400d80ca009c006837b06f21b0c35f86c5083a4bec000926d000a186c6598c27009e30ac180816da5263452032c06502ab00040f74065801a019401380010e4a101422285c7034a03bc086d19d1f0101960328724801b2074006409391d230d417580e3207900a629b89b70cbe26ea006c399004e1b940068029012607cc09880270002171c0d2935b01df25bc1e38a848127009c372800d073200a404981dd0de2007c02c83750811024e01386e50732180453884048053055442f80b305f900361448399004e1b940068029034d00360aa87c1001a186a014c6010ad9009e1fa83ed0082009c05f85f502de056c29288e306ee014437080011562380c7168f6507d200a411d8c5d0aaa0fcc480900d16da024c077853105c503be0008041017e009c292815b0bea2ac470188e306ee01447b2816f0dc20fa462e802907e638b411d890116da27a4049c55502de15e40ee82a90a623d5c382904f20aa496c03b80ef0126043415b8e511c9a38341d68d92821b317c63185e5189d03be1588093056a321c62885e51905024e4e4865b166101de4ab865b12f5009e1f98289008202fc47186e1000203bc84c8827004e01041bb86e104e20984378808f00a21dea013c02700820ddc05f80ef04c209c4370800111c6426441386dd00ee0ef402886f5253e024c0b68617072e0432060c6a5018104360db827100020434827817f09c6413c03f8d55021227f44b884cd0c8504360cb9019044a138c08680c112e105b61308271000205442b987950192226c8b2819681270104370837704e2209c13086dd077a05f42d5837704c209c43f180930bd9009e077839700820ddc05f80ef0dc2238c02881d902da02e43c580272301123690b820282db010400080bf11c603bc84c816c85ab11347c942998d9e14320b6c6e106ee21440b641d981de16a430c857681df02fc02088e306ee0144370800118ba04c40a8848d01de38b414d81d900523ed40ee82a9012e0b542a08529088a3d5c2d58299209e1c6c68386ad0cd61b6c4e9429980821b8400080bf11c60a6c7da85411c5a174c14c86f88e0f1b9c420865b0fc22a4a2e9c04118ba05442d58131017e238c000819520aa3e5468386ad0cd61b6c2d585d317ba278236dc9cf0482159c3f3884908573ec44e6424193f6276439589f281df010462e814102a20684370837700020ef40be817b01de0b5421586db0f8209042cd40ef80821b841bb80010ada1f0430280ef0db7022495182ad0db512360208c5d02a202fc47180010e0e0a6c0ec848d03b91c1e020837718ba))) (q (ReplayFast.packedGroup 6 0x2a0a197c4512261083e3319360801b00a4006820f15e50b161c1832e83b31b040ec420f841e199c1a7800d00520b121a7c3510cbe19641a7800d005224b45898b3916762cb455d86cf0dce210442487f5101a4d1459083af0efe2cfa1d7c5cf09890d461a8865f0cb20d3c0068029125a2c4c59c8b3b147e1c1c59f8adf166e11ec9678841107e1f843f587810d062c141d78b2086a300a4006835125790d3e1a7820f8002083c00680291002152a262d25515bd105e14992b0869f00a4006820f1c364af2107c029001a083c1f9866713950b161f789ca841f00a400686ed147d083600a83f8801b00341f98cb6801b003433182c5082e068c37086570cba2bdc16d8af8834721841518927114e22945788aed15aa2bf41a792cf0d9e173c423883f1f6e214c7e0853f1f06195c40b87eb06664e5c106820f205a208433f847b067a068c2c34417801a386c3318029082e14844938aeb0ebe28d220bc663124e2bac51a8ad515fa04dc22890dd1e050b1633184c50b520b140148a3515da1b3c373883f196e0fbc55987d706e6105c69c8af489ff249c5758a350b5e04dc72b44c5858a12b63318aeb15da0eac56a42c5801a00a42628663001a0f6c27f84ad15720b1227fc92715d628d457e8aef026e0a3e1478f02899b11ec78b44cb90ee1b842c586f4898b168c311400d898a0a8c8fd83c707da22540064041923e010449b44c5898a47ec1f68873001b0fcc00644c58002198c357442d94720f14543441795de151c57643fd81be0cfc09743d78c1e0faa1d7c5a90fad0eae22890f2875319c40aa437b821214e217dc60d05f50cbe30483fc83470ea40d1432180022ac217ec0011c050b8e31684c485b3181c44b40958aa20252156c63b240d0a2e045878c84af3a9c26540498c0201220f8c1f10bb5093607184fe847b061435841cb857a1cba0d1c32f03450556367828a81db2e648fa40b9899a27c2049c46d13a100a601483f7017223ac222824d047a024c0148fa302aa0fc48eb81cb02964bbc23293c90f5a180437088990d8e03b414983aa849b18dc11ec02902aa028c38388ea812700a41fb809301731014475409380520fdc04988ea815708f446c409384ae00a4171824d0c0211140aa80ab017210b404940ab8d9a1b9c42087e10155095e014824d279205547bf928d04ae18dc15686e110ee024c37a91f10d221a3c2c5923f0a0e01f4087883d075e0b32156c1550052095c12686010171095e38380a2849b0fc401441a7882e0a5497940ed8ad61b841dc805122861a3c2c587b51975037637a83d70be502e631b928d1efe03745f480e325320c8421140af8cd64d22055c557034e02ba014c0ab021a02ac03b80ed02aa4f2420286010bca18dc232845d0d9a1eb437388410f4202e4370885f0d8e095c3ca82cf046e0ba412683b907f600a48bf83bc817302ac05c815501da1794202844503971b343738849101a20fc7a288470f921bf41bd871b0d01063e4bc83c9148102e6055810d01da4f24202845d08ca231c0aa87ad015618dc03b8601049a190c1fc40ab80ee063c05c807701da055470d80ab0d9a4f2420286010c5a119422e930f0f5a1b9c41f8f4503960ab447182fc855b481c373883f1e8a21043fa930f14ba1904335864b09463d0452641cba40e18042a7885f0dc20c3452e86410cd623a471682d8817305540768e1b017247cc03b86da817305541be80ab00ee03b470d86cd27921014316846508ba4c3c373883f1e8a02e438a82e91962191401983e321c902e690384652792477c37882ad0dc20ba452e81cb11d102ae0aa80ed1c3601dc2d486dd015618b436d86e111c621dc05c8721910a0f2443946db8d9a1b9c31688470906297440b86da815702ac1fc46dd81da1c841f7846508ba1b7447546f186fa1bc2394c8e111c90266232845d0ad61b843d680988de3153c8ef885f174e1bc430184650e3d17969e48405118a1792390c61b0d8216a42b846db8cb22f5c36d471f8c8a339a38dc65f15e24a3c57a46818dfa2ccc572868115f10dee1bd8b50849b0a4c126464385260ff2055c40508ba11949e488c70b520b84321871501563b5a38ac6010ca222b447446dda792231c2d482e911d21a9417785f681db03b436e810c8e1f4b7452246dd80ee03b40c7c62d09061964430410d821a2c7c5a4410d8cbe195457b40ed82aa03b438386dd021a1b340aa80ed0e0e1014222818e81db101422280ed021a1b74366818f8dce21043f08f810df9043600a818e81db1014222818f07de18049e4815500ee077431680ed021a1736457930925e646ac2e68831025d1c1e37082da8dfb2c6432f8aec8dbb2c2c32f8aea8db72c5c32c8aec8c8723a4353831c8c632b2c52f8bbd0e8e2502216c16f0aaa03b464f43c1885a29221d6c43d215d063e0c789eb031e01dc31683ac83e705bc2d38192831f055403b83c103e6063a1d5c60127920bac2cd825683e710441fc418f8782063c20284450c02055403b80ed251a190c31681f302de18c40b786e325623d1c16082c318fa21ec1d546438c0222bc086816f256218c63628c9e8c2f0f244cc41d98e52192a0c7c07707f20f0420280770f5e11140aa8411031e18b40f984410b4e0b0c9d1418f82aa101403b87af251a0df431b818f0782104430b418f8c024f240b78f4703c6) (q (ReplayFast.packedGroup 6 0xe0c3668303048604e49cd84450dce195c4208b170fc23e0458440ff8a5a0d74060824307de07ec1db816701fe0b340c1817f1885090e06f80e10d3903fe3de831b0e061382060c2ef242d02960b8860d0c5e068c07f82bd05860294128875a814b000436683b10dce21043f0883f0b5618341f780a50d7a0ed40ca8193033607ac2238c53018209e479140c18d9a0aec32985fb078216bc99d8ab6814b0fbc14a85ab076202941c0816714b64b841dd40a580020a4c14a83b10c1a13c415180c10a52090c25c8bfb014a1382121c2950a520a4c1ae8001048600cc052813f0819090e0f59141032e1a1c39d813e81831b3437388410fc21e442d5860d073603840b58491032a064c0fe8201026207ac2239343077622dc77c836f080e0aec1c880c1120a183c79283c081ff0fbc25686bb0d7a00040b8860d0c5e068c1d884b70d9a1b9c41f8f4510821f843d085ab09e203fc0b383b707f646ac4b383fd0842090c09883c10b5e214c2b28bae895b209c1f784ac896f1b343738623107d12b636681710c1a18bc0d183b10dce20fc7a288410fc21e84278862301ff16ac1ae800101fe0b3403e807b02ae090c0dc8439228200ca121c16b032208041db40ff8b560004121825904c60b248a587bd17f6065c0c9914105b212dc0ff82250cd60b3c07f84450bfe213431843b18c1a1b8429082db04a31b3437388410fc2195c58b91a11611068e25681718c1a18bc0d192610346183431780010d9a0ec437388410fea15ac2ab8171057a0b0c14a829304a2070a2abc3ef0aad05c6000835d0b1e0b3403e807b02e2070a2c7c0010592195c521831107de176a2b5c0010dc20b6c0e145579d0a221c431888b11024d14444445986ba238c37082db0a72155c41387c30a520964131831b006603449e5870487631b34373883f0fd6211c40b81a30c1a18bc1d886330c0e18ec13f82c3052a0a4c12886570ad62b8a128c05d07de06ea02ec0a5029e118402e41bb8f2a094435d83b505ae00cc322823f031a07f44b381ba85af11648a084b70b1d09463ca82510702059c0a192d3047d09463ca803305ae11648a084b71b8e094231dc6cd0dce20fc3f5863306ba0b3403e807b02e2188e32b862282e30fbc31d837f02e118ee3ca88450312060c13983b7267a00cc1fe91d9047d181e36686e7107e1fac31988410f22068c32b86068c673a1445188b5119222e497b88da8c0f0b2415e83ef0c0d188e3f58f450d9a2b8c5a68b31162e2d0482c85cf08f60fec95b85868c0f090c2ed8273062204c41f58abe8bb709643de864502ce06341db87f925c10c4616c8459096e0c4427143b18d9a1b9c42388170c1a18bc1ae86e10a420ec4125855704fe0b6c32b856b962e2d042fd8b548aaf238c37082cd0a7201f43e145398832213a1d8c60d0c5e068c1f786e10d9a1b9c42087f5057a0c6c1878657104e354c3de82d9166224c458b8abf268a4f2c59241a38c1a18bc1ae8001001a096413182bd034616a43eb81350cae19ca09ac5a919620c3c9928571028608cc09a83b0834714e433181a28a731b3437083ef104e195c373866315ee21044938aed15e22acc31987f5268a2bba262c42102490ffe208916084fb24cc58c87811615092e046824a83eb1af4360827c83c30784270808f096607d20d6c6c1016606b462943d7896e00ca11ac54f2645083e07184b310d212cc106c50109b9045627e91ba81b312e40d585be80830ffc1f78115034a009c1eb9227046a1b4437388410fea0f140208725041e0834518842d0cba4d1423b80d923a10ffe08a81a5004e15ac11ac20f07fe04540d283d70a7e0fbc01392270e4a083421686cf0dce21043fa836704690ffe08a81a5004e474c1ff8115034a009c2b58115034a009c8e9853f07ff04540d280270c1a00543ba83ab08590f5e08a81a507fe0f141eb83ef004e155a1ffc62307af04540d28027041e1c9426285da84fb09f448041a5834a000422441c38cae290a08cc58b2789045610783ff023200041a683ed03860f1c4b492ff12e623c408a8daf0cba25d42e388110a91070e08c866507e6269a08cc3ff0dd204640e183c5123e181c29c41c38c1a083c1ff8119244e070c1eb862387de14fa1ebd1d10b921c943748f031f82214c420866b0d721fd421c8895129a08d20e1c3ff0232474c78181c307de0f5a2f2c2ef0d5904661ff86e91e0621043d085e5078a0464303c665249d179678188410fc20ffc8e8820f0e4a183432e866508ee269c2968ea70eea0e0c19782ef1f72474a0e1c849101a21043fa87e10cca070a2d1c19d1cd10ffe1ff85a307da47ea2edc65d08ed168e00083ff07de14fc2b5c3c50aaf19944cc44c7898e11da1ffc55707fe0fcc8fd43ff841e1c94000856b078a28c41ff815e8ad7083c00083d723a60d9c39243d79e0621043c887e1145e29f4490813707ae4d022abc3f9000214fc1e3866512ad14fe33289a682bf057c7e14539949228c451e8331147508d654482351241141e2fd933a898b485c29690731b7235221e0cb0f0782350458e43838a5a478a08cc119149106c6753852d09723e1c270805501420c6418986ad07660ec40d881b881b31a1406c8c3b0d761c740e040af9f0a02bc3ac41c3921e26bc4d589ad1d3239a40e18d0286a320ac673420f8cc6083c000834f92da) (ReplayFast.packedGroup 6 0x2d66bd83eb016a1e4a062d30b0b8a151c7d387ed0fea41f479f8199094603145608373048a17f499a8482818b1b841be8411018e07040624013948e109c1c880a308420a8c009822d14ba2ca449a92e51af62c3423088371582128c8cf837d08823fb411b93088817020430d84f30481099e0299236845b028c151822d0b56274c6bd82471b0a102c73740139c36109c1c880a308420a8c11689d32616199c3a9845f16ea0aec7df8b45091e11ec0098ca30c0205cc1578e9e80270a8c5ba8fbf08be0aec13391e1029e421c92d801300d5118609b88390b45111e29a8f28887f090c09c40438a9e117c9448ce714da1c7c0a78042884f02e45a742bd8b8a151436c8fa708f60af43f6442192fe02e45a7841f80ba1d52043c087002d02e605c82a30d3e18da16bc54f083d02e605c86611391005e300845f16ea4a241358795002e0b5c322441fa48e308a05cc0b9082f19844ab43ff80ba386c5824043896a010a1e0c655179902e62c480b907821a7c1b48293118a0ffc23643c18d3e0a4c33086cd139a1b9c42388170f921a7c33083690a3611b44e284170782031c335827f0235105e330851b0d3e11b44e287b91e72271c222820f008902e628d869f0cc20da44ea8f830b92271c34f80b90aaa11b44b382928173198428d869f0b2a3edc20b89cd017219c45114417938a42944ea40b98cc21a7c3358671186a02e425c8a1287ff109420683dd998e00cc469846308090f063008c351876128c4f689c6876319b45a5439180ba2cf204ac0950492237c9d9437b85560adc71c8c5b1c5a447472082f91a010c9602e8ade857b0af47c943078b9e46bc0b5909d10ba1fb43f7851d0a22190482c87e1101619f46a085e9026e3fa2117c5cf045d0bee34f8368857b1fbc22287f51016107a117c5e71a6e46e20b9c22f115d04ce00d802f02e6156409984ce85272c8c4e78661169109ce22d84630f5908fe90b84be80bb01741d841b187f60af2091c19d208503d61bf843e814b12c43bd409f81a212cc293832c80bf027c382405d80ba029446b405d80ba0fbc11f405d81ea0e44081805f002a029457380a500ba03d402f8391161a00043068123070619ac07f827f08a2195c5a285fb03621acc313881910261f8430891a1071629920d8c26317e22fac0ef81b114a21cca091c4510246198c0ef8b8d1742295c56385430bf64c120ddcb2912ce2bea02fc0f500be06ec081c6e110ee238c04b84d701ca040c39d85f28377000405281bb0cca268a0ddc0a500ba03d402f82730376169c3069211065506ee0dd82930cca2822149c543229219948d08a21137a141c3ef42738cca280202fc0a50c1a017a09ac53508ce16ac09a425390aa190207ac0f5002a08fa0ddc66513c103d605280f5247206ea07ac05d072202943068b0d01ea148437080a504a609cc32b82db17d509ce23d86d91f021f9440b83c10de9094e37080a50cae0b6c60c40f5814a01745868001168a17ec1298a6f16e22f7c60984170a86452423d87c50fda20647c9849f093a161425586290bb203d433e90fc84a7029457380a500ba2c345a28001163617ec2a191491f0209643f287e704a629ea0ddc05d0375083e77c820f18de3e1a131c5430db23b1212cc6d308f6173c7c94253902a18441c587b683770294586416b8a86173c7d34135806e1dc479040c78dc20ffa02ec05d0722498402e8391014a16a419280e9018e0a540dd82c302d503a62959248818f0d74306813501d24c942a980c6826b16a430687d706ba0b3412c8263026a0bea0b5c16b105d06ee6af80e481d316a40744171830a0dec2fb40c78b524c942bb85510f7a2f54235405d847e01740638171014a0c1a0b8ce1b07ba05c42a882d682e3050c0a786450f7a1eb4129405d847e1084306805d0dc20e441f781bb04e608d416d84590f5a0a4c305885f02e106ee11f839100ba0fbc05282fb11c61b840e086850832450a02ec0a5060e031c139823f0842017423087ad07de10fc213827306ce00cc3ca80b1052a0b0c0dd40c7814a031a21fc25904a5017613985750d8a154c3de805d04a6126211fc0a502d102c60b380b1047d089e1138c1e88572e3423d8ba0864b02941924427881a15342d29109010214da210c3f7014a183421086e1255e0b6c02f442182961834052832b04e63e8c3328a0900024abc4d18a15145a27842e7848f144217ec23d8367142235e41c68244816f0a4c83a92f1016e15ea1fec167084d02961fe80a48637185c4ab40a58636029470d8665137e26644e18451082e2104215441790261f842b185690d6a436a206c37f082d0ff63068288878319ac255431b8636029436686e710821f8433289bf138646844e243b18c1a18d218dc391063649840528665137e0ec44e389c9139a2b6c4e243b1863602942a78967087d0e46306862e870346d4521436fa3e60fe218dc0a5196d0c0615a83008607161c15ec27f256d0aee88e916502121392099c0f702650906120819284f321dc370869884a314bc050835b095108d6131805c8347137c4544133884203840994119823203920b8c0330f2a05c20c1c2351286226402880e480bb01ec02e41718702059c0a180510b6902963068635002a0fdc05240c18f6203943ff80a1095102960b8860d0c5e068c27883b1014a0e0c07f80c10c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x465422e87950f5a1b1c370865f175901ce009862f04ca2dd40148073022b2e3405cc65f17d901ce009862f04ca2dd40148b4f002618bc1328b7500521dc4039807b8cbe2e82039c22f1669015e2e2909c80270174009813300e6169c0b78057018a0f4c29280290492020431b84e70c36028c0f9405780e605bc00983db0b4e04cc02e880901720eb40408057043e028c0c883ff16422cfc098828e80af10340b785a71022003403d80568173004c039816f0b4e02e40b880b9002601cc0b785a70266003420681c100ad01ee292807a8173004c03985a7010218bc29281a6812711ec16a407380e604cc049831b0cce2182049c013012614b491f80730126004c29681e1242d024e31b807380e618b402e89cb0126199c579409382660174589801300e614b44eb9261160a43cc2228abd2736485c908923f0966086c0c582670e760a5492f407380e611b446e40738026024c08a862f012602e40398292817304cc009862f0126475c96788410fc2074410f82931622158c2b2844502624a2420282c9031a059c1f883dc812718bc099801301720034135825d039a07bc370821d0d9a024c33384fe843b1cc41f3859a83df4b3c42087e1077a11b413e41cd8b52231c3ca85d2817318bc0998013012a0dbc96788410fc2074405c89d50cc209f453c40b9a59e20fc3f588410fc2073458c827d052629d405c8a6b25ee2b920e6d2cf10821fd433082930c02027c05c8423138e128c2a2828f0b6207342ea81ee83a32c2c5878b0715ae2bfc1d486b5036102562d4809483631b3c373883f0fd6211c40b847b237e19c42c281b10c5504ce099801303a2087443b86e10f3618da10ec13307220744051863683a3004c099839103a21b8c2d3816f07a6386c2f6840a83e74c4c12041d18266004c0e8863713a6485c0f941d18266004c4e9863703a214b40f9c6670ea5074600981330c6e274c0f08753126a082c58d85df24922c342268d7b0a8607420f0c223043607cc8469119219207820f9c223065a086c35691a7001204e40f0c3b7030217ba0eec1071c5d02ee30081dd2412186c01780ba839b245c48a85d512390706292808100f505c610f935f03220a340b8407b839a05bc2d384f303e601ec019859d0862051a0d3c40d039a169c0cb93a326be087c279419780f600cc22d81478592186a099c3910c5a115208ac279247d02de245848f087616ea039c601097201cc4b3824d22d20bac6dd80b681ef122c89981c08173180411d4043857e29ec5f88c1f17a22b4c61282272292150c1b985fd0e4d00863f58584802f180420284b905fd004e00b80130bbd005e00b862d002612245724017864a004e0099207002602e402e8b2d0c5a2cca009c0130172008400b870f06361c1c32d8482802f010c31680430042005c149840d084a069c17588c51fda1c8c7b983dd275e329200bc29300421b8407b841106fa0eec0ac80b900262c6436786e7107e1fac02180171616448c23d8b4281ef0a4c00980b916321b3c37388410fc2010c010860118da005c2d58b0b21e635042228131080a0b2417f8b89022a065a00bc01711b9010e02e80b91676008438389d68043008452e81330042010c0098f0310821f8407b84830cb60c6a07bc05d0026031405186e30c0203dc1be844124a630f43638343260e150470282d081ef2314300816f1c36143c27985cd003a00c407b84cf25c246ac8c241338042004c05c870e8043008431680b916a2010c010801302660df461e83fb1f8619ac1ef82928267010c0108293081a05bc3008be9049a03f47b98ca48257180462240218086004c1b4812b1e5e017459b8b3f1e062124406883f1e8a275c0f0813306fa30f41fd8021164104ce206816f0266051a0f0caf30472172492a414794c601ec0a3818d0416087410b85eb0a160782095c0430026017459f83ff1e5e24b451f8137051e2c82021c013008616543738847107e205c7a287eb14ba4c3c0c7905908f6173c1fd8303067903164bb83c9147d010e021862d0189031e32091af0eb90316009805d0b2a1b9c42480c5167e2c148d78b12818b004c2ca86e71092203402e8b3f018a2bcc92a85cf0cce2812062c0c506ce275a062c0130b2a1b9c41f87eb00ba2cdc59f8b1325ee2c82021c01301721c3c00980b9259a1b9c4248b1900862c2c8d78b508087031c05c8013018a010c014826b04ba043441184bd0f5a00cc32291df07fa0fe2063c0b900262c6406292cd0dce2124406883f0fd604ac92a80c7048e2c2c86a822c848f005c149422d97ca2f148d78c1c83834b1c26e40c7973e2e2c5d592f71725031602e8b3a80272cd452380131e5e108405c80c507221b8400982a3169e238c04b849113a64c2c5a2824708f607042d58e611c0a031c5608dbb089e3af4169848283831b84151854f05ae0a7c1bd8e390a72393415780e5020e316a062c0c5148d02d636a80b4818b004c21082a3084e0e4405180c50dc615540b783e906fa0fe2062c4210546004c5a289d314ba4c2c333875311aa23441838b0d06ce467a05ad23b10b648a2009c013148d017e2e285471f4e1fb43f787f510163cfc2f392550946142c52b82bd1f122c32009c0b90842004c1c882a3169e238c4e98b29168a091c062867b0bea10940728ac11c362c3405a86a3090619643a9853100bd) (q (ReplayFast.packedGroup 6 0x2c4c03d807d02062cfa03ecaf315be3c0c420883f0fc21fac9068b050b521f5c59092f7166d01ee03a805d001e2c4c009807315be1b3c1288383166e19ac21e847b167e3c0c42388170c5609fc07f4073801e18b403a805d16262cb40398af300f601740078b3f0dc2196416d8b3880f71b3c3738849101a0eba039c07500ba003c58986cf165a1b9c42087e100260bd4264807b167e1b841fb82db166e24b456f847b0cf22c840398b050f02290c5c1872a80e71b8416d83ef046a01cc22c407b8d9e1b9c424880d107e3d1434f92652346173c82c936706663e0c46088bd272e2cdc9ac866880eb107c0074073830602840e5400f80ea01f4009862f04ca003c039802916ea01d403d86cd018e2c2c5a880f5088a43ca07ac6e104ca186c3618112818f09940148b750dce21043f083f70caa290c5848781126101ee366807b00fb2c5c32a8b1880f73c0c42087e100f62b945858f811a82150c222861b0bf220cc1c6838102aa29d203dcf0310821f8403d8b071f0235042a184450c3617e4419838d148101ee7818847102e07042a181b103c101d6009862f04ca01cc0148b75001e094436680f50c020b8c2659197088a116c01986e702ce0fdc4208847107e01d43f088170fd6031c03d807d1631031e5018b0e80fb1b3403d8b15237e19c41fd83b704fe189c35a856315fd01ee7c08b0715ae4bdc5804073969e01ec98d8b1b0c5e004c132800f00e601ec03e80c70026099430d86c30d7605c4089c87707ee22643d883ef09ba178494f86f4818f18bc009826500e601ec03e84450caa30945218bcd0dc20fdc7c083ef0122178440187df159e2ff41fd879f024501f658d86e90d26112c0ef807d0c3617e429d8133034e2c3423d85431cc61c9c1c58a4680fb111409981a7161a3e043f2881700d22d2a03dc013001e048403d8bf10996094432f8b8c80f70484009800f0c5e0994171844500e6031c03d80130db22d4c265835b00fa0b3413f865f16b62e1c23d8f81050a1f9435088170235031e17184450c0203d4151839b04a2465c22d83ef0066044c2658c1f0db22f445bf8a7b1206089c56980c71f023e4c14287e50fbe13b4350851f0f92205c3cf87eb093e046c2c2911f03f245fc194900882432c6c009862f00e6197c57d82e30c0203d48cb845b0066059c5a282e3088a2c347c087df1e8a37948dc83fb0baa04940dd40c78a82259c52840738026003c3178095263603d430091950399003e0078b190252003c03985ab002618bc0c881d104ca00a41718121088a2edc2ca86e71082031c3f0913117b10646094800f00e616ac009862f0322074632a8b1683233c0c41f8f4510821f84132802901ea18041719197088a116c01981670322158c2b485410262259c0c983ef07ee0b0c058419184ca00a45d98671018e2132094c00f1635048637080f50c020b8c8cb827308b60de436380331ee204a4286857a818f03d43008967232e1582007c0730b56004c3178265001e00a429a8771018e2ea45e78c0f18362df4942847b258e3ca2063c26500524c6c2d5826500521dc429a8c6d1e52031c32f842a818f197c5ad400f818e1b3c00780730b56004c3178265054601741cd8121088a0b8c30d85f90a762c2c57286e708a6210442387e1102e0fdc13e8a751486055423d86771cc244ec3144121a1e62c2a063c00f00e616ac009862f04ca2f3c53b8c0f18362df42a186d908f6031c61085fd0242186c29d81911cc1048623d8445258e098c1c58e60818f306c5be8bcf0c02465c1bc82bd17fd003e03980c70d9e1b9c42387c910821f8400785ab002618bc132812103a22c1c2a185631a82111430d85f90caa20cc1c68a4283a31b3c3738847102e21043f082650382150c2b18d41088a186c29d81d103c3195457141d188f601a4730838f1485070656b80691611048607a860105c6465c222845b00663e040b3812117822d842428bc8822b18048cb8378818f003c03980130c5e099408a80c7034f195460c40c78b56031c30d85f90a7604cc36c847b078219547308543148606461c7838b1d85031e2228133018e195460641338caa2dea063c47b018e0f0208ac5ab01ea18041719197088a116c0198167022a048637081210a1a209a08acbd116fe304c11380c78a360a12007c073001e04540ef86e7109220fc7a281331666031c5724133801e004c31781df00e60b8c22281330dce21043f08f81161504ce0078073022b2f3c53b88fb11fa303c60d830716f9003e00781df00e60454373884902662c1c57091af165d04ce373883f1e8a4a3c5818543036219545b741158dd2004c317800f0d2601cc132844b168a16ac08a861b0a763cb423d8ae6822b16ac22292c71e5a0b2c23d825316e1003e009862f05c611140ef8073001e045437388410fc23e045df8b5d0b9e1d2a08acb77178e242c604400f802618bc171844518da180437480730ce20fdc03a800f259e49947e08841147a2c0c240863c801f077c2d58bb1001e3cac42b9333059501ce009862f04ca2dd40148115002618bc1328b7500522d3c009862f04ca2dd40148b45002618bc1328b75005201cc09981710dc21dc429a81910c26119422e92c701321eb47368f2914e211ec6c1838f149d064613292890c36180c322933082e31954612413384ca00a407a860105c6) (ReplayFast.packedGroup 6 0x865258980801f033c838400b801e00840058c8f004e0572005c0210002003c06483ed07ea017400588c307e64f24013815d01ae0354069808f01163d9497885c10d5202fa00cc08f011a18fa005c021004e003c06b80d3004205741fa800101aa0324047808b00ba0e6c7b292f10016170c639800107e64a8c06b80d501a603247b28019011a01fc02f85ab0c6e1a7c01f405f91860fcc1f685b28043008402f8073001d017e007805d11864f2400a82928043003c02e88c300be18b40108075001e235c04780890d9a228c45a88b10dce210442387e10f9248344548e4309c6142c2228f39119101d6007805d118616a46a6800f01ae124a010c00f004201ce02f800f00ba18b4461405f8e42235a010c05f001e00849e480d70192023c044853d00e6228c45a88b121e6111422681a280bf003c01093c91a9a017c007407391f2195447f405f91c21ca432c88f68043003c02e88c2801f017c3718579001e00041c4839b00420fcc03a83f506420bf4647815b02de08dc1f680771f6a009c4e980732252079c7e3830902c21d143ce83cc80eb0ddc000839904c209c406381e280bf003c1fa805f001e0e5c02f800f00420fcc03a83ed00ee0004400814d0c6e02ec9364075801e008403b805f004e0004466814d02821f0430d8111088a2b9c5868b35168a2c6c12c8b5280bf003c1bb8021004e017c03a80810732098413881cd00020fcc1f6809f0132401c30c861501623c0c42088eb0fc205cc45f80a10cce26fc90689c481433c0c41f87eb10821f8456a8af515da3e0423d92f72516028489140b1961e2d1c58e893715d249342d08afc814305642cd830d076d027e04c81cd161a401c30c809f16b6199c4f0409f9432282451089ef08f6113469384d30509026689984911b8e0aa2040c377073209c41f683f30c324e6c55e810104ce09a404f8cc7047d01d605f800e80bf02040078021004e01d41bb839904e20fcc1f68001073611e4441815902ce0efc3d180990d7a1b241da85bd0c6e02842d780b111d63b6c92192df09461b9c420883f0fea1fac92b805f264102c634f82bb09ca0844355803e814309c41f987a508b611c44754099801e0ddc1cc80011106059c3d1827107e611e413083ed100a294c23884e311d502060078021004e16ac03ac377073209c413083ed00021e54977857301fe059c3d1403f9882408c01f897480bf1b542c185850ca611ec20340218512003a009d1990acd003e00983f700ba0084007874300be169c0b785251c36020427982410225017e092800f0042017c0aa812903061b642ef847b002601d43708877012e1c1c471835f01ca120c11184a70bfa485c33587530c4a1ecc9064075824a008400785df0306017c0aa812908f6004c1f78075242e1d4c22691b3050901d601082230436003c52e81290db211ec03a8753089a483414287e50a16205c0fd85ef24520604241921f076e38b4097407580424844010821b0026003c29681fb0446297409486d90302487c1db8e2d025e120c914881f0fe24bdc099877b014a10fc5b3405f8042003c00985a90c6e24ac1f785f10c6e16a40948ac90b52086c0df823d0bbe060c23d805f0b5221ba02fca5d030604cc2ea80e906be3b7c6518dfd056e23c2028c6710a8611ec36c8f811f260a143f287df0bb2147c3e488171e8a1fac24f811b1bca46dc2c2403fa4d62602010c01307ee004c00a8075024a017c2d5800f0bbe060c903801305ea04a423d80990dc2238c1f78021003a00b4018860504be0dfc062928d02ae123c028856d0a523ca47308d77036e4a8428e838f1bf6028401f8d308043049400780750306177c02f812901321b8436c847b02aa16ac9038013004202c43a9851517e902c6471829b0a721b8408140218a86111407a8f8102e21f7c0ac8020813305542a1920714ba05ac8d787ed10921f847d88d7b0ac9017e00780750bbe060c9038013025211ec05886e1016a00c4302825f06fe03149e3848f00520264538885f1aee3984099838f00bd02d60078125002602c447186e100ea0a6c29c80b50ea61c1c32c8482816b117c08140b1801e01d409485df240e004c52e80b104be4f1c05a40b1801e01d4903818314ba173c09486d90bbe11ec00980b110861d4c28a92552176202c40383fb0fde3d142c3923b02b2120c45083b683074c3c58d41038abe21f207fc10301fd02c600983ef00ea003c09292070bbe04a452e8013031e02d430c861504de1d4c28a807d020602c40c884830db6060c2e78b1a832300cc52e920718da01c42218133055a128c7c189ed163502c6017814302ce1c7c0c6804d016102d63a980291636173c92a80b51016120c3e384090809063e52e85df16ea117c1378b6302861914188848303062fec15641838cea02d47e08b1a813302642d540a186fe097c050831301ca0a5c93b41718f5e09020aad307161904ce5268b288253063c5a24125801e18da091c51b2139048623d93ac8227220c30d41038ff2060414d86b681eb116c139846301e903fe0c68865009a46ac1db40fd8ae2117432240c78d82180c06340f58066059c41392db0775031e37187ad115600ca062c60504be186a03ec6c1232a1e5203dc5c91f4a3a6203ac00f00ba03141c8400f80260054007407381fa1312007c00f0c5a003c039807500ba))) (q (ReplayFast.packedGroup 6 0x1c644078763200a08541a985d10a2642ea01ec06f228a01e4291803d1cb23bd42ee805b1959012e0248053007603040bc804a818301bc029803b01160fb402480211d120e2471180c1069a06541df8e64818341ac92d8e5905ea0f2c29140b381e60c8c0bc819b1b6643fc6f8408580a600ec0bd804b874a2592024c05300760124620804b018205e41d283f50282053444a8a950e4a0104059854b253202d47ca404b8076014c024806d07da022c0a4820b188202140258c71056a38f483581951a1e0efc0e28de280970a9c1d082af14fa31846e08c7907aa31341df81948093012c8748053007605ec1d2889301162a5c44783ed14fa012c0c2813107123d5406184010806035c73e8ea91c26367c07d8151150a034427484eb09de3a8c0248e9c81af224c447813107120aac70e8dab1dd203e40a88a8501a213a427584ef1dc63b74024d35d009103466b4880f26b61e5c1e640c39d120aac76640c19c260abc62a406d9d120abc649405381161074026c3ed014d012675682ab1dd900ee94183f3011601349b79283127a0fb4010803b05723b346df80cf1d6e255c17c8d2300a6232a01dc08b009a4dbc941893d07da008494383f501820d340368c9300763e2c19b802d07e644548428f950092399201dc03b1d6e08ac76691d5049e4442036d283011601349b7893d07da008403691d507e6255a036c337020e3512026d36f01164a0c49e83ed009a0ae47c58337018200b415a83f3222a42141b1920b1f2a0124083806c809b022c941893d07da457406082b505620132060d2830116396406092fb00ee152a060c3f51cb2010497d404d81164a0c49e83ed190a3b3402692fb07ea01dc052c0410a9501ee10c80518dea0d1c37c404987ea0fb40db40438016474c00080ee8047001c35d80230c5a010c37c86130c020d1c34b85050419010e00386bb0dea008e1f7826516ea008c0008b45000e18042fc862d057e005405d804303be01243778859103601ec312404980164bea011c0070c0201d2003c2651896001c024807504ca001c62580490c5a035a003c265000e0c7400580510046186c1f7801504961114625862d00020a8c264860d014a034408a82df0182086c06185f281a31c34068833f00ce1072068c7250df21a4c97d82bf1cb63b3c69281a11d190296028825104ca001c18e800b0e1a0b34011861b002a092c62580010d7a1b9405280d104360382068c01501a1038607283410df5030e28580c281a311142f9850b09aa16ec061cab50176474c06281210b19029600a92c70f4e0b742be8c11277a17cc0c484d5186a1c945a28091186602ec03dc47b0189014600582651896186c00380150b560c7401192c70c5a1c341668051021214f2028c00108ee2ad405d80c5244e11ec28d8f288047099430d800707de0054125845b1896465c1fb800101c603440708051063a01ec179802d036e13cc00580230e4a024405282250b563552052c3ef01c2038c20d831d05e600b400a824b0f62029409f812d0dd501ee25990ef1869014602882650c36001c1898c4b00920fbc125845b232e0fdc316807b0586030c39280d7969619545a740c381c2038c3d691b1032e16e40b386e125ad01ee132801500020b3400580e3054200b4279825a80a3099430d84db09b2001c625804901c2005496383ef088a0fdc00085ab014a142433585f303160b3413f800b156a02ec8e980c50b1a1c94061811b0f6644c2011c3850d29001e00a8023000e099430d8445189618b400086fb001611dc55a80bb23a6112402880c4804703d40038c3504ca186c1098445189618b40008023040a081c100800b0e4a2d1403d85f30a16005405d91d317de031203dc001032a16ac69790af00f60632011c3ef00163652003c00b06aa18b4011830b000d01ee09884770176474c22492270b1a146c03d402384ca186c22d80f506b6084c1aa8c4b232e00041fb81010de6040c07f80d701c2192401186c7044a16ac2ac859109e6063207fc0f506aa18b407f410386b60d5431681030d2e0fbc9e48db9085e0652081c35501c21e0a080c2650c3603d41ad821306aa312c1fb862d02021a6c601939501ae1b7c92080238632008a080c0f506aa18b407080ff8d2e0c2c7f640f586b60b04132861b04260d5422d84451896465c3168001011e135400a830b01ea3114326858b01fe11dc55a80bb23a6031423d82850a360dd491340ff88321eb48e140f58c5a03d42828c0281eb099430d801507de116c07a808906aa1bec35e914301c208143e840f584ca0c2c1f7862d0dea186c26c808f08b6465c07a81ed083a081c3ec40f58c361364047919709920bd407a82730e4a0afc97d8e5b1a4a0c0464b40f5802a023c30d86c724ee0ee42b085930e4a13d415f92fb012235c46fa81c71a4903c60da8a1681d30b3c24385b681ab002c2a540d3868a4262066c00b0dad032600591d2818f002c95e40c5801610b458d40bb817602fe519800b0ec102ee00580010dae2b9a05ac26d00ed02c604784bd0e3d02be00591fa814f002c94140a184ee067a03cc0f100f1027e01386e125050266316808d8016022e01392828113002c37240819882008203ac00b0e4901ce0058ab4802f0fc425c80a7002d017e06780cd08350176420883f0fea3d14057403f897201141f880a7041d) (q (ReplayFast.packedGroup 6 0x7400486fb01361bd435e85bd040a42bc6b685bb0be6104c3e781090319017e27e85010f09007600485f300fe1404013808500fe017c00485f300f60e54143877f273a17c42d48d5d02ae452c9bd810f003a1dec3968082810b01ec1f6805f00121dfc1cf85f1273a16a4279862e80ff01ec1cf809b0dea1bec35e85bd1ace193203dc05f001217cc03d92170a4e019c35e85bd00fe1bec10283e11a5101fe00485f300f6149c01385f100be06249ce83d900f20d142d4914b059a029a033c05100cd01ee02f80090be601ec37a850100fe080a03dc5f30be21af42dd802700f647d203fc0090df2014437a820505161a5a03dc5a903d5017e02f86bd03b616f202fc6f900be08140d7800b0539017e37c83f100f6002c02f407b8b7e1bd400480510be6140402e80dd0972357202ec77f09190026752807f0012074c2de85bf0d7a126c03d400980fe4e74042800905021af496c400980fe009c9ce81851d4a105404486bd0d7616ec2de808b0bde357c3dd84130df6002402e858b0272140c279914b22dd022e0c3807e811301fc0c380da810b47c404d91f310ee3a9410f83271059020e18e83f880ff002c03f80830112020c042807e81130804013877f0dea1af42dd85bd242a106c071921504ae087c0de40859d4a1a2c416408380fe1be437d86bd0d161a342de8223081d02060fc84f70afe23b4954407f80fe18ba004c10b0df21bec35e833b0b761414004407f80fe16fc2dd81fd0d7a1be41f0829c80ff01fc37a86fb0d7a16f46b388e901020f843f44081843e009c0718413217e00bc260804f07f101fe00c850500fe020434b40099d4a103c00492308103088c10d869a80ff14140288691004e1af42de807f07ee0fbc85f802f009e130203fc5051d4a033c26880510d7a16f43488725168a1aec35f8027068a0064380807f098611dc05d86af0192145c062407f804e006475284b503ae0fe48fb808100fe49c430d88d30c6d020613384af0c3501fe0138ea509ca118c055927704ba029a03cc395242e1a5a038cc4b00510086295820305e203b409d401b96f611ec5f540198c5a02240108019003649b2035cd271a5a188468540599d2e3c9c3108f1880ab0dc413140398a660882010c01b00e9006690b80390c32006480c8abc803318b401c83350036008429585330d561a94005928301164574392821b04da0fb400c8fb3083a0d22010c62d011a18b40538055010a1ab400d824307da07ec316803901a60cd430c8059092a01ac005802080b33fac6e340558c5a00e430c801b26d20c540b185ef03020edc392926c8073027403b8039030e0e641f986c311ae186c1a59050807302740008077004e002c1f692fb0071013e01180a6809b002c357401ba792006c296804d0bca013c026801b0c0214b498f862d1f29013e300830b0f31013690b801b80e2006c1358271014d006e05993c900361ab417785f3003701c4300861b00aa016402780b300522d1400e862d115e028400d8083267e1244352817d11d2013403c877f014501e6040807907c60acc0db404d8c02186c0be86a511d214cc0388059016618b4050801b267e1ea483980a3009a42fc9a9839907f101e60e48079186501c6038862d00fe3d5408285f280e301c4042c62d01090286316808987e6029a040c90d00920a92038d3c900e21a9417785f280e318b405980830c024cfc4748c350d5a129c060907300e205f425f80ad0c360c3c7df839301121b1a038c60101664cfc4748c35094e0304839862d1c5a020c24893c920be020430c8231061e422c0388561014216f497186e481030204300905f0b524822060c57d225e186c1198433223611a2040c60101664cfc9e485f10102357c3d4800911d102062f88d5f0bde1a9461a808104361f3a040c0b30c5a17bc35288e91c5a41cc2f880830c024cfc24882e7018205f4040890481833bc447482e720be3c2423486012792186c845808901410206005808081670274059801d07da0fcc0b640b387da1a9c4748001016618046e0861b086611a41f985a905c902ce3538c348107020c04ec62d014d020e04180010b4e02743a083350bed0276351800107da020c1368601279205d4287841d0c32169c04e8021120a25aa04ec00107da020c136860102e609840b685a7188102160668ae68107169c300861b07da0fd42f786a502fa417c2cc4079968a263c23d898480df01bc03c84b910ce0ecc0fb864f01e206cc34481b90a520272037c06f097201e61f6921480df0f8c2df406d80162a52031c00b150101768399214802f005c022405b8a8a0172029c00b08ed012e0d68c3a8093252423d8938807b197406383f305f500ee018801f04f500e6029803b1d1200e403680c3054e3d9c72c403987ea00f4029803902fe00ec1d2810507da241c88e8d57217e006c03f4039807a014c6b7803b1d120fb41c48c9307ea00e40c983bf1be2020c08b804900963b3488b87110e263f743b4813d07e648dc13380551cb23bd41148f790dfd012e1c4804903fe042c11283f306ca48dc176801b102205da024cd6f1be2045c01c8d231aae1cda01ec14900a6022c1f68049004200f40428c92807b014c01d808b07da01240108e8900c6012c766832301e602cc7118965130221c448483a5074e05441df8df11cca07a401e87110e2e) (ReplayFast.packedGroup 6 0x1b84364804b153e2a945518a9d0b8a024c54c404b806a012c02b86631729015e5a2804b0bf6183402b80dd06e20382025c057006a1b7c528809b17762f0c5c385c5168a1b7c3648b5f0596012c7d3866f09461fbc5e693351016458c5e7409b80ae00d45a2809b01762e5428a8bf28137015c06e8371006a1b7c5288b450d921aec2e2809b1736038c07286850c96128c025852081cb197c60b40e3894a03a423f409b81ba015c2e28371006a1b7c5288b450d92026c07185fd174a2dec00d82d481c7171412281a908fd026e02b8b450dbe16ac63680e50175015e06e80350dbe29445a286c916062e5c02b85fb0bfa301460680990b5631b45b885350ee2026a02bc37103aa3b1201ac6df01ba2d1437086c9006a015c07680e3180a195c60640ed94a22ed40758ad881c72d1401a805701d2038c3708aa70cae2ab2074c5fb0bfa3052071c0dd06e2015c36f8a51168a4aac3f380e3048a2eec8d08bf881c7148402bc03501761b7c06e809f168a1b8436480570c5a038a02bca5100ae2f7c5528c0d08f60dc45b9405780ae19545f540578a3619545e6805717f9038e6108c0f155e2fb45ff85fd06e2091201acb450dbe00d407185ab18da02645f68bff15ca303c072c47b0b8a3caa071c0350dbe03745a286e101c6303c5578bed182e2ffc1b885fb048a2b92071c0e30dbe294406e8b450dc21b2435d8685120216ac290864b0e1a128c24580eb08f603a474e8f2d154a039460240eb95422f841b881ce81d311ec0258f9f1d3a2fe455180e58c3a11441b88ec481c703745a286e10dbe2c0c5da8a9f17762f0c1b885fb01c3091429040358dbe03745a286e1006a2c0c5da8a9f17760dc40708bc30bf609145af40e196062ed45dd85c50b560b2c6368f2a806b1b7c0138035018901b636f806c806b00d45a280cd01c2198450840358cba027c01a8023180900d65a2865d013e038c5fc80bb006a0b8a071cb4501c3171409180ba81bf1af44b34035888a00d206ec027148d036e2d481270ae103660b28209023e063206bcb750b55034e022896f00020322068d1651c5e186a05fc435005102ae01380c8814718d404ac0190c6d02063cf87f3033a03a43b7406d87120312031c07d01fa15ca022c063078e0a8c0538045169e0fcc2c44045808a018c1e38b3d0102018c1e383f302d1011603183c7017e291c1f9802700c60f1c00c8b350546002c4e980a315ce2d1403682610c3245741f6806305060f1c49a802716a6235c005841d25f62b0474083310cb602ac5a5804506a22bec2268b0c80db018c1418027078e0a8c00583ed083a4bec32d8b4b184e101471b82b50562319c0ee8e7680c7018c03680818546029a036c081054601b41fa800b012a006405a843700f50206151806d01a2002c00480d5014e1c9454580b50c02269c78188490cce02143f1808100b646bc05583cf00d50346151806d014e009c02840bf854600ea055c00b15120f1c594407f804e00e203cc46f00324c6a037c265015d012e2e28f410a8e1b6423d926280130024013802100961974029404b8016183429080270082012c0648fa3018a1c941fb807f0cc611ec030867900f200e2025c60d0a42009c00587250cc611441d58061018a0f3c01c91310fce21247d880728013002402580c901160eac062800b0096022c39280510012032432e80530cca198c781806110821f84197803902be005403789b48117002c3ed404b80160fd40204009801601041fa800b00823e8c02887250c72008406285cf24ca3c0c3358849101a002405f925500c2054c04580391d4a012a045cf03109220342e79255107e1fac932885306661b2c341808b25ee3edc23a87d280133c0c424880d107e1fac42087f524ca173c42983330d9615042a780090532160401c84f920fa1ee40558d02819b009c010405d818e0174539401d804e0072061c265014d030602080c6811f023c1eb40b3828a17ca056c22101ca1bdc19c86ac815703e40f840a5804e028a04dc47b1e51025600580a481171b3c8f240899a9a0252042c00b069d020e005842c8103002c077407f8016283203dc00b0a9101e6037878e80d7002c2e3406780161122030c00b26c1017e00591d080bb002c8c440598016461a028c00b034900ee00592868073002c2c6402f84ca008c01440218016489a00ec3870851002614c83a310a5001e00380090be6017c00e80df00424dec34b80d900f1008600e8415001217cc02f877f242e01740d58020803b001c00485f31d4a00e475280090be62db400e802f00761af437085bb0b7a35b4317818d0e8204241b5861a80773a9400485f316da007402f86f900a20394084800b083647dc665402f801217cc02f86bb073e019a003c6f50d7a16ec35d80090be6017c752800725360fc4250802f003235741b584b5011a234c30d402f8df61bd435e85bd040a0074004800707e2450c1a1831f0136365476b8d67215e35b42dd848b0d76009c2f985e30b5a00bc1fb864d0e4a2d1403f927123ea00dc01d805900f60c24041806b00c203ac17b80811da1020e70c82f719e901ee4f78663143500be37a86bd1771001e00486fb01361bd435e85bd1ace08142dd86bb0be601ec0db802f000e19348fa807fa42e18ba003c07b0942002437a86bb004e17cc02f80191aba0fe4003863680f7)))) (q (q (ReplayFast.packedGroup 6 0x241424a85ab001e45040478891260500f6000807b008a002405a8416802f009c0288001008a002405a83ed0fc6292c12a800102a20fb4013805100ee098403a80b5248618640589109005e1d5c0354009807a002400b800700821c940288663008e0fc40af866507ee26d2023c04d0002021200bc0bb007a00bc023801701a60cbc3f388491e060142023c03d0012475c020403d818e000406a40398b52018a017c039000201144b9401d88a202ea00dcfb905de0e0a00bc075003600f4005800d804e02bc3008047009200bc04c801b004e00142cb93c90042032402980731f62210442487e1101a00340258445028e022c00b851b003a17ac019820b2605012e42087e10132009c02991310cbe3e0402f804d079e020a006c027019201cc7d888410fc2006c12e9289001a111400b9131079e017a024c005004e01245d38541014e032403992891f6211148784049809202649e48601000a009c053805300e6011c7d888410cbe1f84026801705b21efa024c04924ea1b9c42087e1002f0264017802700420324029808b018a146c9068f810f720134222801700bd01269e48601000a026431b80470f7e10a41f280050df1011e13580be807b009c00580c0805f00bc00dc3f7003600f401a401b801600f433080270036266201ec00500160b6c39240378d0a14b482d80b3015a0d84051402f806e00bc0038005004e002c05380c900be1c9402085451d76031c5b68601018a0fe404585970d9e032c995804b107e43cc3f58445028e06340398159258500de013800b00c2010402380c6805f002c01740058dc200f400283f7005f010401380c7005e029a002c011000a009c01b804900320ef2024c005004e00dc51f8663146900f60088027000a00dc52b803d14e6011e00c865f00a500f60028027006e198c52b4037800a037400880050dc2009c01b803d0a5a011c91f8040808f009c51f403d807a014a01bc011000a009c00c8053014e00bc011c6611331006e1e28022800b009c3708011000a00dc00d83c50032008e21b8052803700dc00d8005004e008c0574037800a1b8401b80050dc201641e2853e806f0fdc02080588037006c0028027018e198c030401b800a004400c80270dc200a403783c508f9001601b801b00aa10142228011000e011c00c86df14a22d14055800507ee0fbc02481370ace1f7c02b8ac70cbe2b4202bc081165100160238037002200640024055802200dc00c804700aa099400240499292255449f8049180224e202ac011012a00da023c011006e006402386368097086c1118118808f004400d80372792011c347869100aa012c2f940558036011c34886f3006e4f2400880070d761ec410d805505b23fb47a8861b028e036446940558036011c3238011006e14bc35d80550022001c01b801b080a11142858b45015602ec036847b275a2ca202ac02304d60bfc30c902f09c5011e00880370036001c35d864d186a011c7a8861b225e1bea023c01b0d761934023833f0df5011e00d8037186a12cc9e48011008e012e10d89dc808f17cc00840378036004435d862f0d0a192c01b852d09664c7c0518375015100de00880070dbe006c31786bb0d0a192c24586e112021c340258a51168a02ac290803708ce11ec7478f811e3618743ef922b008e198c54e4047954e01545f0401b8dc21c945a2801b01d2004400386df14a202ac0238057012204dc59e8521000e1c9422884970cae1f7c9158a9080af1b84392801b0609011e3928027038629ca00dc01b0022006401ac02700a5006e013801b006a011c52380110dbe001c5288b450dc2009c02b804f1365015e2fe86c906e220cc40c804f141201a44f040478dc2009c5488a43144a008c1e18996806b01e4008401b81ba1b8454a86df0036196c5f5401b968a0ec400886df06e2001c5288b450d92006c23d809b0e4d006e32d8b7a802300440218011006a006c32f802700c100d60088009004e00d401380c6803700440048027018e006c01380358132014a00dc0cd0dc2004439280df099218e400480270dbe1b2437388410fc21fd40418d411f02011c03f87b91e82144c22b40118dc21b7c35d86bd013e00d402b932301be004404980b90caa1a7c9888b45181a2fac60a85ab16f602dc00d851b050a3ca4222853d237616ec2de861b021212d46b688d3273a063205cc65d0021024e008803500ae037c1e04011804e032404f803500ae004406f8b450bfa03a43168c20802303740498371006a015c06f809f0dbe1b240088beb18421c2c31684fb1829004606e809306e200d402b80df013e1b7c36486bb0cae196c05c8bed002228a445d870a817302e42a192ab0fce18b42b28305026e024205cc62d17c1015e02b80938dc22a5202bcb3500ae027c3168092813717f45a540938096015c5a286df0d7611bc342864b091616ac2338521006e133202bc6df026a015c5e783c100ae2e1c5e785190dbe16ac1658c6d088d015e025809300ae026c2a180dd06e22d1437086df0d923b1496385ab0a6a1dc49468f290e12187c754409b80ae012c049854301ba0dc436f86c9168a16ac29a8771258e3ca413a801a80af027c35d80568127027c35d844500af15bc002404b8dbe009c062403581ba2d1437086df0d92294401a804b176a2e3456c80eb013202e2025c035168a) (q (ReplayFast.packedGroup 5 0x1442e28054806300c4014407b88f602ea017c5c3005d01e625c802e80ef12ec017406f897a00ba020c55b005d007e2ae802e801b007c0064037a78e00da01ec389019100de2d4884a805b00040234011808a0102007c66500b5000e008800b000600b437a86bb073a003a016c685001d0046839800f8132020402f4005a52a01ba001c07900be1dfc007807900be1a14163800f00f2017c04686851c620014013836d096600f4356836106b21f5416d86bb0022240417583f9005a00dc07380030296085c0f2403d801e01e402f836d004e3d441fc8037801e01e402f81f514da01fa007c07900be00dc046800506ba352400782db0d7a1aec0088901007a0c3c03b400f800a49bc007841b20e501e6046862d010101de2b8857503120b3201bc08d0c5a005c01b865700bd00de38689010d76182405e4005800a001e041805e800b1a14002800720b60fbc90b83570fd1001e03d8064800b1a14002803705b6001c03c40378d0a006429680370d7618d4325931f096602a42f982010df500de7188097006d00167188005012e00dc00c807680f7020c03d805e81070064040c657002d01ee03d807f800a0b6a03dc2db0992001c342807983b21aec06d864a801300245a2407780120caa03ac00925f501ce00488f280e3002492c406f80122232036c00911ad01ae0048ac080d300245a7406580122bea031c009123501860048a4680bf00245a5405d8012280202dc00913a501660048a2c80af00245a9405580122fc2028c0091825012e00489bc8093002449a40478012262a021c00912c10106004897e807f00242c48052807b135466b40318a9e00ba015c3cf005d0026005800880373a9c296801a805316ec0174023a23600ba00bc0d500020172006c03100560732004c03d001218b43928017001a014c32f8046801b00a401e8009011200240068051001200f400b86cb0dce21043f0803f00a6008c02986cb0dce21043f0803f078a10da01fd3c9022a00bc17184452262010a014c009279200f400b80bb098e010436883c5147a1b9c42087e10052021c0068fb7009217242e7802f007e259c22285410aaa158c52c4049a792297c33089a505c604542229131005d00a600b8041078a002401e802904ca0ef2020c03d00120124020802880930124004800d098e180400b80bb00420144021851b1e06016c7c1802f0b9e259c2aa80c4809300249e4803d010e00f4004860100e20106132847c807b02bc00bc0090176000401380b500ea01dc032860104e2098402280510d96005c373883f1e8a00f405280190c320fb420e8a4b128a490c287866b11d236ec06787f901a2) (ReplayFast.packedGroup 4 0xa400880170cae017c332801500ba0164663883b094601e42a28017003a199400485fb0da63e6c762819d06e601841fa8062802b004400b8033002a0fcc004806106e603242fd801d04c6031201ac011000900ce008802f802e199403f8043009500a60098034804f0fd4030401f802601a2008c01300d218b400840138d3e004c1fb83f5007d004e330805b00260fcc0304013804e004c1c4806e8027197400b83ef0712195402f8073007a007c2a2800b00ce00ec024807505c604dc00484450025007e300919700f21944170802f003e0c5c0208032803f007c014402f808e00bc00f8032804f0e2432e8017009e009a001c0030c5d00d6001803480ff0fbc03540278006009c038404380860e24053807f0c5a001203fc04d00a6010a026c66100b5010e1f68060800300540008005801e005a000c5a518ee1ce422e814302a200040058043000a234a021c151014d00060008151013900065ba80010b4a1ce422e810d1902167a000c001023a002c0a7873908ba010c9e4860100660e1416282e924f2309c148862d0255010e02f815116ea1964026400196ea005402180011f460fe2021c015008a010a029c38900a501c6029806f8cbe0132016c02d009901560008010804b14140124047808201bc0174043808e199c021405180e2))) (q (ReplayFast.packedGroup 3 0x1e0098389000a000c005806700d601d400e40058026001400b865d00a5001600880050036001a004c01f004e00440008389018a01ec004401f88e600bc008800100060154062806700160f4403a801f0bae012200fc00b00060f4420e80750022000402a80c500ce00742d48023077e172a00ec01100020314010905910ae1e8403090430332008c008401580f200c2009c05500c100460098011008a005403480a1002e198c0164015808a016c333802c8023007c030801d006a00cc1e88029001601d400a8011002e195c02f802101920fdc0248461228e00ac062401f87e600d200ec02900ad005601983d1003e) (q (ReplayFast.packedGroup 2 0xc002800100da00da003c00300020064034865500bd0006036800507e6001400180a100e20014001801100024f1c1f9807d2766030c06b400580aa00140268068800b0274001c003002e198c0324003802e003c005800307de00440008005000e01440048075083a03dc77f40078022001c1f7801513ad) (ReplayFast.packedGroup 1 0x240088003000a001c300800100da006400685a9007210e41708651004a01dc24940098022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38224 : (runProg 6 (evenMask 217) (s38224,get4 s38224 0) p38224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h54 h64 h76 h94 h96 h100 h111 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z5275 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1568,Z5836,Z1568,Z1568⟩,⟨(R u121 Z2538 121),(R Z7384 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4260,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z924,(R (R (R Z5431 u32 32) u96 96) u100 100),Z924,Z924⟩,⟨Z1787,Z6833,Z1787,Z1787⟩,⟨Z2849,Z7597,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),(R Z4730 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u54 Z1086 54),(R (R Z5609 u32 32) u96 96),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2013 71),Z6952,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,Z7781,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5126 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1277 121),Z5711,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),Z7162,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R (R Z5305 u115 115) u124 124),Z799,Z799⟩,⟨(R Z1603 u96 96),(R Z5869 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2632,Z7455,Z2632,Z2632⟩⟩,⟨⟨Z289,(R (R (R Z4422 u32 32) u96 96) u100 100),Z289,Z289⟩,⟨(R Z969 u115 115),(R Z5479 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6865 u44 44),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u54 Z2881 54),Z7618,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4953 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R (R Z5626 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z7004,Z2052,Z2052⟩,⟨Z3375,(R Z7808 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z615,Z5205,Z615,Z615⟩,⟨(R u28 Z1346 28),(R (R Z5745 u115 115) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2241 u111 111),(R Z7224 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R (R (R Z5347 u32 32) u96 96) u115 115),Z859,Z859⟩,⟨(R u65 Z1704 65),Z6755,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z7505,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4447 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 Z1003 116),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1920,Z6892,Z1920,Z1920⟩,⟨(R u121 Z2961 121),(R Z7674 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z469 76),Z5020,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1171 71),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z7047,Z2083,Z2083⟩,Z3425⟩,⟨⟨Z652,(R (R Z5236 u32 32) u96 96),Z652,Z652⟩,⟨Z1393,Z5773,Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),Z7278,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5382,Z899,Z899⟩,⟨Z1756,(R Z6802 u44 44),Z1756,Z1756⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7548 u44 44),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4532,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1056,(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),Z1056,Z1056⟩,⟨(R (R Z1974 u110 110) u118 118),Z6923,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3057 121),Z7718,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5071 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1227,(R Z5671 u100 100),Z1227,Z1227⟩,⟨Z2136,Z7089,Z2136,Z2136⟩,Z3471⟩,⟨⟨(R u94 Z692 94),(R (R Z5256 u100 100) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1476 94),(R Z5805 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2427,Z7326,Z2427,Z2427⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z754 u111 111),(R Z5283 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1576 u32 32),(R (R Z5845 u115 115) u124 124),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u121 Z2551 121),(R Z7394 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,(R (R Z5435 u32 32) u96 96),Z940,Z940⟩,⟨Z1802,Z6838,Z1802,Z1802⟩,⟨Z2855,(R Z7601 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4908 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,(R (R Z5613 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z2024 u111 111),(R Z6956 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3322,Z7786,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),Z5145,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1288,Z5717,Z1288,Z1288⟩,⟨Z2217,Z7182,Z2217,Z2217⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z5310 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R Z7470 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z294,(R (R Z4428 u32 32) u96 96),Z294,Z294⟩,⟨Z973,(R (R Z5501 u115 115) u124 124),Z973,Z973⟩,⟨Z1893,(R Z6871 u111 111),Z1893,Z1893⟩,⟨Z2914,(R Z7623 u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4981 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,Z7010,Z2059,Z2059⟩,⟨Z3384,(R Z7823 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z625,Z5211,Z625,Z625⟩,⟨Z1358,(R Z5750 u124 124),Z1358,Z1358⟩,⟨(R u76 Z2281 76),Z7242,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,(R (R Z5351 u32 32) u96 96),Z879,Z879⟩,⟨Z1717,Z6765,Z1717,Z1717⟩,⟨Z2764,(R Z7509 u111 111),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 Z1012 116),(R Z5549 u124 124),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,⟨Z3018,Z7697,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z478 76),(R Z5027 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1177,(R (R Z5647 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z7059,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3441⟩,⟨⟨Z663,(R (R Z5240 u32 32) u96 96),Z663,Z663⟩,⟨(R u28 Z1409 28),(R Z5782 u115 115),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2404,(R (R Z7287 u44 44) u111 111),Z2404,Z2404⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z5390,Z905,Z905⟩,⟨(R Z1760 u100 100),Z6810,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2795 54),(R Z7554 u111 111),(R u54 Z2795 54),(R u54 Z2795 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4582 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R Z6928 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3211,(R Z7723 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5102 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1232 u96 96),(R Z5680 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7122,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R u7 Z707 7),Z5262,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R Z5810 u115 115),Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7347,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z5290 u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1592,Z5851,Z1592,Z1592⟩,⟨(R (R Z2584 u52 52) u58 58),Z7417,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z247,(R (R Z4318 u32 32) u96 96),Z247,Z247⟩,⟨Z944,(R (R Z5439 u32 32) u96 96),Z944,Z944⟩,⟨(R (R Z1816 u100 100) u115 115),Z6851,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2866,Z7606,Z2866,Z2866⟩⟩,⟨⟨Z386,Z4926,Z386,Z386⟩,⟨Z1108,(R (R Z5617 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2035,Z6976,Z2035,Z2035⟩,⟨Z3351,(R (R Z7791 u44 44) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5164,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5728,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2225,Z7203,Z2225,Z2225⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z5327 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z6719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u116 (R Z2714 u115 115) 116) u124 124),Z7478,(R (R u116 (R Z2714 u115 115) 116) u124 124),(R (R u116 (R Z2714 u115 115) 116) u124 124)⟩⟩,⟨⟨Z298,(R (R Z4432 u32 32) u96 96),Z298,Z298⟩,⟨(R u28 Z981 28),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,(R Z6880 u44 44),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z7639 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R (R Z4987 u32 32) u96 96),Z440,Z440⟩,⟨(R u7 Z1148 7),(R (R Z5634 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,(R Z7018 u44 44),Z2072,Z2072⟩,⟨Z3390,(R (R Z7837 u44 44) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z638,Z5219,Z638,Z638⟩,⟨Z1385,Z5754,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z7260,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z886,Z5364,Z886,Z886⟩,⟨Z1726,Z6782,Z1726,Z1726⟩,⟨(R (R Z2770 u118 118) u125 125),Z7517,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1025,(R Z5584 u124 124),Z1025,Z1025⟩,⟨Z1937,Z6903,Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z7705,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5045 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1206 u32 32),(R (R Z5651 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2117 121),(R Z7064 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3447⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5244 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1447,(R Z5788 u124 124),Z1447,Z1447⟩,⟨Z2409,Z7299,Z2409,Z2409⟩,Z3666⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4139 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z910,Z5402,Z910,Z910⟩,⟨(R Z1764 u100 100),(R Z6814 u44 44),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2830,(R Z7563 u44 44),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4619,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1074,(R (R Z5601 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z6935,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7770,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z532,(R (R Z5118 u32 32) u96 96),Z532,Z532⟩,⟨(R u57 Z1239 57),(R (R Z5691 u100 100) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7144,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R u7 Z716 7),Z5267,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5816 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z7366 u44 44),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z788,Z5299,Z788,Z788⟩,⟨Z1598,(R (R Z5864 u115 115) u124 124),Z1598,Z1598⟩,⟨(R u116 Z2602 116),Z7436,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z270,(R (R Z4370 u32 32) u96 96),Z270,Z270⟩,⟨Z964,(R (R Z5452 u100 100) u124 124),Z964,Z964⟩,⟨Z1825,Z6857,Z1825,Z1825⟩,⟨Z2875,Z7612,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1116 94),(R (R Z5622 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2044,(R Z6988 u44 44),Z2044,Z2044⟩,⟨Z3357,(R Z7800 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R Z5195 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1338 u92 92) u122 122),Z5739,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2237 u111 111),Z7218,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z5343 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z7494,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4440 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z997,(R (R Z5513 u32 32) u96 96),Z997,Z997⟩,⟨Z1905,Z6887,Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7659,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5000 u100 100) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z5639 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),Z7026,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3415⟩,⟨⟨Z647,Z5225,Z647,Z647⟩,⟨(R Z1389 u92 92),Z5761,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2339,Z7266,Z2339,Z2339⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z891,Z5373,Z891,Z891⟩,⟨Z1743,Z6795,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7535 u44 44),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4466 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1046,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1046,Z1046⟩,⟨Z1957,(R Z6913 u44 44),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7712,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z5061 u100 100),Z493,Z493⟩,⟨Z1215,(R Z5659 u100 100),Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z7074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3454⟩,⟨⟨Z683,(R Z5248 u100 100),Z683,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),Z5795,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2420,Z7308,Z2420,Z2420⟩,Z3690⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4184 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z914,Z5416,Z914,Z914⟩,⟨Z1771,(R Z6825 u44 44),Z1771,Z1771⟩,⟨Z2839,Z7581,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R Z4716 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R (R Z5605 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6940,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7776,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1270 121),(R Z5702 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z7155 u111 111),Z2189,Z2189⟩,Z3506⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5826 u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2507,Z7377,Z2507,Z2507⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z5277,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1569,(R Z5837 u124 124),Z1569,Z1569⟩,⟨(R u121 Z2541 121),(R Z7385 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4262 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z926,(R (R Z5432 u32 32) u96 96),Z926,Z926⟩,⟨Z1788,Z6834,Z1788,Z1788⟩,⟨Z2851,Z7598,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z364 71),(R Z4731 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,(R (R Z5610 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6953,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z581 76),(R Z5127 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1279 121),Z5713,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),(R Z7163 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z5307,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1604 u96 96),Z5870,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2633,(R Z7457 u44 44),Z2633,Z2633⟩⟩,⟨⟨Z291,(R (R (R Z4424 u32 32) u96 96) u100 100),Z291,Z291⟩,⟨Z970,(R Z5486 u124 124),Z970,Z970⟩,⟨Z1871,(R Z6866 u111 111),Z1871,Z1871⟩,⟨Z2888,(R Z7619 u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4966 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z7005 u44 44),Z2053,Z2053⟩,⟨Z3376,(R (R Z7812 u44 44) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z5206 u124 124),Z620,Z620⟩,⟨(R u28 Z1347 28),Z5747,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,Z7227,Z2269,Z2269⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R (R Z5348 u32 32) u96 96),Z864,Z864⟩,⟨Z1706,Z6758,Z1706,Z1706⟩,⟨Z2757,Z7506,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4448 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 Z1006 116),(R (R Z5520 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1921,Z6893,Z1921,Z1921⟩,⟨(R u121 Z2962 121),(R Z7675 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),Z5021,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1172 71),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z7049 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨Z653,(R (R Z5237 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1396 28),(R Z5777 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7279 u44 44),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z5383,Z902,Z902⟩,⟨Z1757,(R Z6803 u111 111),Z1757,Z1757⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7551,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4540,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1058,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1058,Z1058⟩,⟨(R (R Z1975 u110 110) u118 118),Z6924,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3060 121),(R Z7719 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R (R Z5075 u32 32) u96 96),Z519,Z519⟩,⟨(R Z1229 u96 96),(R Z5672 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7101,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3472⟩,⟨⟨(R u94 Z695 94),Z5258,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1481 94),Z5806,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,(R Z7328 u44 44),Z2454,Z2454⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,Z5284,Z758,Z758⟩,⟨(R Z1577 u32 32),(R Z5846 u115 115),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2556 u115 115),Z7399,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4288,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z941,(R (R Z5436 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1813 u100 100),Z6848,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,(R Z7602 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z368 71),Z4917,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1104 94),(R (R Z5614 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2030,Z6963,Z2030,Z2030⟩,⟨Z3325,(R Z7787 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z590 76),(R Z5146 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1290 28),Z5722,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2219,(R Z7184 u44 44),Z2219,Z2219⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z5311,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2638 u52 52),Z7474,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z295,(R (R Z4429 u32 32) u96 96),Z295,Z295⟩,⟨(R u28 Z975 28),(R Z5502 u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1894,Z6873,Z1894,Z1894⟩,⟨(R u116 Z2923 116),(R (R Z7627 u44 44) u111 111),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4983 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R (R Z5631 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z7012 u44 44),Z2064,Z2064⟩,⟨Z3385,(R (R Z7827 u44 44) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z629,Z5212,Z629,Z629⟩,⟨Z1378,Z5751,Z1378,Z1378⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7244 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R Z5353 u100 100),Z882,Z882⟩,⟨Z1720,Z6773,Z1720,Z1720⟩,⟨(R (R Z2766 u118 118) u125 125),Z7513,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4454 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 Z1015 116),Z5550,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1925,(R Z6897 u44 44),Z1925,Z1925⟩,⟨(R u57 Z3019 57),Z7699,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z479 76),Z5029,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1182,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z7060,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3443⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5241 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5783,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2405,Z7293,Z2405,Z2405⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z906,Z5394,Z906,Z906⟩,⟨(R Z1761 u100 100),Z6811,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2825,Z7556,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R (R Z5598 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6932,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,(R (R Z7727 u44 44) u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1233 u96 96),(R (R Z5685 u100 100) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2164,Z7137,Z2164,Z2164⟩,Z3491⟩,⟨⟨(R u7 Z710 7),Z5264,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R Z5812 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7349 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),Z5291,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1594,(R Z5852 u124 124),Z1594,Z1594⟩,⟨(R u116 Z2589 116),(R Z7419 u44 44),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z267,(R (R Z4319 u32 32) u96 96),Z267,Z267⟩,⟨Z945,(R (R Z5440 u32 32) u96 96),Z945,Z945⟩,⟨(R Z1817 u115 115),(R Z6852 u44 44),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2872 u115 115),Z7607,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R u94 Z1110 94),(R (R Z5619 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2038,(R Z6978 u44 44),Z2038,Z2038⟩,⟨Z3352,(R Z7793 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5171,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1319 94),Z5729,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2230,Z7204,Z2230,Z2230⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z6720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R (R Z2715 u100 100) u115 115) 116),(R Z7479 u44 44),(R u116 (R (R Z2715 u100 100) u115 115) 116),(R u116 (R (R Z2715 u100 100) u115 115) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4434 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z982,(R (R Z5510 u32 32) u96 96),Z982,Z982⟩,⟨Z1900,Z6884,Z1900,Z1900⟩,⟨(R u57 Z2941 57),Z7652,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R (R Z4988 u32 32) u96 96),Z446,Z446⟩,⟨(R u7 Z1149 7),(R (R Z5635 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z7022,Z2076,Z2076⟩,⟨Z3410,(R Z7839 u44 44),Z3410,Z3410⟩⟩,⟨⟨Z641,(R Z5220 u124 124),Z641,Z641⟩,⟨Z1386,(R Z5756 u115 115),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7261 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,Z5369,Z887,Z887⟩,⟨Z1727,Z6787,Z1727,Z1727⟩,⟨(R Z2771 u125 125),(R Z7518 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1032,(R Z5586 u124 124),Z1032,Z1032⟩,⟨(R u54 Z1940 54),Z6905,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3029 57),Z7706,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z484,(R (R Z5049 u115 115) u124 124),Z484,Z484⟩,⟨(R Z1207 u32 32),(R (R (R Z5652 u32 32) u96 96) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2119 121),Z7068,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3449⟩,⟨⟨Z679,(R (R (R Z5245 u32 32) u96 96) u124 124),Z679,Z679⟩,⟨Z1458,Z5790,Z1458,Z1458⟩,⟨Z2412,Z7300,Z2412,Z2412⟩,Z3668⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4140 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z911,(R Z5406 u124 124),Z911,Z911⟩,⟨Z1765,Z6817,Z1765,Z1765⟩,⟨Z2831,Z7567,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),(R Z4688 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1075,(R (R Z5602 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z6937,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3255,Z7771,Z3255,Z3255⟩⟩,⟨⟨Z535,(R (R Z5119 u32 32) u96 96),Z535,Z535⟩,⟨(R u57 Z1242 57),(R Z5692 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7146,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R u7 Z719 7),Z5268,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5817,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z7367 u111 111),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R Z5301 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1600 u96 96),(R (R Z5866 u115 115) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7438,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z272,(R (R Z4372 u32 32) u96 96),Z272,Z272⟩,⟨(R Z966 u115 115),Z5461,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1831,(R Z6859 u44 44),Z1831,Z1831⟩,⟨(R Z2876 u115 115),Z7613,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z410,(R Z4935 u124 124),Z410,Z410⟩,⟨(R u94 Z1119 94),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2047,(R Z6989 u111 111),Z2047,Z2047⟩,⟨Z3359,Z7802,Z3359,Z3359⟩⟩,⟨⟨Z602,Z5197,Z602,Z602⟩,⟨Z1341,(R Z5741 u124 124),Z1341,Z1341⟩,⟨(R Z2238 u111 111),Z7220,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5344 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z6733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2723 54),Z7495,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4442 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z999,(R (R Z5515 u32 32) u96 96),Z999,Z999⟩,⟨Z1911,Z6888,Z1911,Z1911⟩,⟨(R u121 Z2955 121),Z7661,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),Z5006,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1165 71),(R (R Z5640 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2080,(R Z7027 u44 44),Z2080,Z2080⟩,Z3418⟩,⟨⟨Z649,Z5232,Z649,Z649⟩,⟨(R Z1390 u92 92),(R Z5766 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7272,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z892,Z5374,Z892,Z892⟩,⟨Z1744,Z6799,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7538,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4468 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1047,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1047,Z1047⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z7713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z514 u12 12),Z5062,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1220,(R (R Z5661 u100 100) u124 124),Z1220,Z1220⟩,⟨(R u121 Z2126 121),Z7075,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3458⟩,⟨⟨(R u94 Z684 94),(R Z5252 u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5796,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2423,Z7309,Z2423,Z2423⟩,Z3691⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4202 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z915,(R Z5417 u124 124),Z915,Z915⟩,⟨Z1773,Z6830,Z1773,Z1773⟩,⟨Z2842,Z7582,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R Z4721 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u54 Z1080 54),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1997 7),(R Z6942 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7777,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5123 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1271 121),(R (R Z5703 u100 100) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z7158,Z2200,Z2200⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R Z5272 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R Z5831 u115 115),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7379 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z5279,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u32 32),(R Z5841 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),Z7387,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4264 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z5433 u32 32) u96 96),Z935,Z935⟩,⟨Z1790,(R Z6835 u44 44),Z1790,Z1790⟩,⟨Z2853,Z7599,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z365 71),(R Z4732 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u54 Z1092 54),(R (R Z5611 u32 32) u96 96),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2019 71),Z6954,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,(R Z7783 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5136 u100 100) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1280 121),Z5714,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u44 44),(R (R Z7167 u44 44) u111 111),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u96 96),(R Z5308 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1605,(R Z5871 u124 124),Z1605,Z1605⟩,⟨(R Z2634 u52 52),Z7462,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z292,(R (R Z4425 u32 32) u96 96),Z292,Z292⟩,⟨Z971,(R Z5492 u124 124),Z971,Z971⟩,⟨Z1879,Z6869,Z1879,Z1879⟩,⟨(R u116 Z2910 116),(R Z7620 u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R (R Z5628 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z7008,Z2055,Z2055⟩,⟨Z3378,(R Z7814 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z621,Z5207,Z621,Z621⟩,⟨(R u28 Z1349 28),(R Z5748 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2272 76),Z7232,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R (R Z5349 u32 32) u96 96),Z873,Z873⟩,⟨Z1712,(R Z6760 u44 44),Z1712,Z1712⟩,⟨Z2758,Z7507,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1008,Z5539,Z1008,Z1008⟩,⟨Z1922,Z6894,Z1922,Z1922⟩,⟨(R u121 Z2963 121),Z7677,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z5022,Z476,Z476⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z7054,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨Z654,(R (R Z5238 u32 32) u96 96),Z654,Z654⟩,⟨(R u28 Z1398 28),(R Z5780 u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2402,(R Z7280 u111 111),Z2402,Z2402⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4070 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,(R Z5388 u124 124),Z903,Z903⟩,⟨Z1758,Z6806,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7552,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4544,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1062,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1062,Z1062⟩,⟨(R (R Z1976 u110 110) u118 118),Z6925,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7720 u111 111),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5089 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1230 u96 96),(R Z5673 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7106,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3473⟩,⟨⟨(R Z700 u110 110),Z5259,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1484,(R Z5808 u115 115),Z1484,Z1484⟩,⟨Z2463,Z7337,Z2463,Z2463⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z762,Z5286,Z762,Z762⟩,⟨(R Z1578 u32 32),(R Z5848 u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2560,Z7400,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,(R (R Z5437 u32 32) u96 96),Z942,Z942⟩,⟨(R (R Z1814 u100 100) u115 115),Z6849,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2860,Z7604,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z369 71),(R Z4919 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1105,Z1105⟩,⟨Z2032,Z6965,Z2032,Z2032⟩,⟨Z3326,(R Z7788 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5156,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1291 28),(R Z5723 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2223,(R Z7185 u111 111),Z2223,Z2223⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5312 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z6716,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2705 116),(R Z7475 u44 44),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z296,(R (R Z4430 u32 32) u96 96),Z296,Z296⟩,⟨Z976,(R Z5504 u124 124),Z976,Z976⟩,⟨Z1895,(R Z6874 u44 44),Z1895,Z1895⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7629 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4985 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R (R Z5632 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z7015,Z2070,Z2070⟩,⟨Z3386,(R Z7829 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z632,Z5214,Z632,Z632⟩,⟨Z1381,(R Z5752 u124 124),Z1381,Z1381⟩,⟨Z2295,Z7258,Z2295,Z2295⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R Z5354 u100 100),Z884,Z884⟩,⟨Z1723,(R Z6775 u44 44),Z1723,Z1723⟩,⟨(R (R Z2767 u118 118) u125 125),Z7515,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4456 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1017 u92 92),(R Z5575 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1928,(R Z6898 u111 111),Z1928,Z1928⟩,⟨(R u57 Z3020 57),(R Z7701 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z480 76),Z5041,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1203 u32 32),(R (R Z5649 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2112 121),Z7061,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3445⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5242 u32 32) u96 96) u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5784 u124 124),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2406,Z7294,Z2406,Z2406⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4124,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,Z5396,Z908,Z908⟩,⟨(R Z1762 u100 100),Z6812,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2826,(R Z7557 u44 44),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),(R Z4615 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,(R (R Z5599 u32 32) u96 96),Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z6933,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7729 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5116 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1234 u96 96),(R Z5686 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2171,Z7139,Z2171,Z2171⟩,Z3495⟩,⟨⟨(R u7 Z713 7),Z5265,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5814 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2498,Z7362,Z2498,Z2498⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z5296 u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1595,(R Z5858 u124 124),Z1595,Z1595⟩,⟨(R u116 Z2590 116),Z7423,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z268,(R (R Z4320 u32 32) u96 96),Z268,Z268⟩,⟨Z948,(R (R (R Z5441 u32 32) u96 96) u124 124),Z948,Z948⟩,⟨Z1819,(R Z6853 u111 111),Z1819,Z1819⟩,⟨(R Z2873 u115 115),(R Z7608 u44 44),(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u1 Z389 1),Z4928,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1113 94),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2041,Z6986,Z2041,Z2041⟩,⟨Z3353,(R Z7795 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5186 u115 115),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u94 Z1320 94),(R Z5730 u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2235,Z7209,Z2235,Z2235⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨(R u65 Z847 65),(R (R Z5341 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z6725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),(R (R Z7483 u44 44) u111 111),(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4436 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z984 28),(R (R Z5511 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1902,Z6885,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z7654,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z457,(R (R (R Z4989 u32 32) u96 96) u124 124),Z457,Z457⟩,⟨(R u71 Z1158 71),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),(R Z7023 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3412,(R (R Z7843 u44 44) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z644,(R (R Z5222 u32 32) u96 96),Z644,Z644⟩,⟨Z1387,(R Z5759 u124 124),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7262 u111 111),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z888,Z5370,Z888,Z888⟩,⟨Z1729,(R Z6789 u44 44),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7531,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1041,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1041,Z1041⟩,⟨Z1951,Z6906,Z1951,Z1951⟩,⟨(R u57 Z3030 57),Z7707,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z486,(R Z5054 u124 124),Z486,Z486⟩,⟨Z1209,(R Z5655 u100 100),Z1209,Z1209⟩,⟨(R u121 Z2121 121),Z7069,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3451⟩,⟨⟨Z680,(R (R Z5246 u32 32) u96 96),Z680,Z680⟩,⟨Z1461,Z5793,Z1461,Z1461⟩,⟨Z2413,Z7301,Z2413,Z2413⟩,Z3670⟩⟩,⟨⟨⟨Z164,(R Z4172 u115 115),Z164,Z164⟩,⟨Z912,(R Z5409 u115 115),Z912,Z912⟩,⟨Z1767,Z6818,Z1767,Z1767⟩,⟨Z2836,Z7572,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4704 u115 115) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6938,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7772 u44 44),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z538,(R (R Z5120 u32 32) u96 96),Z538,Z538⟩,⟨(R u57 Z1248 57),(R (R Z5696 u100 100) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7152,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R u7 Z720 7),Z5269,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5820,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7369,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z5302,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1601 u96 96),(R Z5867 u115 115),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2626,(R Z7440 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z286,Z4408,Z286,Z286⟩,⟨(R Z967 u115 115),(R Z5462 u124 124),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6860 u111 111),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2877 u115 115),(R Z7614 u44 44),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u65 Z415 65),Z4936,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1125 u118 118),(R (R Z5624 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2048,Z7001,Z2048,Z2048⟩,⟨Z3372,Z7803,Z3372,Z3372⟩⟩,⟨⟨Z609,Z5199,Z609,Z609⟩,⟨(R u28 Z1343 28),Z5742,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2239,Z7221,Z2239,Z2239⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z5345 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z6742,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2729 54),(R Z7497 u44 44),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4445 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1000 116),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1914,Z6889,Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R Z7669 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z464 u12 12),Z5008,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1167 71),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),(R (R Z7031 u44 44) u111 111),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3422⟩,⟨⟨Z650,(R Z5233 u124 124),Z650,Z650⟩,⟨(R Z1391 u92 92),Z5767,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7274 u44 44),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3645⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z894,(R Z5377 u115 115),Z894,Z894⟩,⟨Z1746,Z6800,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7540,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4500 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),Z6919,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3034 57),(R Z7714 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z515 u12 12),Z5069,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1221,(R (R Z5667 u100 100) u115 115),Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z7076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R u94 Z686 94),(R Z5254 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5799,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2425,Z7314,Z2425,Z2425⟩,Z3696⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4204 u32 32) u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z916,(R (R Z5418 u32 32) u96 96),Z916,Z916⟩,⟨Z1777,Z6831,Z1777,Z1777⟩,⟨Z2843,(R Z7584 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),(R Z4723 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,(R (R Z5607 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6947,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7778 u44 44),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5124 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1274 121),(R (R Z5705 u100 100) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,(R Z7159 u44 44),Z2206,Z2206⟩,Z3519⟩,⟨⟨(R u71 Z733 71),Z5273,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1565,(R Z5833 u124 124),Z1565,Z1565⟩,⟨(R u57 Z2518 57),(R Z7380 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z5282,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1575 u32 32),Z5842,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u121 Z2550 121),(R (R Z7392 u44 44) u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4280,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R (R Z5434 u32 32) u96 96),Z938,Z938⟩,⟨Z1791,(R Z6836 u111 111),Z1791,Z1791⟩,⟨Z2854,Z7600,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z366 71),Z4906,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u54 Z1095 54),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2022 71),(R Z6955 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R Z7784 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z585 76),Z5144,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1282,(R Z5715 u124 124),Z1282,Z1282⟩,⟨(R Z2214 u44 44),Z7179,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z5309,Z811,Z811⟩,⟨Z1659,(R Z5872 u124 124),Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z7468,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z293,(R (R Z4427 u32 32) u96 96),Z293,Z293⟩,⟨(R u28 Z972 28),(R Z5497 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1885,(R Z6870 u44 44),Z1885,Z1885⟩,⟨(R u116 Z2911 116),Z7622,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4980 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R (R Z5629 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z7009,Z2058,Z2058⟩,⟨Z3382,(R Z7816 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z623,(R (R Z5209 u32 32) u96 96),Z623,Z623⟩,⟨(R u28 Z1350 28),Z5749,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u76 Z2275 76),(R Z7234 u44 44),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z875,(R (R (R Z5350 u32 32) u96 96) u124 124),Z875,Z875⟩,⟨Z1715,Z6764,Z1715,Z1715⟩,⟨Z2761,(R Z7508 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 Z1009 116),(R Z5540 u124 124),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1923,Z6895,Z1923,Z1923⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7682 u44 44) u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z5023,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z7055,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨Z657,(R (R Z5239 u32 32) u96 96),Z657,Z657⟩,⟨(R u28 Z1403 28),(R (R Z5781 u115 115) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2403,Z7282,Z2403,Z2403⟩,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4072 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z904,Z5389,Z904,Z904⟩,⟨(R Z1759 u100 100),Z6809,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7553 u44 44),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z334,Z4560,Z334,Z334⟩,⟨Z1064,(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),Z1064,Z1064⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7722,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z5098,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1231,(R Z5679 u100 100),Z1231,Z1231⟩,⟨(R (R Z2161 u46 46) u58 58),Z7112,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3488⟩,⟨⟨Z705,Z5260,Z705,Z705⟩,⟨Z1485,(R (R Z5809 u115 115) u124 124),Z1485,Z1485⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7339 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,Z5288,Z773,Z773⟩,⟨Z1579,(R Z5850 u124 124),Z1579,Z1579⟩,⟨(R u54 Z2579 54),Z7405,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4317 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R (R (R Z5438 u32 32) u96 96) u115 115),Z943,Z943⟩,⟨(R (R Z1815 u100 100) u115 115),Z6850,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2865,Z7605,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z370 71),Z4922,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1107 94),(R (R Z5616 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2033,(R Z6967 u44 44),Z2033,Z2033⟩,⟨Z3337,Z7790,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z594 76),(R Z5163 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1302 28),Z5726,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z7196,Z2224,Z2224⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5314 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,Z6717,Z1680,Z1680⟩,⟨(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),(R Z7476 u111 111),(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124)⟩⟩,⟨⟨Z297,(R (R Z4431 u32 32) u96 96),Z297,Z297⟩,⟨(R u28 Z978 28),(R Z5506 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,(R (R Z6878 u44 44) u111 111),Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7637,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R (R (R Z4986 u32 32) u96 96) u115 115),Z436,Z436⟩,⟨(R u7 Z1146 7),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z7016,Z2071,Z2071⟩,⟨Z3388,(R Z7833 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z635,Z5215,Z635,Z635⟩,⟨Z1384,Z5753,Z1384,Z1384⟩,⟨Z2310,Z7259,Z2310,Z2310⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z885,(R (R Z5361 u100 100) u124 124),Z885,Z885⟩,⟨Z1724,Z6779,Z1724,Z1724⟩,⟨(R (R Z2769 u118 118) u125 125),Z7516,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4458 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,(R Z5582 u124 124),Z1023,Z1023⟩,⟨Z1931,Z6900,Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z7704,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5042 u115 115),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1205,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1205,Z1205⟩,⟨(R u121 Z2115 121),Z7062,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5243 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5786 u124 124),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2407,Z7298,Z2407,Z2407⟩,Z3665⟩⟩,⟨⟨⟨Z141,(R (R Z4138 u32 32) u96 96),Z141,Z141⟩,⟨Z909,(R Z5401 u124 124),Z909,Z909⟩,⟨Z1763,Z6813,Z1763,Z1763⟩,⟨Z2827,(R (R Z7561 u44 44) u111 111),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),(R Z4616 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1073,(R (R Z5600 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z6934,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7769,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5117 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1235,(R Z5689 u100 100),Z1235,Z1235⟩,⟨Z2177,(R Z7141 u44 44),Z2177,Z2177⟩,Z3498⟩,⟨⟨(R u7 Z714 7),(R Z5266 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5815,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7364,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),Z5297,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1597,(R Z5860 u124 124),Z1597,Z1597⟩,⟨Z2596,Z7428,Z2596,Z2596⟩⟩,⟨⟨Z269,(R Z4362 u124 124),Z269,Z269⟩,⟨Z954,(R (R Z5442 u32 32) u96 96),Z954,Z954⟩,⟨Z1822,Z6855,Z1822,Z1822⟩,⟨(R Z2874 u115 115),(R Z7609 u111 111),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u1 Z392 1),Z4929,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,(R (R Z5621 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2042,Z6987,Z2042,Z2042⟩,⟨Z3355,(R Z7799 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5188 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u94 Z1331 94),(R Z5736 u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2236 u111 111),(R Z7211 u44 44),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R Z5342 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z6727 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),Z7492,(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4438 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z987 28),(R (R Z5512 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z6886,Z1903,Z1903⟩,⟨(R u57 Z2947 57),(R Z7656 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R (R Z4990 u32 32) u96 96),Z459,Z459⟩,⟨(R u71 Z1161 71),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z7024 u111 111),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3413,(R (R Z7850 u44 44) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z646,Z5224,Z646,Z646⟩,⟨(R Z1388 u92 92),Z5760,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7264,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z890,(R Z5371 u124 124),Z890,Z890⟩,⟨Z1735,Z6794,Z1735,Z1735⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7533,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1044,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1044,Z1044⟩,⟨Z1954,Z6911,Z1954,Z1954⟩,⟨(R u57 Z3031 57),(R Z7708 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z491,(R (R Z5060 u32 32) u96 96),Z491,Z491⟩,⟨Z1212,(R Z5657 u100 100),Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z7073,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3452⟩,⟨⟨(R u94 Z681 94),(R Z5247 u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1464,(R Z5794 u124 124),Z1464,Z1464⟩,⟨Z2415,(R Z7303 u44 44),Z2415,Z2415⟩,Z3689⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4176,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z913,(R Z5415 u124 124),Z913,Z913⟩,⟨Z1768,Z6823,Z1768,Z1768⟩,⟨Z2838,Z7579,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),Z4712,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R (R Z5604 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7775,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z545,(R (R Z5121 u32 32) u96 96),Z545,Z545⟩,⟨(R u121 Z1265 121),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7154 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5821 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7371,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),(R Z5304 u115 115),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1602 u96 96),(R (R Z5868 u115 115) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2629,Z7453,Z2629,Z2629⟩⟩,⟨⟨Z288,(R Z4416 u124 124),Z288,Z288⟩,⟨(R Z968 u115 115),(R Z5471 u124 124),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6863,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2878,(R Z7615 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R (R Z5625 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2049,Z7003,Z2049,Z2049⟩,⟨Z3373,(R Z7804 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z611,Z5204,Z611,Z611⟩,⟨(R u28 Z1344 28),(R Z5744 u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2240 u111 111),(R Z7223 u44 44),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5346 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z6750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7504,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4446 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1002,(R (R Z5517 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1919,Z6890,Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5010 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1169 71),(R (R Z5642 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),(R Z7033 u44 44),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3424⟩,⟨⟨Z651,(R (R (R Z5235 u32 32) u96 96) u100 100),Z651,Z651⟩,⟨(R Z1392 u92 92),(R Z5769 u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7275 u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5381,Z897,Z897⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7546,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4506 u100 100) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1053,Z1053⟩,⟨(R Z1973 u118 118),Z6920,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3056 121),(R Z7715 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z517 u12 12),Z5070,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1224,(R (R Z5670 u100 100) u124 124),Z1224,Z1224⟩,⟨Z2131,(R Z7078 u44 44),Z2131,Z2131⟩,Z3470⟩,⟨⟨Z689,(R Z5255 u100 100),Z689,Z689⟩,⟨(R u94 Z1475 94),(R Z5800 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2426,(R Z7316 u44 44),Z2426,Z2426⟩,Z3707⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4248 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z917,Z5427,Z917,Z917⟩,⟨Z1782,Z6832,Z1782,Z1782⟩,⟨Z2848,Z7587,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R Z4724 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u54 Z1083 54),(R (R Z5608 u32 32) u96 96),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2010 71),Z6948,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,(R Z7779 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1276 121),(R (R Z5707 u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z7160 u111 111),Z2207,Z2207⟩,Z3521⟩,⟨⟨(R u71 Z736 71),Z5274,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,(R Z5835 u124 124),Z1566,Z1566⟩,⟨(R u57 Z2521 57),Z7383,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38224 ok38224)
