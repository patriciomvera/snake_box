import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33130 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 12080021544) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 16643981418) (lf 13356277897) (lf 13356277897)) (node (lf 107598678076771388835266596) (lf 6051198665889813790732) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000833945388945089052676) (lf 1138728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95669055742090) (lf 810742496966901804) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966989007) (lf 9150593984532266614870) (lf 14966989007) (lf 14966989007)) (node (lf 13503584177088205799470) (lf 7453250307880231714852) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 963869283418030132) (lf 12148170915) (lf 12148170915)) (node (lf 16577667287) (lf 1130514566271811592) (lf 16577667287) (lf 16577667287)) (lf 1007723)) (node (node (lf 711654513434574986) (lf 9150395794262824747036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11732696719070832476190) (lf 126450683035706) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101304989) (lf 1130507971215212582) (lf 15101304989) (lf 15101304989)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 15033172008) (lf 55528357437477) (lf 55528357437477)) (node (lf 972891882010476680) (lf 1035940071327088716) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15503777959) (lf 7969714092754625363980) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 1008905281906409524) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 131948912394330) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 8191327243009885143088) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309074) (lf 10201022488) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 1130512367516958732) (lf 66526963769429) (lf 66526963769429)) (lf 2007229)) (node (node (lf 6936696433977169445004) (lf 123155772080156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 117661435084876) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424395685918) (lf 1130511270421233712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 116555346772008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263322349706) (lf 963886874530332756) (lf 113263322349706) (lf 113263322349706)) (node (lf 59930565173291) (lf 7010510426915794632724) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 2214731785) (lf 15033524320) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1026915280154820652) (lf 4228259887) (lf 4228259887)) (node (lf 963886882651390098) (lf 1117018059967381604) (lf 963886882651390098) (lf 963886882651390098)) (lf 1728691)) (node (node (lf 117659959279762) (lf 7896161310237346398232) (lf 117659959279762) (lf 117659959279762)) (node (lf 8120623157) (lf 954863182601158710) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 1130493676758532122) (lf 123709622493337) (lf 123709622493337)) (lf 3252619)) (node (node (lf 14966595743) (lf 954848888949997596) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 14228111444) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 1130522267014070342) (lf 53332689952801) (lf 53332689952801)) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 10201686040) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670247) (lf 123152416636968) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1035944469642133588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 7010528444612839030810) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 1117009265149542484) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 12080332852) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 137999850315814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800663)) (node (node (lf 14563877001) (lf 8855464059666025971736) (lf 14563877001) (lf 14563877001)) (node (lf 94905178115550791936065562) (lf 15033172026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357895706) (lf 1130511269347491872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326223)) (node (node (lf 10625756950164750401552) (lf 9150593952646429409308) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687883331) (lf 125359358771296) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746396616225063072) (lf 5903651732698609958920) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 12214255656) (lf 3422904355) (lf 3422904355)) (node (lf 1777863) (lf 16644030584) (lf 1777863) (lf 1777863)) (node (lf 15369543845) (lf 7010429357724455305228) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 126450682626059) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 999913480378728646) (lf 1117010363385987158) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584194641) (lf 7674638258362913259556) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670547) (lf 1008889885857480728) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1008905279691817012) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 666609718516678668) (lf 135804653068487) (lf 135804653068487)) (lf 958525)) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 12819284142) (lf 123153758814266) (lf 12819284142) (lf 12819284142)) (node (lf 1008927826794610844) (lf 1130517866820010022) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244331))) (node (node (node (lf 873787397950750852) (lf 3391859) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 88255274378863047984037892) (lf 16107044904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 8486511192379956658252) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711999717) (lf 7969759128750899150860) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302667) (lf 100064886997046) (lf 1302667) (lf 1302667)) (node (lf 130304007577765) (lf 11543756844) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206673) (lf 136347898544218) (lf 15101206673) (lf 15101206673)) (lf 2023669)) (node (node (lf 12282175635) (lf 117657945423896) (lf 12282175635) (lf 12282175635)) (node (lf 34638307680295) (lf 125356540198966) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 1130488178797658132) (lf 123709622509781) (lf 123709622509781)) (lf 9445858999802391134396)) (node (node (lf 8117414155484147122316) (lf 131951865233436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 126457528238156) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340878) (lf 1130517867491098672) (lf 123160269340878) (lf 123160269340878)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1008923970718318632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 9150548947436481200212) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 7969849205141493235732) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436088337) (lf 16643981319) (lf 5436088337) (lf 5436088337)) (node (lf 385067) (lf 1080958476085968940) (lf 385067) (lf 385067)) (node (lf 46734814781461) (lf 126452293779558) (lf 46734814781461) (lf 46734814781461)) (lf 958549)) (node (node (lf 1677893641) (lf 9150539907251877609496) (lf 1677893641) (lf 1677893641)) (node (lf 3557105689) (lf 1008906378532306998) (lf 3557105689) (lf 3557105689)) (node (lf 16711950553) (lf 1130507970409906202) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 1564831) (lf 954848890023739420) (lf 1564831) (lf 1564831)) (node (lf 14295867589) (lf 126458199326806) (lf 14295867589) (lf 14295867589)) (node (lf 12986944728738600517712) (lf 1130525565817438282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162443))) (node (node (node (lf 1138699) (lf 1026904287253135384) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 1117018059967332392) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1080980466318524500) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 8191147086930162090010) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 126453166162010) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 12080463924) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 138002266234954) (lf 52232775721031) (lf 52232775721031)) (lf 16712130775)) (node (node (lf 1269787) (lf 918820090991149084) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 16107044922) (lf 4094124061) (lf 4094124061)) (node (lf 6510321755) (lf 1130525562998865952) (lf 6510321755) (lf 6510321755)) (lf 3440925)) (node (node (lf 88521223381137) (lf 8855473069064303984668) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504854511622) (lf 136354475212896) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 126450682773544) (lf 12013838499) (lf 12013838499)) (node (lf 14027366537) (lf 954875278302806092) (lf 14027366537) (lf 14027366537)) (node (lf 6913024039) (lf 7674512144379207122956) (lf 6913024039) (lf 6913024039))) (node (node (lf 7527046280383705464964) (lf 94567328596012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1116987273641410604) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 1035951066443415642) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17248952497) (lf 7453277330577507614758) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516071190661) (lf 1116976278524985368) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074901) (lf 1116991671688314932) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 1130488178260787212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020074998952721350716)) (node (node (lf 15944730714125) (lf 85769020981276) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 126450951569466) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 1130507971483648042) (lf 69825498701915) (lf 69825498701915)) (lf 3522861))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 1026932871938015272) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 1026932872340865100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040039) (lf 7674737324360576057356) (lf 2040039) (lf 2040039))) (node (node (lf 1695903) (lf 9328869434) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 9150503889449974857772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (lf 2023651)) (node (node (lf 14429905049) (lf 126454038577176) (lf 14429905049) (lf 14429905049)) (node (lf 12819292339) (lf 136351656640566) (lf 12819292339) (lf 12819292339)) (node (lf 15101272279) (lf 1130496974890811412) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902398014)) (node (node (lf 4228128799) (lf 918820091930968092) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 117661971955796) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 1130514569895690302) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162431))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100067236438178) (lf 117656200593448) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388872717) (lf 1117009263874228308) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 7969903248337021779988) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456909) (lf 954875280517398604) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1116987274044571692) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726246480931749908) (lf 1117024657037197418) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007253)) (node (node (lf 48930482233353) (lf 9150548914451132366872) (lf 48930482233353) (lf 48930482233353)) (node (lf 1405189058061565976) (lf 8412724203990356328502) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 9150593986187843240088) (lf 1130517866014703642) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3178765)) (node (node (lf 18144022470681) (lf 1035913683048022044) (lf 18144022470681) (lf 18144022470681)) (node (lf 14295801989) (lf 14362329174) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179297) (lf 5682227753418909384712) (lf 123710025179297) (lf 123710025179297)) (lf 3293515))) (node (node (node (lf 614411) (lf 10469212167) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1117019159478976552) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1080980467258097748) (lf 5302214727) (lf 5302214727)) (node (lf 7584178255) (lf 7969885237237047148570) (lf 7584178255) (lf 7584178255))) (node (node (lf 1728659) (lf 8456454151) (lf 1728659) (lf 1728659)) (node (lf 131953275027628) (lf 8412634130898297126964) (lf 131953275027628) (lf 131953275027628)) (node (lf 12617996333166656897094) (lf 1130491476527284232) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16577650871)) (node (node (lf 50029725442067) (lf 1026906483658653724) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685058221) (lf 112157300195386) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1130500274499485732) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 725166411895472272) (lf 11543085096) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14430101703) (lf 131956697071716) (lf 14430101703) (lf 14430101703)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 13690830888) (lf 15235080355) (lf 15235080355)) (node (lf 1777873) (lf 963882477557563468) (lf 1777873) (lf 1777873)) (node (lf 15504007367) (lf 6272586616372495335436) (lf 15504007367) (lf 15504007367))) (node (node (lf 647185) (lf 12080734260) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 117659287601196) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206735) (lf 1117018059967332442) (lf 15101206735) (lf 15101206735)) (node (lf 974947) (lf 8191147095726255112234) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 810731501850624024) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 100061598400566) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1130496974353940492) (lf 48934106603545) (lf 48934106603545)) (lf 2056381)) (node (node (lf 85837127663781805736230924) (lf 112160655638556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5570617411) (lf 136347495776314) (lf 5570617411) (lf 5570617411)) (node (lf 69825364451415) (lf 1130517867088445482) (lf 69825364451415) (lf 69825364451415)) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 112158642372648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 9150621000632472748108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355549855972) (lf 7969687075554907602964) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1140957193) (lf 13691347020) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 9150548925446248644652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 123153758896224) (lf 14295916739) (lf 14295916739)) (lf 2056403)) (node (node (lf 100066162573458) (lf 10201579544) (lf 100066162573458) (lf 100066162573458)) (node (lf 16577388711) (lf 8412634131997808754742) (lf 16577388711) (lf 16577388711)) (node (lf 14564384921) (lf 1130512368053829652) (lf 14564384921) (lf 14564384921)) (lf 141303889133792)) (node (node (lf 6375858207) (lf 918820093004709916) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 126458065109076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690051153) (lf 1130512371275055172) (lf 53332690051153) (lf 53332690051153)) (lf 3547567))) (node (node (node (lf 1122313) (lf 702645114081869848) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652258) (lf 131948912263208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 8855446078252865290324) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 7969714100451206758426) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940553) (lf 963886877818667092) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 98962086772788) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 137998105485324) (lf 121510599237781) (lf 121510599237781)) (lf 8121147495)) (node (node (lf 10268876937) (lf 9150593950447406153752) (lf 10268876937) (lf 10268876937)) (node (lf 34638576050203) (lf 13690830906) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130494776672829472) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 10625473221738958618640) (lf 8412724189696705167388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311429) (lf 868442) (lf 125907840311429) (lf 125907840311429)) (node (lf 8302034753247350751392) (lf 6493884492663606050824) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833))) (node (node (node (lf 1663115) (lf 1080949681804935196) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 8456585256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647239) (lf 1117010363385856086) (lf 647239) (lf 647239)) (node (lf 8523702375) (lf 7969849211738563002400) (lf 8523702375) (lf 8523702375))) (node (node (lf 15944596496403) (lf 126452293746699) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 8265096207105371308084) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1130500272620437512) (lf 122610110881991) (lf 122610110881991)) (lf 17249018073)) (node (node (lf 85231410240267290920763402) (lf 98966515908636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1117009263874179130) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820701) (lf 1130517866685792292) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 1008894837821472912) (lf 1035922479140667432) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1035945575865442498) (lf 131956831289446) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 59930162520101) (lf 7969786148149640167432) (lf 59930162520101) (lf 59930162520101)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 98962086723624) (lf 2886000675) (lf 2886000675)) (node (lf 14564335815) (lf 1032298) (lf 14564335815) (lf 14564335815)) (node (lf 13134604257418382180388) (lf 6124985642184786214924) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 81000834017446539126980612) (lf 112159514787880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94569476931722) (lf 8264952087519248678956) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 1035945569153761366) (lf 13893198023) (lf 13893198023)) (node (lf 13503584177087937364014) (lf 7969759141945038684196) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 99516071190675) (lf 9150287705672744402968) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 1008905279020679220) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1130517864806744072) (lf 122609976631495) (lf 122609976631495)) (lf 1007707)) (node (node (lf 86871888846986) (lf 100066027552796) (lf 86871888846986) (lf 86871888846986)) (node (lf 11732696719070564040734) (lf 7114276922) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 15301640232) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1080976068271882316) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 7453223273088327909388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 1026919680415924276) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 11543593004) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556881) (lf 136347495776346) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 7969903271426765963326) (lf 811059) (lf 811059))) (node (node (lf 7822230218758660702340) (lf 954846689523875864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319459988) (lf 117659958689846) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287332377) (lf 1130514566540247052) (lf 53332287332377) (lf 53332287332377)) (lf 1941725)) (node (node (lf 8117288054694580748428) (lf 125354795368476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 13690945612) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 1130512369932877872) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1080980466318344232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 8265105231896812109908) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 7969759133148945661972) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473609) (lf 15301959780) (lf 3288473609) (lf 3288473609)) (node (lf 401455) (lf 8855464070661142249516) (lf 401455) (lf 401455)) (node (lf 1744981) (lf 9150666049822886068324) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 954846689926742040) (lf 1253401) (lf 1253401)) (node (lf 3691323417) (lf 8265096208204882935862) (lf 3691323417) (lf 3691323417)) (node (lf 16711885013) (lf 1130494776270176282) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 1302683) (lf 8265096193911231774748) (lf 1302683) (lf 1302683)) (node (lf 117111747289283) (lf 14362034262) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332555800657) (lf 1130525565549002822) (lf 53332555800657) (lf 53332555800657)) (lf 3260743))) (node (node (node (lf 9740061028098481635332) (lf 918817896196046872) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 123153758814248) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 8855473099850629562452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 7453250302382673575962) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 1008923970718318603) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 138000118751274) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800631)) (node (node (lf 88520954912905) (lf 1026904286380720152) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 15301640250) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 1130512368859136032) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195163)) (node (node (lf 88521357631641) (lf 1008892086894460956) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027664488512300269574) (lf 126458870415456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859683) (lf 7010456377123196321800) (lf 1859683) (lf 1859683)) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 6644129827) (lf 475176) (lf 6644129827) (lf 6644129827)) (node (lf 14564253833) (lf 954875277229064268) (lf 14564253833) (lf 14564253833)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 9329000488) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 819749697295401004) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 117656200757334) (lf 1712209) (lf 1712209)) (node (lf 7584194609) (lf 7969786163542802956324) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136283283) (lf 1035911484024356888) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074931) (lf 1026919678201331764) (lf 4094074931) (lf 4094074931)) (node (lf 14967038151) (lf 1103463281961631756) (lf 14967038151) (lf 14967038151)) (lf 893021)) (node (node (lf 18143888236565) (lf 10469457948) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284126) (lf 125351439925306) (lf 12819284126) (lf 12819284126)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 16643981352) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 1008918473831350348) (lf 58829979607107) (lf 58829979607107)) (node (lf 1892581) (lf 7969786150348663422988) (lf 1892581) (lf 1892581))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 8412634126500250615852) (lf 103915728511117) (lf 103915728511117)) (node (lf 8855446076609906966672) (lf 8486529217773582450784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056437)) (node (node (lf 14429659283) (lf 10201284632) (lf 14429659283) (lf 14429659283)) (node (lf 65425170161703) (lf 126456051843126) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 1130491477332590612) (lf 14564384981) (lf 14564384981)) (lf 8523800671)) (node (node (lf 8117414157133615890572) (lf 136349911810076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 131955086458956) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926440472734) (lf 1130525564072607792) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360931) (lf 1026938369496236072) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921869) (lf 1008922871206723668) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 7969876226739257507860) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436219409) (lf 16644137080) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1116987273641803820) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 9150666050922397696102) (lf 48933972254741) (lf 48933972254741)) (lf 958517)) (node (node (lf 48929945329673) (lf 954846692342661144) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120606761) (lf 1026920777310224438) (lf 8120606761) (lf 8120606761)) (node (lf 15101272217) (lf 1130511268944838682) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 1826975) (lf 8855392004271011168284) (lf 1826975) (lf 1826975)) (node (lf 15369609413) (lf 14362165334) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738600517664) (lf 1130522267685158992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195211))) (node (node (node (lf 106507) (lf 83572212711448) (lf 106507) (lf 106507)) (node (lf 2751766537) (lf 125352782102568) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 1117009263874359380) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 7453340374375221149722) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 7114276871) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 138003608412254) (lf 52232641470535) (lf 52232641470535)) (lf 16712130743)) (node (node (lf 32437673631771) (lf 954848888546983964) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 16643981370) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1130494776941264932) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 123705863938201) (lf 1035913684658733084) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 15033417824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 7114014760) (lf 15235063971) (lf 15235063971)) (node (lf 1777861) (lf 8855392030659290234956) (lf 1777861) (lf 1777861)) (node (lf 7986798663) (lf 7969660049559096819724) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 11543863340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651620) (lf 94566456180780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298487312) (lf 123152416637018) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174948529) (lf 7969786164642314584102) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 94568200896536) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072917) (lf 98964503085108) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 1130491476795719692) (lf 1777753) (lf 1777753)) (lf 2105595)) (node (node (lf 18143888187405) (lf 1080949679992553500) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1080990361923141690) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 1130511270018580522) (lf 53332690034719) (lf 53332690034719)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 112157300195368) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 8855464088253328293964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974501) (lf 8191327223218675843084) (lf 1974501) (lf 1974501))) (node (node (lf 1695919) (lf 7114014727) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 9150539918246993887276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 1035951068054077536) (lf 5704933395) (lf 5704933395)) (lf 2023635)) (node (node (lf 12282224787) (lf 10201415704) (lf 12282224787) (lf 12282224787)) (node (lf 12282388647) (lf 12214845494) (lf 12282388647) (lf 12282388647)) (node (lf 136904298930391) (lf 1130500273425743892) (lf 136904298930391) (lf 136904298930391)) (lf 17249018097)) (node (node (lf 6375612447) (lf 8265060165114212745244) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 14227816532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122609909481630) (lf 1130517868430622782) (lf 122609909481630) (lf 122609909481630)) (lf 3277119))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 126455515504802) (lf 123151745499176) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114947084) (lf 116556688998484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 7969930269934786052116) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940557) (lf 112159514902604) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400518164) (lf 131949851967594) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007221)) (node (node (lf 5972959257) (lf 1008889885857890328) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 1026920777712959542) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189211) (lf 1130522264061280282) (lf 52233044189211) (lf 52233044189211)) (lf 3195149)) (node (node (lf 18143888220177) (lf 85769021243420) (lf 18143888220177) (lf 18143888220177)) (node (lf 15369543813) (lf 15033172058) (lf 15369543813) (lf 15369543813)) (node (lf 123710025113761) (lf 5903588682303826657288) (lf 123710025113761) (lf 123710025113761)) (lf 3342667))) (node (node (node (lf 1155211) (lf 10470121500) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 126452293746728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 8523751527) (lf 7969903251635556663322) (lf 8523751527) (lf 8523751527))) (node (node (lf 12013756563) (lf 9329164378) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 8855355988668131672116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856315822162) (lf 1130493675550572552) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2039929)) (node (node (lf 50031738724379) (lf 1116978477548240924) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 1117004865827602490) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1130507971080994852) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 918828887084204072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15503843527) (lf 136354743648356) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 7969741112153366380552) (lf 15504007331) (lf 15504007331)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 14227767336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335753) (lf 8855401037858544992332) (lf 14564335753) (lf 14564335753)) (node (lf 15504007335) (lf 7010456379322219577356) (lf 15504007335) (lf 15504007335))) (node (node (lf 385055) (lf 954862086377865268) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 11543461932) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 126450951569498) (lf 15101206733) (lf 15101206733)) (node (lf 974931) (lf 7969903260431649685546) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 810731502924365848) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574692) (lf 100062672142390) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769431) (lf 1130500272888872972) (lf 66526963769431) (lf 66526963769431)) (lf 2105581)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 8456585274) (lf 6644359235) (lf 6644359235)) (node (lf 69825364451407) (lf 1130522265135022122) (lf 69825364451407) (lf 69825364451407)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 963886874261880872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 927853687049044106) (lf 1080976068272013388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742795) (lf 6051252713483388846100) (lf 7315742795) (lf 7315742795))) (node (node (lf 2214731789) (lf 14228217940) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1035922479141044268) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 9150666047623862812768) (lf 14295916691) (lf 14295916691)) (lf 2056371)) (node (node (lf 117658348617874) (lf 918817893981454360) (lf 117658348617874) (lf 117658348617874)) (node (lf 1107989974220161190) (lf 8486421108292781178934) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043033) (lf 1130517865612050452) (lf 136903762043033) (lf 136903762043033)) (lf 3187075)) (node (node (lf 10805829787) (lf 8855355975473992138780) (lf 10805829787) (lf 10805829787)) (node (lf 11953940561512599404548) (lf 14227947604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690051105) (lf 1130525565414785092) (lf 53332690051105) (lf 53332690051105)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 810731505138958360) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 136347495645224) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 6272631660065350516762) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 116557561413716) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 112162266251316) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 137999045009434) (lf 121510330671253) (lf 121510330671253)) (lf 8121147479)) (node (node (lf 14563877013) (lf 1008889887871205400) (lf 14563877013) (lf 14563877013)) (node (lf 32439015923739) (lf 14227767354) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1130496975696117792) (lf 50033349713947) (lf 50033349713947)) (lf 3244303)) (node (node (lf 87046200935750735069642768) (lf 8486511165991677591580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 16107044954) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191840) (lf 5682263782215928414216) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601))) (node (node (node (lf 1155085) (lf 85771236130844) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 131949851967528) (lf 96218878664867) (lf 96218878664867)) (node (lf 778319) (lf 117656200626262) (lf 778319) (lf 778319)) (node (lf 7181492271) (lf 8191327234213792120864) (lf 7181492271) (lf 7181492271))) (node (node (lf 29139004497941) (lf 131950724382826) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 8855392017465150701620) (lf 3959857203) (lf 3959857203)) (node (lf 14967054551) (lf 1130507969201946632) (lf 14967054551) (lf 14967054551)) (lf 1153058410315284696)) (node (node (lf 85232590831888008332066826) (lf 810733700873879580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 117656200593466) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 1130525563267301412) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 1008894837687255184) (lf 94565113888808) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027382981) (lf 136354877866086) (lf 14027382981) (lf 14027382981)) (node (lf 13134604257418382426180) (lf 7969849198544423469064) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1008905279020367912) (lf 3422871587) (lf 3422871587)) (node (lf 1712327) (lf 136355548954736) (lf 1712327) (lf 1712327)) (node (lf 15369789637) (lf 6272559594774731063308) (lf 15369789637) (lf 15369789637))) (node (node (lf 81000834017453136398098442) (lf 116557561364520) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95668988559498) (lf 100067101294636) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 9150621006130030886998) (lf 14966972619) (lf 14966972619)) (node (lf 13503584173789402480686) (lf 7231916400593078714404) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 117108257235091) (lf 10200875032) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 98963160776756) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 1130522262853320712) (lf 14967038163) (lf 14967038163)) (lf 1007675)) (node (node (lf 85772310036618) (lf 7527091322972686172188) (lf 85772310036618) (lf 85772310036618)) (node (lf 96114251522628260181950494) (lf 131948912263226) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1130512369261789222) (lf 14832803997) (lf 14832803997)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 15435874344) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 1117004865827717196) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108012517094375590) (lf 7969732107153134878732) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 12214951990) (lf 1433745) (lf 1433745)) (node (lf 103915728511141) (lf 131952938975276) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178579089) (lf 8456585306) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 8191327255104513048646) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 112160387203096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 12214550582) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1130517865075179532) (lf 66526426865689) (lf 66526426865689)) (lf 1941693)) (node (node (lf 8117414157133615939732) (lf 126454307012636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 123158993305676) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1130514568956166192) (lf 123710025162959) (lf 123710025162959)) (lf 3178809))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1117009263874179112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 8412679184486756958292) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181459531) (lf 7969786154746709934100) (lf 7181459531) (lf 7181459531))) (node (node (lf 5435957257) (lf 1138794) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 1080990361923174502) (lf 48933972369477) (lf 48933972369477)) (lf 991349)) (node (node (lf 18143619751945) (lf 8265096191712208519192) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120623145) (lf 8855392018564662329398) (lf 8120623145) (lf 8120623145)) (node (lf 14564368537) (lf 1130496975293464602) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 12819095707) (lf 8412670146501176623132) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 123159664394326) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800609) (lf 1130517869235929162) (lf 53332555800609) (lf 53332555800609)) (lf 3293511))) (node (node (node (lf 9740061028098951421958) (lf 954846693215076376) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 2751782921) (lf 125351439925288) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898083468) (lf 9150621005030519259220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 7969759136447480545306) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220755) (lf 1008923973604081750) (lf 1220755) (lf 1220755)) (node (lf 91882494582086001678942224) (lf 125356405981236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834291348) (lf 138000521404464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986798679)) (node (node (lf 119307817394325) (lf 83571340296216) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094124085) (lf 15435874362) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 1130514567882424352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277083)) (node (node (lf 123705863954589) (lf 9150611967044938924060) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 15033253984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 6125057697579801018376) (lf 6913040483) (lf 6913040483)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 117653516009512) (lf 11208532131) (lf 11208532131)) (node (lf 1630345) (lf 8265096220299510841420) (lf 1630345) (lf 1630345)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 810742500255236140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 11543199788) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 9150666042126304673878) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 8191147092427720228900) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516339658901) (lf 83569997578264) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187621) (lf 8855464075059188760628) (lf 3557187621) (lf 3557187621)) (node (lf 16577716439) (lf 666609718919331852) (lf 16577716439) (lf 16577716439)) (lf 892989)) (node (node (lf 18143888236557) (lf 954848888547131420) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819218590) (lf 1117018059967332410) (lf 12819218590) (lf 12819218590)) (node (lf 53332690034775) (lf 1130525563401519142) (lf 53332690034775) (lf 53332690034775)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 1032232) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712081639) (lf 7453340366678639755276) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695883) (lf 1026920779927552054) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 918828889097732140) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 8855464099248444571744) (lf 1728595) (lf 1728595)) (lf 2007267)) (node (node (lf 12282224793) (lf 123155503644696) (lf 12282224793) (lf 12282224793)) (node (lf 11437512784544503578662) (lf 12214681654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043093) (lf 1130493676355878932) (lf 136903762043093) (lf 136903762043093)) (lf 8523800639)) (node (node (lf 1302559) (lf 10470015004) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 136353133035596) (lf 15235342531) (lf 15235342531)) (node (lf 123160269340830) (lf 1130511271360757822) (lf 123160269340830) (lf 123160269340830)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1080981565829988392) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1026937269984641108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7969885233938512265236) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 1032203) (lf 9731940489) (lf 9731940489)) (node (lf 385063) (lf 9150666019036560490540) (lf 385063) (lf 385063)) (node (lf 102762974726248130400632900) (lf 1080990362862747750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2040053)) (node (node (lf 5972893717) (lf 963853889181499416) (lf 5972893717) (lf 5972893717)) (node (lf 8120606745) (lf 1035927976699183158) (lf 8120606745) (lf 8120606745)) (node (lf 136904298930329) (lf 1130512368456482842) (lf 136904298930329) (lf 136904298930329)) (lf 3293449)) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 13758931077) (lf 131955757547606) (lf 13758931077) (lf 13758931077)) (node (lf 12986944727638820388896) (lf 1130525566220091472) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244363))) (node (node (node (lf 221195) (lf 810733704162213916) (lf 221195) (lf 221195)) (node (lf 3288670217) (lf 126450951569448) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 116556689129556) (lf 6376005711) (lf 6376005711)) (node (lf 7584178279) (lf 7969849208440028119066) (lf 7584178279) (lf 7584178279))) (node (node (lf 1269907) (lf 9329000538) (lf 1269907) (lf 1269907)) (node (lf 132503030833297) (lf 136351522422836) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907527) (lf 1130480481410842632) (lf 65427317907527) (lf 65427317907527)) (lf 16577781975)) (node (node (lf 50029859676187) (lf 85767947091996) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 1032250) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1130496975964553252) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 123705863938193) (lf 85770363551772) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430036163) (lf 126459138850916) (lf 14430036163) (lf 14430036163)) (node (lf 15369789635) (lf 6272640657369000624136) (lf 15369789635) (lf 15369789635)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 136347495383080) (lf 11476983971) (lf 11476983971)) (node (lf 14564237449) (lf 9150539935839179931724) (lf 14564237449) (lf 14564237449)) (node (lf 7986798631) (lf 8191020978444014092300) (lf 7986798631) (lf 7986798631))) (node (node (lf 253969) (lf 94567328989228) (lf 253969) (lf 253969)) (node (lf 90673421238059478307602444) (lf 112161729380396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078771728) (lf 1117015860944044122) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011597390000) (lf 7969849215037097885734) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136316053) (lf 810731499703140376) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 12214288438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1130493675819008012) (lf 53332287348821) (lf 53332287348821)) (lf 2056429)) (node (node (lf 85837127663781805736280084) (lf 1116978477548388380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 126452293746746) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 1130512369530224682) (lf 69825498701911) (lf 69825498701911)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 1080976068271767592) (lf 125906229436549) (lf 125906229436549)) (node (lf 113813212455107) (lf 9150611993433217990732) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040037) (lf 6051225691885624573972) (lf 2040037) (lf 2040037))) (node (node (lf 927837191354318986) (lf 9329000506) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8707709976289488486540) (lf 954857687458938924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1080987063388291168) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 14429905043) (lf 131951596797976) (lf 14429905043) (lf 14429905043)) (node (lf 12819292327) (lf 918834385582129206) (lf 12819292327) (lf 12819292327)) (node (lf 123709622509721) (lf 1130507970007253012) (lf 123709622509721) (lf 123709622509721)) (lf 17249018081)) (node (node (lf 4228112411) (lf 8412634117704157593628) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130522266477199422) (lf 1843297) (lf 1843297)) (lf 3309887))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 126456052375714) (lf 126450683035688) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939107644646129676) (lf 8412724220483030745172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 6051252716781923729434) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715081) (lf 112159515033676) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 12080070708) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 136347898544234) (lf 119311307530389) (lf 119311307530389)) (lf 2023543)) (node (node (lf 5972893705) (lf 83569997987864) (lf 5972893705) (lf 5972893705)) (node (lf 33539064422427) (lf 8855464076158700388406) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 1130525562596212762) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 53328528777241) (lf 1116978477548650524) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 15301640282) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 6051162634893771505672) (lf 123709622460577) (lf 123709622460577)) (lf 3375437))) (node (node (node (lf 1269899) (lf 954848892238331932) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 131948912394280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 1035945568885227606) (lf 647243) (lf 647243)) (node (lf 8523751503) (lf 8191327230915257237530) (lf 8523751503) (lf 8523751503))) (node (node (lf 14161240211) (lf 123154631311456) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027600) (lf 7896161325630509187124) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441748167) (lf 1130494775062216712) (lf 119311441748167) (lf 119311441748167)) (lf 8121147481)) (node (node (lf 50029859659795) (lf 94568469331996) (lf 50029859659795) (lf 50029859659795)) (node (lf 12684992669) (lf 112158642372666) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1130512369127571492) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 1008894837821505688) (lf 94564040146984) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15503909063) (lf 15301853284) (lf 15503909063) (lf 15503909063)) (node (lf 1035953273856082082) (lf 6494019600652427411464) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 14362001448) (lf 1351717) (lf 1351717)) (node (lf 1712265) (lf 9150548943038434689100) (lf 1712265) (lf 1712265)) (node (lf 16577781959) (lf 7969687071156861091852) (lf 16577781959) (lf 16577781959))) (node (node (lf 647199) (lf 963869285632622644) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 123156845821996) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948557) (lf 1080990361923141722) (lf 16174948557) (lf 16174948557)) (node (lf 1007715) (lf 8191210149419573297200) (lf 1007715) (lf 1007715))) (node (node (lf 6641530511650192507012) (lf 9150395792063801491480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574676) (lf 100064014319670) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348761) (lf 1130507969470382092) (lf 53332287348761) (lf 53332287348761)) (lf 2105565)) (node (node (lf 88521223348365) (lf 117658213859356) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570650179) (lf 131949851967546) (lf 5570650179) (lf 5570650179)) (node (lf 69825364451359) (lf 1130525563669954602) (lf 69825364451359) (lf 69825364451359)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 1008922871206674472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263389532298) (lf 1117004865827848268) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742763) (lf 7969714097152671875092) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288473613) (lf 14362435670) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1116987273641672748) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1117015861346893920) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 117659959230610) (lf 9150503878454858579992) (lf 117659959230610) (lf 117659959230610)) (node (lf 3691421737) (lf 918834386655871030) (lf 3691421737) (lf 3691421737)) (node (lf 15101272277) (lf 1130525562193559572) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 1319071) (lf 9150503880653881835548) (lf 1319071) (lf 1319071)) (node (lf 13758931139) (lf 131955623329876) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 1130514570432561222) (lf 53332690018385) (lf 53332690018385)) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 10200743943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 8456454184) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 1008922873220038740) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 6493992588950267789338) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 1008922874092453972) (lf 14027071633) (lf 14027071633)) (node (lf 855780697969082534) (lf 116560312827956) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 9003002018649834406084) (lf 137999447662624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147447)) (node (node (lf 10805780617) (lf 8486529178191163850776) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665770) (lf 14362001466) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1130500274231050272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260687)) (node (node (lf 10625756950164884652048) (lf 1008892085552283676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 16643981402) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005126304) (lf 5903624711100845686792) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244369))) (node (node (node (lf 42334217805837) (lf 94567328481320) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 136347898544168) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 8412724221582542372950) (lf 14027448523) (lf 14027448523)) (node (lf 8523702351) (lf 6494001601647080685604) (lf 8523702351) (lf 8523702351))) (node (node (lf 46731190542357) (lf 9329164394) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 9150539922645040398388) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1130511267736879112) (lf 135804250415303) (lf 135804250415303)) (lf 2056315)) (node (node (lf 85232590957989897477251082) (lf 8264952078723155656732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705567) (lf 123151745499194) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 1130496976098770982) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 1335331) (lf 1080958476085461032) (lf 1335331) (lf 1335331)) (node (lf 14564253893) (lf 15436071014) (lf 14564253893) (lf 14564253893)) (node (lf 13134604257418382426148) (lf 5682263784414951669772) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277151))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 100059450884136) (lf 6644097059) (lf 6644097059)) (node (lf 14027382921) (lf 16107159664) (lf 14027382921) (lf 14027382921)) (node (lf 15369789605) (lf 6493920523659648335884) (lf 15369789605) (lf 15369789605))) (node (node (lf 95118293082253) (lf 125353654517800) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1035945570495938646) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7453277329477995986980) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 963853888912687128) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 8412724202890844700724) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 1130525561388253192) (lf 14430134471) (lf 14430134471)) (lf 1007677)) (node (node (lf 86871821664394) (lf 819740900128636956) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015575691422) (lf 8456454202) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 1130514568285077542) (lf 14832738461) (lf 14832738461)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 868392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 112158642487372) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128805) (lf 7453250294686092181516) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079633) (lf 131949851967578) (lf 16175079633) (lf 16175079633)) (node (lf 111830139851395718072385586) (lf 8191327257303536304202) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309060) (lf 116558433779736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309031) (lf 123157516910646) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 1130525561656688652) (lf 66526963769369) (lf 66526963769369)) (lf 1810621)) (node (node (lf 8117414157133615939724) (lf 10469851164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 125358016593996) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 936845487368699952) (lf 123710025162911) (lf 123710025162911)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 116556688949288) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140427) (lf 8855401042256591503444) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181459499) (lf 7453340371076686266388) (lf 7181459499) (lf 7181459499))) (node (node (lf 3288604689) (lf 16107266160) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 8855473077860397006892) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 1117019159479009382) (lf 48933972369429) (lf 48933972369429)) (lf 958565)) (node (node (lf 2214797333) (lf 954846691000483864) (lf 2214797333) (lf 2214797333)) (node (lf 8120623129) (lf 954863185017077814) (lf 8120623129) (lf 8120623129)) (node (lf 136903762026649) (lf 1130500273828397082) (lf 136903762026649) (lf 136903762026649)) (lf 3514795)) (node (node (lf 14966579355) (lf 8486457122796149047324) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 125358687682646) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 1130522267282505802) (lf 53332287299617) (lf 53332287299617)) (lf 3342663))) (node (node (node (lf 83572548509828) (lf 1008889888743620632) (lf 83572548509828) (lf 83572548509828)) (node (lf 3288670245) (lf 1080989262411497512) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1035944470984310868) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 7969786158045244817434) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 1117010364661170262) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 126455917625396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 138001460928574) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 972865490711117960) (lf 10469310492) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124077) (lf 868410) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1130517866417356832) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 123705863954585) (lf 1035913683316555804) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736550504384708614) (lf 131956428636256) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181475939) (lf 6272631650169745866760) (lf 7181475939) (lf 7181475939)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 6040272936) (lf 11476967587) (lf 11476967587)) (node (lf 1712325) (lf 8412670172889455689804) (lf 1712325) (lf 1712325)) (node (lf 6913024071) (lf 7453151215494289850380) (lf 6913024071) (lf 6913024071))) (node (node (lf 7526974222789667537028) (lf 819749699509993516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 94564040261676) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1117010363788755030) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177905) (lf 6494019617145101828134) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525703317) (lf 1080947480969150488) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187605) (lf 1080962874132480052) (lf 3557187605) (lf 3557187605)) (node (lf 16577650887) (lf 1130484879725854732) (lf 16577650887) (lf 16577650887)) (lf 761917)) (node (node (lf 51129505521691) (lf 85767947239452) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015575691422) (lf 125352782102586) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034767) (lf 1130500274902138922) (lf 53332690034767) (lf 53332690034767)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 954875276826345512) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 1008918475173527628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974503) (lf 7969849200743446724620) (lf 1974503) (lf 1974503))) (node (node (lf 1433759) (lf 1138746) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 8855355984270085161004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1026943868799320160) (lf 5839167571) (lf 5839167571)) (lf 2056439)) (node (node (lf 14429708441) (lf 125354526933016) (lf 14429708441) (lf 14429708441)) (node (lf 105015642841255) (lf 131953610063926) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441764505) (lf 1130494775867523092) (lf 119311441764505) (lf 119311441764505)) (lf 8523604031)) (node (node (lf 2214846491) (lf 7822338307344378200092) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 13691240524) (lf 14161633475) (lf 14161633475)) (node (lf 123160269275294) (lf 1130512370872401982) (lf 123160269275294) (lf 123160269275294)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 1117010363385823272) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1080980466318393428) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 7674755343157132083220) (lf 7584194667) (lf 7584194667))) (node (node (lf 10805715085) (lf 1138814) (lf 10805715085) (lf 10805715085)) (node (lf 516143) (lf 1080958477025542188) (lf 516143) (lf 516143)) (node (lf 102762974726248130400632852) (lf 1117019159881777254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007269)) (node (node (lf 2214797321) (lf 8265105198911463276568) (lf 2214797321) (lf 2214797321)) (node (lf 8120508441) (lf 100062672404534) (lf 8120508441) (lf 8120508441)) (node (lf 16711884953) (lf 1130514567479771162) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 1318945) (lf 954848891365916700) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 136353804124246) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345)) (lf 3260747))) (node (node (node (lf 352267) (lf 819740903416971292) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1080990361923141672) (lf 1400875) (lf 1400875)) (node (lf 663631) (lf 9150666041026793046100) (lf 663631) (lf 663631)) (node (lf 8523751531) (lf 8191210137324945391642) (lf 8523751531) (lf 8523751531))) (node (node (lf 1466515) (lf 131950724382810) (lf 1466515) (lf 1466515)) (node (lf 97318457409680) (lf 12080627764) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 1130488177992351752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 32437539397651) (lf 1008892084880736284) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094009373) (lf 1035940071326974010) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 792723702625468452) (lf 6241869853) (lf 6241869853)) (lf 3178785)) (node (node (lf 123705863905425) (lf 1080949680932519964) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777987) (lf 15301689444) (lf 15503777987) (lf 15503777987)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8456192040) (lf 12013854883) (lf 12013854883)) (node (lf 1613961) (lf 954875279644983372) (lf 1613961) (lf 1613961)) (node (lf 6912794663) (lf 6051225687487578062860) (lf 6912794663) (lf 6912794663))) (node (node (lf 385041) (lf 98965375107124) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 123153758814298) (lf 14027448525) (lf 14027448525)) (node (lf 1007735) (lf 7969786166841337839658) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 98966247473176) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 918834384642457654) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 1130494775330652172) (lf 66526426882133) (lf 66526426882133)) (lf 2056413)) (node (node (lf 85837127663780156267462668) (lf 85770363158556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 131948912394298) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 1130514568553513002) (lf 53332690001951) (lf 53332690001951)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049378) (lf 1117004865827602472) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113263389532354) (lf 1035940071595622476) (lf 113263389532354) (lf 113263389532354)) (node (lf 2040049) (lf 7010456383720266088468) (lf 2040049) (lf 2040049))) (node (node (lf 1187857) (lf 9329164346) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 963864884297777196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1117015860944126048) (lf 14430150867) (lf 14430150867)) (lf 2056419)) (node (node (lf 14429905055) (lf 136349643374616) (lf 14429905055) (lf 14429905055)) (node (lf 16577454263) (lf 8265060179407863906358) (lf 16577454263) (lf 16577454263)) (node (lf 16711885015) (lf 1130511268542185492) (lf 16711885015) (lf 16711885015)) (lf 17248952545)) (node (node (lf 6375596059) (lf 8486421093999130017820) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 125358553464916) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051161) (lf 1130525565012131902) (lf 53332690051161) (lf 53332690051161)) (lf 3350935))) (node (node (node (lf 581639) (lf 1138695) (lf 581639) (lf 581639)) (node (lf 126456052433063) (lf 7114276904) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082885) (lf 8486511196778003169364) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 7010483408616565243930) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456905) (lf 1080976070084001868) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 954862082686664756) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1117024657439916144) (lf 117112149942421) (lf 117112149942421)) (lf 8523817079)) (node (node (lf 10805780629) (lf 83571340165144) (lf 10805780629) (lf 10805780629)) (node (lf 34638576115739) (lf 1035927976967716918) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 1130493677161185312) (lf 52232909905947) (lf 52232909905947)) (lf 3162383)) (node (node (lf 53328528777233) (lf 85770363420700) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 15435874394) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191888) (lf 6272523563778688778248) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457357))) (node (node (node (lf 1400971) (lf 85771235967004) (lf 1400971) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 136347495776296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 117654858448982) (lf 6375989319) (lf 6375989319)) (node (lf 8523751471) (lf 6493992592248802672672) (lf 8523751471) (lf 8523751471))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 131953275011216) (lf 954862083089530932) (lf 131953275011216) (lf 131953275011216)) (node (lf 14564384979) (lf 1130496974085505032) (lf 14564384979) (lf 14564384979)) (lf 1693419988264583256)) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 116555346772026) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1130514568150859812) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 1008894837821505680) (lf 1008900880973791272) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023044291) (lf 15435907174) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 7453277314084833198088) (lf 1876069) (lf 1876069)) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 737320) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777801) (lf 1008918473160212556) (lf 1777801) (lf 1777801)) (node (lf 16577781927) (lf 6051252709085342334988) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723245044590002182) (lf 98965375369268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 125355869110316) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432081) (lf 126452293746778) (lf 14027432081) (lf 14027432081)) (node (lf 1007699) (lf 8191264192615101841456) (lf 1007699) (lf 1007699))) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098977826827436180) (lf 112162400469046) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 1130511268005314572) (lf 66526426882073) (lf 66526426882073)) (lf 2105533)) (node (node (lf 103914654638221) (lf 10469720092) (lf 103914654638221) (lf 103914654638221)) (node (lf 6644392003) (lf 116561923440716) (lf 6644392003) (lf 6644392003)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 112163810721930) (lf 9150666036628746534988) (lf 112163810721930) (lf 112163810721930)) (node (lf 59930565173323) (lf 7969732111551181389844) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 5435957261) (lf 1138778) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1080989262411546724) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 117659959279768) (lf 918817895323631640) (lf 117659959279768) (lf 117659959279768)) (node (lf 3691421721) (lf 918834387998048310) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 1130491477735243802) (lf 136904298930389) (lf 136904298930389)) (lf 3227907)) (node (node (lf 12819112095) (lf 918820094346887196) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 136353669906516) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 1130517868967493702) (lf 53332690018337) (lf 53332690018337)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 10200743947) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 1026943867054456872) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 9150611997831264501844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 7969732114849716273178) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 1080980468130512980) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 137999716098084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800679)) (node (node (lf 14563942553) (lf 1026904285038542872) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 737338) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1130507970812559392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 10625756950164884619280) (lf 8855446047466539712540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 1032282) (lf 1630279) (lf 1630279)) (node (lf 9445746397715736690848) (lf 7969660047360073564168) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342673))) (node (node (node (lf 80999653353768227677749252) (lf 98965375057960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 98967589650476) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 8855446079352376918102) (lf 14027448519) (lf 14027448519)) (node (lf 13503521123394619293742) (lf 7969741127546529169444) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 46732801155093) (lf 702645108646051864) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 14564384967) (lf 1130512367248523272) (lf 14564384967) (lf 14564384967)) (lf 1040507)) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 125351037190202) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 1130500274633703462) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 2617548835) (lf 94566456066088) (lf 2617548835) (lf 2617548835)) (node (lf 1630405) (lf 16107044970) (lf 1630405) (lf 1630405)) (node (lf 13134604253569890156580) (lf 5903624713299868942348) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p33130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d861018f60a00f01dc16c828503fa3d82802c43d1fde110c0168080a007080c30b8248a003015479682470c2e36527ffc8310ef93ff6148828d1ad93fee3b88ff990621d2a7f3c05504c63f9a7fbc6491b0d3fd623a84791b0e3bcc6c24ff38196027a3d3c8510f4d3fc606e85d58baa07e27f7c0791de610f469084591b7d3fb65fb8f7f0ce6300a7f5c18902f53fa61448d149fcf00bc02e4fe59b0e185c6de47958f2a020a7f1cca7173a09c40bb8f279e4e0b927f0cd891e72345a7efcd431a9e185c7798d4c9d7b1a9c3888ebd104d3f763ab8785013e05dc13c4fd99fb21cc27edc6c51e163f663888ebd109d3f5e6df8fcb1b993f566908fcb1a4d3cee2fe880b8d4e3cec4054fd3808e02323a0c0711fa601540e48fcb1b3a06dc04f875b0e820e243be8325048d3f4e06580c31b32101c67b4fd1907e1e1a7bdcf7b0ef93f3e2028d889f9b01547d14fcb890e3e3a7e4c66f193d3bb66c38d011f46030c7764fc7835e063404f80811f8b1d5c41e87509f8701cc01f808c9f832e543378b9093d332745c9817313d13efe38c8717007e01040d44fbd9b323eee3468f7e8e7700b47b9806104861d24008873b0f7a0f9279cc47d1e713ee623a84791b791d0e7dc8fa30f023dcc3a18d010f8a3e827dccd431b0e19241cb8b9119360f940bb87458f8e027c3a287609ee71de43c0873b0e861d243e28f729f6f1d047dac75b013d3dbe7b782c31ee235146ca8d9919ee11e43468c9d172605dc7d9c09f0eae1d6c39d87410e921f047b9cf7300c13ec604f8faf87ca1d6c7d6c8310f813eae3c087ff0f893ea602a80571b09331603782c31f5211bc3468cc5193a2e4c13882e50f261cec3ab8779013e3e8c0bb8d429f5336246df8fa308f21e043a187c507ca0fa41cb84e71b8a3e9e24285b29f4b07f41424fa38406090a7d0c39707c93e7e2408f8d00aa3ce46d28f9d8b663e3c2738da31f37185c1cb83ea9f3310146d14f3980e63ce27cbc61707c93e5601182849f2701541208f2d03fa363c16c82849f23066c6ae4f8f8a1616ca7c6c47508f23e2e6d28ef31b452b3e32483970ab210ca563cac7159219e45674f899de6370a7c3cd4d1de6353a7bbc0cb08de3dda173c2e7013d3de67bc846f1a051e563a9883f0f293e160df838c9f0701040334f8180f211f405a4f7f980e2ffc33c8bf89efb289c516866f14513dee418875a9ef30b0c7b78d031eef027c34682e78ebe0b9c3ccc7430f313dd61368cee9ee7001c1f24f7180da01bc6a24f6f8196030c6814f6d80e606747904f6b80ba3c8e04f8f230e911d9640f87649ed30cd41c74f67866a0e224fcc9fb13fe19e44fc41c5838a0e327b2c2d907193d8e288813a9ec30afc02a809f0eb61d041c4877d064a090279ecf3d0ef1066e0cd81829ebf05740334f5d907a1de27adcf491ead3d6616a81c907193d5e38c8715056a0ae403b82d91ea53c6e0518f1a9eab0ae47a9c20f05093d4641e87bc9e9f11ac02b81b7013e1d5c3ad873b0e821f643e0848f0b1a0f8a7a6c83f0eb13d2e0df8f4985aa0e3279bcf370ebd3d1e0ec8f45813e3d0e791876e9e830b6c1c6418380ea060a79fc0e502713cf641e87489e772144413423d80ee08f279cc45908793b7e03c8ede9e6f090479ac7430f013cce0c3802508823cc6059838c902f211440b4f2f8f02027c3a1875e847b0b641404237846e006411e4f2b80ea3caa796c20304813cae07681869e530b8c793c09f1e4b1e4c791c83d0ead3c86022808c9e3f08341284f1d841a094a78dc0a507193c6603a81868717121c2d94389871602bc1c44f178da20f242c184dc9e2b1b4429686fa9e27085c10c86c29e23150c37d47478e8e20ea787c57503aa172a786c17303293c2e36b8ee08f3721143cd4f0986e60434783c6d305fe0c72782c1cd071a02cc2d84f03842200a2780c6e30e6107a60f4810f03493bfe36884b70a5e161408784de9dc31bfc398479d8e223b843ce4efd8d9a1bea415c82b0d4d1da63b487e590721f9277dc31d009608e277cc7f9100e1eb23f9c8510fe53bde06d82ee8fdb21443f6483790721e72401c023004a17d213fc2d704fd0a7e2e488371072200a13ec20f053e09f277ac0d700cd10e61d484389de701e424183a908813bc60ab8eef81ca0472776c2e50ef220f43c94eeb8146029c2d747b1907a1ec230ec0a7016207ca30cc6190c3a1b0a774c0ad00513b9e32b8ee58d8e180c771c711101e3b8641c88468423084410986c29dbf12142204edd81aa06f40ae81f09db703ac2604ed98afe118276bc4811dab07042d54317804a0e941d38125062e1b0a769c1571da3039408f41fb8afe11920fac1fb014607d2767c7bd1d9b20f43ec4ecb820608ac014443980f2120c21c4ec98e261c5c2f045ad9a021564683445780f20e8c22b45a98b5a02c42d44ec78382174c762c4810b5d115e22b847d08713b0e11a822d00513b062b68703084e194c75fc55d0e221fcc75ec85110813aee41a880d908a203275cc7110f1e2094424459b8afe1ca22b2c7030b3611d42b24eb78ad2157a63fc499095202d2623cc4718b2145c63f4c478a3614846234eb593520da45b44eb386de2a92758c4b9097600a2757c21505ae0962756c5690e06163425a855c9d573aac1a28b230a362c9a755ca1d0a362882754c6c50ded) (ReplayFast.packedGroup 6 0x41cc68e4ce1a11e06f40d6859f0b7e17046708d952133366c2018d9899c33db405787190e2e0a6c7fd81a713ae07540c6907b1a2917a638c87171b02361c6be872f0ab20a6c0d38d17031a275a2ddc47b211e06b4029806d013e1d6c41887c1031e42543ae881f0ffa1d6441f87cb03921adc35786fd07be189484c8ce11b02361c3978559072e10cc5c385a30b3e327c2f4863b06ae0d4c27684eb0b763af284cc47b035a014c036809f0eb620c43be8757107a1d4405780a90c2e425c142828105363fec0fe82870486097c8398d14a12f36446cb872f0ab2327a84ac0b1015e02a402984230882009c1c882851afa3e5c804418f88f6423c0d6805300da027c3ae881f0f661d6c41887c10eb220fc3e587870ec61d5c41e8751037a072405880a9031e3bcc21e844108860e4484a83a309163ce484b909b213234840c69004a13701b46c18d1700660634040509980a63e5a84bc053212d425605480b1039206f423d81ad00a601b404f8759107e1d8c3c387cb0eba207c3d9818f08820e44779875b10621f0484a90979ab23e5c6b15095837a02a405881c908f606b4029806d013e1d6441f87630f0e1f2c3ae881f0f66063c21e84430eae20f43ec90931b661704247418f80da11ec0d686fd211a424c6c0902b19ce36c42ac8649170609d4652843108660d541ad872b031d424e3978359070142368468d5ea12319245c1508f837a07240e58f6d015e030406180b9018a34fc6af8d691aba344c6b3829b1e72356c846cd6521170d64324855917053cbe7978242831f1984007839d073e3af40c7817a92370e4448d505f88ea11e482f50898c923642843c2cd00a6030c04f87570eb620f441887930efa0ba412186870cda18347f64829908a20a4353508584060d64841c28704e5420634982f4a0ff2c945ef837916bd41f61438f20a0f7014c12f803100b941e61ac837ea0ef3fe43cb502b815e02a40fe8203205541d627385b50b5141ce016818d00fd41c6029805ea0df0b1c15e8d9ea0db19246e4506b80a600cc02f50698c1a094a833c5c10929419634382f4a0c702bc0548f2d04823e946ad50619ef6091a82fcd651de6358a82ec09f07061d7482dc81f0f6541666ad8ffb1aad415e34982f29e87027c7a181dea0ab0a1c177505388e6027a7a6c013013e3d3439e50518ffe1e2a7a9cd711b1e01dc7a94ffb841e3fea827c7c107c541360e584fb0275412e1688d7c8f8f1edc3e3429b80e60a6c14050499f8a027a823c83f208b1d6404f50439b1e0d646cf504180ee40ca7fdc077052e0a0a699cffb03b134b6016802f1a5a343c7e98d32a07f0d64139503d8ad212d42c6855ea07301bc1394b119622027a7bac2d305dd1ea616882848e63214c37dc8450f5103667b68a270e62351c7ba90390e62351c37d8d290e261c54020806701b2354434a903b8d1a2ffa81cc6fb1a5240e40ac8ceea073289c398826d1a8d1cc637d8d290e62010406b903182b2019a398c73119dd246e418881b8f820f92398c73110363d6448d903505a640c281ac6bb0d5e0cea818ca2704d60d3c6a090311801246e37d8d2902b624ca40dcf591aa61cc435d86af1a9240e419d805305a640d448d881b02aa017a81ccd530e2e1c4c06f80db1aa234fc2f085c717c9206e3a588310fba1d2441e881b05a61bec69487190e2a0bd417786870d263544167846f0d02125433f872f0b6a171c3068d551a7e094c0e0820d042a07dc0ce82b6923702dc062891b05e940d601680311a22350406882a705dd246e3498d508df7246c07b8a270e321c5c81a834b0df6057c0d28c01134e151c0808bba9fa701cc06882a71fa540de7a58d468df71aac35787130df6300281ac0f70d761c64355831d15d1246e07b87190d561aec81a831d123540d65138349126540ce10a82d7050940c6106863104a5246e48d8149029a33bc20f8d529e8b0b4c1284cb98e2220d4422884299171abc35c815f0a212c4e7a281dc9623207c3ae4b0981463e0a580c5310bb51cc680e87308e8f1d1c3f4496585a63c7a398cb2d12ca0e246a488c5144e1c6435586bb06861cc44998b0106392c1631082569603040c08681848e63289c35586af0dfa1c4c1a28343067a246c5828b110df614ec2a68b01161212d42cc87311d6e214c3fac8450fe925965138965068a33524b2c8fd194a289c38c86ab0d761abc3898343067a1bec4b28b130a76153418e8c8b0b5232e4081810d0b1a06146aa502f8ebe027a816cf6d1a911f8e42287e2a0570a146c850298d1a2e5a80ed01d16cd409e02a8f2d04823e946a2501da03a2cb2812c7130e2a128434a47318dc21654398502388ea36c2810c1fd0505407e0198060a03b0de46014f6d83863caa563c2fd06f20d7a4ffc0cf1ed927ee428884f1e1527e656389ff13f627e4337862f13f9406e6a286491a9d2b1e16f8f670d6e1abc389871504c209b467a841d0d2a3624206868d0c4a2b1a7afc0d51ebd40661308d428b5b16b4677501784c2363280ac1770b3a3552809c00500c140460668fc29e43028c0548f209a5734ac8088d0f03163442808c193031a34a2695cd2b1a7e0644689500f835a356c0d78f2b1a893ff613a809f1e9a1e1a3c2c83d0f093fa67fe8fe91a3140360668066a01711e423a846f08ce3fbc7dc84071b8940266cb8ef31b29)) (q (ReplayFast.packedGroup 6 0x3dc423c81ad00a6038c6c882c9013e02c405780a91a59038e23c8f6d027a41047b881ad00a60b3c04f8d57037a038a6b6c2b705dd355e23c813d016202bc05490a71a5b427c22040e3a1623db409e90411ee211e40d68053059e027c3ae881f0ffa038c6cc8d5b1a5a072c6ce872f0b82167a071c0e31eda04f48208f7108f206b402982cf013e1d6441f87870ec60d6469bcd5702f134b68588f6d027a41047b88479035a014c167809f0eae20f43ec80b1015236646ad81cb1b3a15642e08d97091e347e221843c81c73db409e90411ee211e40d68053059e027c3ac883f0f0e1d8c33880a3015e02a40c48d1f1a5a34ac6988359215a05fc00680e304e634dc1438049011934c66ad818b1a6134b668f8f6d027a41047b88479035a014c167809f0eb220fc3c387631a5a0d640bf8d57801a42ba696c18921623db409e90411ee211e40d68053059e027c3ab883d0fb21d2433880a3015236646ad818d1a323f4c022808f1ada110c018848f03aa017a68fc1891eda04f48208f7108f206b402982cf013e1d6441f87870ce20b7c0b990b71aae347c00280311a5a35b468a907d04e5347e85887170e26347c0e585dca107110c2474d1f8396347a6b0c2012105355e0c68d5b1aae080414782729a3f19c423c8f6d027a41047b881ad00a60b3c04f90b102e642dc0b881890eb220fc3c3873d016202a438b86ab0e2a1ae46b0818b031a42f40728d1f217642e485f84dd07861104014846103fa3c840098287072e09cc6cb50bf81ca1c6435586bb0636049285ecd3b1a7a17043978b88a1771c6435586bb01ca056c68f831b023942e605880a3015210f40478d230ab2349a68fc13d20820b3c23c86711eda3dc40d680a3015e01340228d19215a347a6b0c13d20820b3c1bb84790ce23db47b881ad0162028c05780a91ab635a4856908d1ac20e8c22050b7827a028c057820d04a642d631782f4a16713b475e50af84e60a1c85750b18ce2028c0579080a15f19c405180af05dd42b6029809f0eb620c43e08759107e1e1c1c983e50c1a094c0fe90aba0aa09ca854c20b0412198475e50a7827a41047b690a5a0360362851c649086542861a98ebc93af1cbc2ac89d6a13f1d6c41887c10722009c029906907c919c6338909f0392367a84fc6711f1a427a215c2c706b2003c008817f085609e284fcf6d027a41047b886711b1e0b1c0d68053013e1d7440f87b31eda19c46a3813d035a427c0e58daaa13f41046c79063858e424a7d9c72f07013df60298fb29df71d141f446718ce204f47b38efb037a357a77dc13d20823d9c81586711eda3dc40d680531df6027c0de875b1a7e356c418835916da2d9c3e086491ef93bee23a8efa9efb3bec05880a900a61cbc33c90630382359477984411efa358a831c0b10152014c6e48ef30882370c7bec39107c93bee82f847b08f2070448d46759de63722338cefb027a3d9c8318f7d208240ac7b6813d20823dc40d680530ce209b479446718ce219d46014f7d85c23df2831c13d1df63d9c8209063180e2da45ff82711b221cbc0e58d9ca0c704f48208efb1ece40ac7b681ad00a63dc41738c070cfa2ffa77dcf6d027a41047b881ad015e014c38c87130e2a1a1c8318f670d2a40ac77d828705620ad41068f3904a618847dc82e69df7053c77d5095839636da77dc6871df6014c0188269212a017277dc13d039602bc77d8d7aa13b1d5c04f50958e9620c43cb82e8a11f3ce46d8508780a60192839c3591519418e23d86871eda04f48208f71035a014c7b3902b04da3c9277dc7190d561aec10682530c4e3bec11b502ba0de0b046c84f899ee235141018f2e9f0f11cc23b8f869e4b027c79282e8919b3bcc6d7413d839204f40c7c2cd059e360209ed08f0392072c7b6813d1b1a36dc6aa818f1b3a0d64466847508f2246e7c48dc8919b063c6ce82031eda355403681ad016202a4029809f0eb21d6c41f88310f0e1f0413c86491b923bcc2208dc307223e5a0c7cf6d1aaa01b40d680b1015e02a40298285004e083c2208d7b1b92097c01884750bd104f684781c9035a014c23d813d031e2334036809f0eb620c43e09095123636046c38ce18e5e338248dc0af2056246c131825f1ea540ae0e480af015207f481582850e5e365c670c55917bd246e23d81ad00a601b404f875d103e1ff43ab883d0f26072479786171236183423d81ad016202bc0548db11b5e36446cf8559050a0a04013828707f20b9427386730b45246e397806d08f62f7c84385591b4923360e4847b1eda06b405780a91a8635246a38d450e5e098c14288cd03fa421a0c7c13d08f63db40d6806f031e350c6a3820304c6421a09ec47b211e3db40d680b10152014c09e80d91a8633847b88d452036027c3248ef308821d6c7ef891b1a9933867b681ad015e014c14d8ffb1a223504035802d04be17a604f85bb8eae20f43a48060827b11ec84781bd039206b405780a900a601b404f87570eb61d7441e8831103e1d243e0877d0ffa063c84a85bb1ab2357c6b28d5b20b21cbc2ac828504be41ec2d1802320c6050c2738325027916ee23d908f035a014c036809f0eb620c43e0818f212a1d7440f87fd0eae20f43a48751037a07247b680af015216ec2f4909d0e5e33842ac8d9705020a6c14390731a45427603680af01523644140829b050e) (ReplayFast.packedGroup 6 0x30c05c80c502fa02d423e8da9053634924f6c377031e1abc1c08ef30d6e189403c847b036e01b402987130e2a027c3ab883d0ea21cbc58e8281050a0a1c013820f088210fc23e844313da05cc5cd8b950cda2e7434a829b212627be016808293db110c1438053013e1d5c41e87510d5e1adc31287130e2a0214849829b01161a544f5c9ef13da19b44f550939a2e348468a8cc98c2e097c7be4b1d8e5e11ec03681b706ee063c029809f0ebe1ffc410875b10621f0435783811de61adc31285530aae1bf46ab8ce31afa185c6648b950d060d5c1a988b78c9e184602990cf07d20e6c85943818ab211ec0db806d116e18446cb83811b620b6c16a90bb21c50e062ac86111b2e22dc15d847b036e01b402983590e5e2c741698da50186027c3ae881f0f660e0258ec5590e5e18446cb83591b0e0c9c1bb86bb0d5e0cec58e4611916e0aec055855908f606dc036805305b240cc1688db11b0e369439780c3013e1d7440f87b30c220c9c1c2461188f601b40db88b70576014c2ac82d11b4a030c05590331b0e098c16c8db10e5e184467485530aae1bf41ab8353160a10147f24b05813e1d7c3ff88210eb620c43be8f2f048e1a0c103832b0d163af245bc6110ab211ec0db806d01c6014c5828d970592424c45b8db12176027c3ad875d1062207c3be87b31ece434a85dc0c1018642fc6b248b79b2e0d6439788b7016a037c85d50938ab22c146cb82c90c2211ec0db806d00a6029c849809f0182030c05c8d651b4a348c7a58db106b21cbc34982f3142e0a9c1358d76a12715645828d970592038c3ad88310efa424c86d8db0a1271d7440f87b32125185635b86af0c292c162ac847b036e01b42dd80c30172369414d8d228c2315642a9855708f606dc03680531b8a031458282bb013e1d7440f87b30c22365c86b8db105b60b54871cd871b4a43861318f60a1af15646e287130e2a0d6439790d705a6438230ac6251fca2e52308c47b00da06dc6e280c500a60aec04f875f0ffe20840558ce90dfa1c4c38a82d920660b446d88d870d2a3694397868d04c61a045ce86831e4e0d5c1a986150c22195475e4b058ab23714062847b036e01b40718053160a16ec6cb82c9013e1d6c3ae8831103e1df43d990d321c63d9c6d850e39b8a1c4c38a83590e5e22dc05a90dd01b6438634a8da521bf1a345ce50dd9b8a1c5c38985dd1aca43662e08b88a1a70b240718d87212636c41c7832521b1424e16481b7212516ee029807720660a146c3820f059a16ea582c5591b8a031423d81b700da038c029848907be434c6cb82c9013e1d6c3ae8831103e1df43d98b0520fa436e1c7832521b20cd46c350d980a609947964b05859206dc1ac872f070a0c9458290d786b206dc164872f070a156486ac3271b0d434e056855908f606dc03680e300a640cc1428d87004607f410782cd1aee027c12f80310eae1d6c41e88310e921df402e824121a3050c19281389f4311a40298fa0a19f014c1f2413d80a640cc1428d8d041e0b2c09e8d7aa19b014c23b8fb71035432e06180b91a35206e029881aa19315640db806d00a605f46c790091afa02e4016847704c617a2863c43d0882110c1c88f4ea18b06dc0368053018a11b4861c09f0eae20f43ec8490a183098c79750bf9e96369285ec38d1b2142ee6d28d970e321c5406990b99a460ad4839c28d20e5129603c84a508790ae638c871500ee0a0414280b5041e0ae285bc46d018a014c24a858d07d142c6070800f000642be1f1805f09ce050c09d506980a607f4008820307ca41a46c350a98d0e0ba2853c38d1b61423e10182651e6f3cdc04f44a5894a02d215cc0d305713d3e03680c51e9d16ee6bb813d813e097c01885ba81c73db407180b9018a04f46888d511e72429a846c3590c922d9a09ec1bd0279418e6938f391b9934e66db8db31a3a1564847417d9b3a34646cc85591e72365a09ec1c901c6030405c8d13018a359c79c813d2082356c84681cb1ad1038e7b680e302fa353477990a682fb06f40be4d3786b205fa0bec1cb02f919c66b18fb908de06347f7417d827a05f40e48d3c82fb04f433880e320c634dc7b690411ee206b4029809f03921d6441f87cb0f0e1d8c7b881ad1a7205f40bd800f21320d646d78ef3214636c284cc75d103e1ff46c88d951ab63674397859f0b8216fc84c4d39814602a40c490a91a7236bc6af8ef3031606346d88d351a3a192402284310886023a69cc3591a722e1c5c18ef3215b1cbc83650a99b22367484fc72f17bd3c863b0809e9a6f06f469b4d618ade0d6437e86490ab2156c2158b9b04ee09e42178ceb0e5a0dbc8544d37839634da69ec2c920820b3c6c84acf859e2b3a69cc1891ac6062c0c68d391a423f4c7908d611ae934de09e80e320c641046ab8f6d1ee206b402981c920fa0d64163809f1a7a1d6441f87630f0e34da831c47b1b8611d433a4d3d831204f482080e31aae072483e82c706b23db47b881ad00a6027c3ac875d107e207c3c387b320c6370c6b48ef3031606346e48d3d1a4e1924790828704ed418e831907d9b5e36dc77985591b61355e80485591b39038e7b6813d20823dc40d6805308f2038c6a28d570592027a567c2c91b21038e07184791eda04f48208f71035a014c0e490951b220b2404f8759107e1f2c83e8acf1b6141f67b6813d2082))) (q (q (ReplayFast.packedGroup 6 0x1846146881a8927124c34686110d01154e23d806d036e02141c08457142e0b24029809f0eb620c43e08757107a1f6407182d313d6154c4f68f691b6527b607189eb1de61c5c38990d717364364308c07900a6155c3368cb48aaf01e402989ec8aa7038c16989eb00da06dc16485530aae0d6c1aa8b8905a63bcc0718f4f00a6027c3ab883d0fb21d6c41887c105a62e5403c86110c26183c3448cb5892a12442c6844307c60e4421f46898d561abc37e87130cda1a2475e86c50d9233547888c6c972b038c4f590d717130e346d94a17836e01b41ac8a1705a62e2465a4a1780f2038c65a80b70186031405a847d0e5e36a45ca80c501c601e405b80b508fa18341298a17041a09ac6bc4b95816e42d45ca4cb5858e11ec029809f0eba207c3d98fb2960b127c05a49eda19e0fa41c8858d210610fa45bc28d08fa206e68f89ee8c23014c04f875b10621f043ab883d0fb201e486790b707221a1c22080a705e9115e042838108ae184440d80c30172031469c82d51609206e1c0808508ae184403c80b308820e8c1c882bb1de611ec0db806d00a6027c3ab875b107a20c43a487c110360b5486490cd0c2e35fc6c1803304da018240dc05320fa3e5c6c0461180f202cc21e844305761abc77986b70c4a09bc23d81b700da014c1bb835905ba184404f80b9018a3fbc3978b950c2e3f82308c2bb0d5e1adc31281b70eba207c3d9872f070a2e545cd866d173a431450b823f0d26362222bc38101c627b422b80c1018602e40628d39160a12964f58f4b1acd115e04289ed05921abc1c08ef30d6e189403c847b036e01b40718053013e1d5c3ad883d10621d443ec877d116e432425286111f6e3ce422b847d087a11042218391016a206c06e861721363562308c47b00da06dc1648053013e1d7c3ff88210eb620c43be87c10eae20f43ec85530aae1bf465a86171f4642dc5ca868504c6193c1ad835519ca184265ac7130e2a122c34a82c900da014c6bf868d19a609b47f144a58efa1f0403c80e30b22124c7db847d094a10f42208391016a206c25186790ce632d2864cdaf1b0a43846d148b788f601b40db808513da0b24029809f0eb620c43be87c10eae20f43ec86af07023bcc35b862501c61c5c38989eb2192435c45b8b95173619b486d90d99b5e3d2c6b185dd21b1436e30b90671b023d2c6ac48b780da06dc1648053013e154c2ab835b06aa22dc86350d79de6038c2498f4ea1933edc6df48b781c622dc7a750c781c6424e1c68d80916f1d7c3ff88210eb620c43be87c10592038c02986fd0406185c45b824919ce3fa6192838e93d701e44f54fb78592038c0298d891b66080c30b838f064a09227a7c38d1b5d27b635783811de61adc3128085036e01b40718359058e1cbc5ca8b9b0cda2e7425289ed018a3d3a4f6c72f17361abc77986b70c4a2e543368b9d0e261c5407184a50d2a11ec029809f0eae1d7441e881f0fb21ecc4f68384894b11f425249ed8e5e2e6c3578ef30d6e18945ca866d173a01e407187170e2a27b421e8441016a12945bdc3a301a211924f6c72f0d5e3bcc35b8625172a11ec053847d16f6185c4f68d8896f70c9c6c249ed973619b40718617092a419c2da858d1ab207e46458b7a93d711f44f4c0df0169124e02980790b3216441f1848f0722110c21f408581c6021424990411e823642249c08508f606dc03689ed09260aec16c82d120fa36046cf86170186098c7be449393da0e0407190b309260e340c7449380f20a14013843f0886110423e820f05020a1c3578ef30d6e189423d81b700da014c3898715013e1d5c41e87510fb227bc849845b0536022c34a89eb0b222c744f484931e9f362430b8dbe963b19bc3398fc102e6279a4f6c08507023bcc23d81b700da014c6be8d91059a2c748598fb713d92c766be82cd010a36446ab838100f202cc16a843d0882110c1c88f4f219127b63be82cd01c60e3c1928265200102161c0807908f606dc03680530e321c544f680b3057610f42208443004e006c1c883a3010a41041698d571b26363c7a78033018605f404f807b0eae0ad441e87510f76020c1dd8fe90bee08e2042c38100f227b40598441004e0aec58e82d1050602145c4c0c3018a2c168658f391b51021614386af07023bcc35b862500f211041d18025087a154c2ab847b036e01b40b480e300a61c6438b86b9013e1d7440f87b30e5e27ac2458f39010a2e6c1c28b95064a19b45ce84a1171216345bd85110272057c0ad81a71a56265a042c06d00a6027c3ab883d0ea201e421e84430dfa05cc1ab8353010a401468b8cd91a36185c1318b0493d71c5c389871508ca1a5404589eb02e62e6c5ca866d17392c761c0807913da02cc2208391087a110c15d8d571e9e2c7405c817c93db0e0403c847b036e01b402990b313da41046ab82cf013e431c23e8d2ca18f410416780790aa6155c2ac8d9921a6029c86350d3a082366423d806d036e014c167809f0eae20f43ec872f0e261c5486990bf0d2a437c6c750bf85ea18bc85f50d3a082366423d806d036e014c167809f0ebe1ffc410875b10621f043ab883d0fb21cbc67186fd0e261c541ab8353116e183430786130d4e20b44128819217e1a546c7868d19a61244329864aa17f01e41298027087e110c17a8687092122de34288b70d0542ce03c80e3016e) (ReplayFast.packedGroup 6 0x16bc21e8443072216cc2738553058e01b40da8053013e1d5c41e87d90eb620c43e08f611b7200cc3ac883f0e7a1d442da8203002605c4247900482f30214071817919be33642a9817906b210a45b34cdf87be3ee20bcc553058e06d4042806d01c6014c04f8759107e1d8c3c387cb02f2082466ccfcb1b7905e62a982c700da06d4029809f0eb620c43e08759107e1f2c3c3876306b202142c580e30dfa08246748cd90b66139c1f187870ec601b40078011073205e413c82730ade0dbc31e8ebe99b3154c163806d036a014c04f8759107e1d8c3c387cb041233a43ad88310f821d5c41e87d906b202142c580b309023714834827904e60a1c1058da5173a0a2c34683e509220e64760420b814e02cc177420986b20b1c0da806d0dfa156c2aa842b0c9210bc13c88b504ee2e6c2218661001a08041058209050e1cb40bc818906de01f475e8cd919be011c0494d618b6a12523cac05307c641d42474553836a0214036855300f23bcc242843d0882110c01383a31ac2360c819828505060b4414384791b0a368c6dc846f04c600cc7f787951ad5360e03c848501c616bc21e8423201211ac24d8d989ac3038c24285b309ce01e42208391004e3bcc1bb80531ac240cc142818f05a2027c3ad88310f823d846c18d849ec3014c1f14d61890a01e422083910846014c8048d390f8220c44f7c75b059e027a2a9c08501c6154c16781b5010a01b40718053013e1d5c3ad883d10621f643e08d612082365c4f78f11a082014c1cb8d3909023c446cc8d8f0d1a3d3e24a907507c534e607180531a713c4616983972082014c05384811b320f8c27385a90b6a419424a4d61859e06d40428a170702358404281b500da3c44792c0e31f963612788c2cf00a6027c0718fcb1b0536ee141828705c5360e03b875b10621df43ab883d0f261d2416780e300a6368c1318d6b050e0a0c01181fd041e09046ba832520f6050c09c4d6b859e0b8a6b0c2cf00da06d4029809f0eb620c43be87c10eae20f43a480e307be10946c38fe51b4a098c12182470022001419283eb00ba2e262738b88884b01b4029809f0eb620c43e080e3072e10946bf8d15016634e62d984e707c5345603b8757107a1d240298285041e35ac018826900c110961cb807700a6027c3ad88310f82038c30b8fa107d6139c2d980b309020a146d481fd21810e0603b806d00a6027c04280e305a23fec14d8281050a0a1c0fe838109f210946de44f98e2e1c4c24385b30b5e02d427c80df172b036c2f044258eb220fc39e8757107a1d4403680531aea34840188424870301b4029809f0eb220fc39e8757107a1d445ca8031196a361c68b8397070132d6029861704be3cba5cac759107e1cf43ab883d0ea201b40298d771a2a0e5c0168381870201fa50bc2cf00da06d4029809f0eb620c43e080e31b2e35f440d89ef9f96365240dc0e300a60e5c30b83eb1f42139c6cc84810b65154e7e58fb8840b0b041658d7e810b1adc3578085040a3bcc6e189ef172a18446db8553035e05dc6b48f4b1b563d9c80b8d8d0c4a185c508455390360b2423c806d00a6080c2a98617142e3cba308cb9500da06d41ac8610972b02e406290628c230b247798dc308f201e4029809f0eae1d6c41e88310ea21d243e0877d172a32d46d58d39173a373479c847d0c22349a5cec7130e2a122c3468695173a19e45cb4d3980a6027c3ad88310f821d6441f87871efa0f941348011072635ec1398dbb041a18240278287047132d67798dc308f20b24029809f0eae20f43a4875b10621f043be8b950eba207c3d98759107e1e1c3ec80e305a627ac6e68cb5219e1834129825703fa0c9413c8679070932d616980790722110405390be972b0b246e1847901c6014c6c682030c2e09241f283e9064a001c273805f1713050c09f49ef810a08147798dc308f201e40368d9d2066363416686171712115c6db81b513dd2e260428d9d040a030c85982d11b5527be03c90331b1a3bcc6e189ef1efa285e1318daa93df01e4168813c840b02146e48205016e030406180b9018a35a46d58d271b9a3d2c6db829b1b3a19241ac89ef05a61a4c50982f304d60a9c6bd49ef818a373420289ed9b1a1adc3578dc3116f1894345c61717210a6e168829a840b02146e48475040a36dc22b8d9d0c921a2c40dcf671b191a2e04284571b3a0b2403681690aa636ac1318a791ec24054509455380da038c02982d51e960e3c6b48325035e423a22bc0e31ec90816042847500da014c0da82cf013e1d6441f87630f0e1f2c10290411b3a19241ac8d6104f200340bc4205810a11d403681b500a60b3c04f8759107e1e1c6c682051b3a19241ac820304f108160428d8d08ea01b40da8053059e027c2aa855b19d6115c6d582630aa61a343458dcd040a10146e146e78c8a3af2103c2cf06f219cc123420588ea01b40da82cf013e1d6c418877d0f821adc35786fd07be0e5c30b86251e5e0fac1238fc1040a081c37390a08aa70b3c792445780ee1d6441f873d0eae20f43a8808500da014c168829b05020a14693828703fa00b4212c9ef00fe10941c0c171002502161c0808508ae285c2a980b9018a3d9c69c4553810a0e0422b8a17059201e423d81b700da014c04f87570eb61d7c41e88310ffe1d443ec87c11042154c7b38d9f20fa124c6d988b71a71)) (q (ReplayFast.packedGroup 6 0xe042d785b302e201b4029808119b20b4c2e8816d1f721d4c16489e9013e264434449e9835e3da46af4991872e139c029875b1062413a47ec5310bc1174604082d301c602141c085af19b205c434480530702021407185b309ce16bc2da808108d6122c03687170e260e5c1f187bd0f8220f441887d90eb61254247844b084e174404f8177116a2ddc2988b948ba3410416486771a3223f40688b76894b18345364081870205c4042806d01c6014c23c85d113d2184c3e088310eb6027c0d7808102da35946af817985aa12920b6cec71e9636ca040c38108f201b407185d113d2014c04286130f8220c43ad809f02da05dc0d787bd107a1d440b487190e2e108c54988b700f600b4040842702f2264476381a68c2711e41ef80e30b66139c029861316eb0e441cb8a731fca0fa2539c079088127a615d82c9059a35f46c4807713d1184e23c8d388ba305c41c08479010a038c2d785b50b66139c03680530ba210dc309861714e636041648f4b013e06bc6ac461380a60e0404280e30b66139c2d785b502e20f7c2e8843708f21abc35b862500da184c5374a7387be3f9430b8079088235f401387a894df11e47e08a6d87d21d0e7678494886f11e41ef87570eb620f441887d90f82123c1f183e908860e4421b8fe48ba305c41ef838108f21abc35b8625010a038c2d785b50b66139c0368053072e0f8c3de87c1107a20c43ec875b092a123c21385d10c2705dc04f82bb059a431a2e8c687173619cc5b7438182e2021435b86af0e261c5424084870ba236bc2a983811b461a547b3868d1b0a1894131860f94de29d433c8a7a8703038c0598171010a121c2e88daf071e0cd404284870ba205c46d78f4b1ac606bc05980e3071e0c94242846700da014c6c282cd04ca0e0404f8f7b200117460b88085090e120435b86af0e261c542e88db30c1e36a434a8f671b12189430b826314da29bc3378a728c1f038c0598171010a12042e88db3071e0cd42e88085090205c46d98f4b1ace06bc242846700da014c6c482cd0c2e09941c08f2f040636622e8c171010a121424084670b1601b402986fd0e261c542e882c90c1e1a543a18f671b62339c6cf85550c921a345cb8cd302ee0d5404f87570eb620f441887d90f8212447d084490c263f62427c0e300a636946c38fe504c6331237bc75b10621f043ab883d0fb2014c1cb8fa107c6185c2738d7f0b521a346b0460f82e2021424280b301c61d0c30786899ed236c2307c60f0e8605c404285d10592119c05380b30b1601b402983970c922e6c3448b910c2619cc5cb86330c6e2e2c1298b990d8e07f478582791fba213c3c4883d10a220c43ec88330f82125437b851b07c51a263068fa10c5e1efc179883f050e1e1c13b460f810a1214059817101c6429c233806d010a1744164805302ee027c3ad88310f821d5c41e87d906aa0d6c2ad8555072e3e841f1860f0c26139c2d485b5092a19cc3444743810a17441648485090e119c036816900a6016435b86af0c4a2dd45c98d871fca09943a14b93810a1abc24386b70c4a05c405980e30c922e4430b909296eb05c404285d10592121423380b300da038c0298177013e1d6c41887c10efa431c10186171f4209247f48db08ba305c42e890411ece36422e8c08509021c4c38a85d10d2a12142438467016602b40b486b70d5e18943aa8281050e10940bb8b6f16e3185c5ce8d7e96df3f045c94425903601b402984251b4a361c131868d1e4d206e16182cd1afd1d5602980591b1e35f413186171edd1746059817101c617443a9d041217917460b88085090a121c2408467016601b407180530d6e1abc3128753214e1d542e8829b1b2235f47a582cd1036403c3a245d182e234742e88f4b035e344a3aac7170e2a01ec225846116e22dd433c8b6e8ea705c40428467016601b4071817702e61d4c22d85d1053642f22e8c085090a119c68c85d11a2d1d4e042848508ce365c6c385d1859a0e0222dc02d072e112c04087550ea620c441f87c10fb61e520b8c08501c605c406080c508b617447638fcb1ac517462c58fd68aa712042438dbe88b702140b880c10172031458e80730186264c45b8359016e038c02c83df0aa616bc5bb8a931e7210f46b3845b0ba210825bbc2d30169154e04284850aa52c766928ec71a252a4e1ef86b70d5e18944cb8ec71aca3564324868a932f37143248178932735747638da8916f19c47638d5b0536344a338cd25053636622a9c171018a02e406180c10132021402987170d561ae42408dc51b52359c6928397053636641ac86491736082441f87bf07ca0f8c33984e7172e16a431b85d114262e646e5805b0a2e24cc5bb815709bd08263b187870f9608220bcc3df0d6e1abc45b8d8882e3021407187190e2a154c137835902f23bcc24285af02e2337c3388cd91b4611bc7f78b6700f60a3433e82b5152519c6042848501c616bc03c8485087a3bcc0b487190e2e1adc357862508de3fbc6df807b1d8e128433881a713262c744cb4cdf88f205c604280e302f212142d785b50b66139c03c844107460e4421e84431de6154c16381b500da014c04f87570eb620f441887510fb21f047b08db9006605c47928cd91b46123c7f7828d0105336603c8441074610f438a82d313d602d406881fa82e305e403c8085090a11041d18ef301c6) (ReplayFast.packedGroup 6 0x1fc0a1830901f6062408e8d3a82e306d40368053013e1d7440f87fd01021adc35783df0c4a05c46c68d8914232e5427484191b1505c60da806d00a6027c3ad88310efa02cc05680810c2e2e0464f835906f21cbc6ce8fa5049104f623781711b0204f404080e316ea16cc2d784e70b6a10dc35b86af07be10ac30b86250f7a327c64d883d0cde28425bac08100da121c2428daf1b62185c1cb8fa1173a1efc1f0c83f0f9505c6237813d01c605c40c78fcb07c12a4e03b82d101690f8607185b309ce01b40da8053013e1d6c41887c108561d6441f87cb0f0e1d8c3ab883d0fb21d242d785b51b0a123c22183e11b7a1e5603c843c87c3020403683e10896428c690829b1b2910ae0298a9282e306d409e808100da014c2438485031e027c3ab87590eb620f441f88310fb21f2c3e081711b0a361c1cb8b750f2905c603681b500a6027c3ac883f0f961e1c3b18757107a1d242438485010205c46de842b07c210b20b8c06d036a014c04f875b10621f043ac883f0ec61d5c41e87490102038c0b88359171742c40bf417180da06d4029809f0eb620c43e08a170c2e3fec7be8fa104be35da09ec08100da014c0b88b8b027a36dc6d781b71de636c40c7809f0eb220fc3e58b9717392e2e2368469123504f60da813d02e2020403680e300a6063c04f875d103e1ff466f8b8b1b1a1cbc5c388f30b3e0d642e08d7d1ab20b4406d80b4971701b40da80531716027a5c9c32704912e2e3ac883f0ec61d5c41e8749036a0204036805317262e641ac817f00062e2a5cccef30eba207c3fe8759107e1f2c0da808100da038c5cc872f0b3e16f467482d10b760bb4216848d194d33a68048d9b085a0ff42228d9299bf1adc3578dc30c4a1cbc64f8b87194a19b41ac8ca71b2a334e16882ec998b014c04f8757107a1d2403080051e5d0bb603b828105da02d209ec171010201b402986fd015a02cc233813d1b6e339c6d781b71de636c40c7809f0eae1d6441e883f0ea21d8c3c387cb173a001c0078011073a0e7c0bf817b06d233146c8835b0c92329413a84310e5619842238ebc998b0a6c1408d1d050e112c0414b9da14610b46c8844b053634725cbcef31b620e541ff8dac827b119c0b8808100da038c02981b5031e027c3ae881f0ffa29b409e8b96973337246ce842d0536112c6934b97836a119c6c6872f172a167c27385c10b7a35646c5815f0d1104f67798759107e1f2c0408b93027a1cbc1328a5c827b06d423380b3015a0204036813d1b92428c6ce4b958e5e168a5c9c757107a1d240298007171709940304a6d8102370c6c2872f170e0d646ca8ffb1aea097c52e442b8596029c056806d088611142258db91a420a6c0248d95210a02421f0c1b500da014c003842b00c2365412f8ffb1ae905c6040806d00a61adc35783df08d629b40c7862502e236dc6c081b70c2e027c64f8c9b0eae1d6c337883d10621f643e084950b2a2a4a0b8ca6d031e11ac03680e300a61aec35781b5013e1d6c41887c11526139c1f08079088200940b843e18eb620c43e08759107e1f2c35783df0d6e1894235808100da0f848678fe50c2e10b45bad0a308962dc66be829b1a2d0f861cb83e11b922c763978c9e95270f7c5ba83e294db11ac1ef808100da014c35b86af14da36dc6c081b7031e189430b809f193e326c3ab875b0cde20f441887d90f8212542ca83e894df347414d8d9094db11ac1ef848b00da038c02981b5031e122404f87570eb21d6c41e883f10621d243b187c114da139c53786890286055c02f8007005e433c30b8d2e94df0204071808494db1d6c41887c10eb220fc3b18757107a1f643a481b5014e02b4235808100da038c02983e307d20e44003800f087e017c0bd84430286062424785b503aa185c0f98d589323057c09d46898d761abc19d813e810b1aec357808502e30cec0a04085836a02cc056806d00460384072828502fe05ec1ac8d308103038c0428171010202dc06080c3017203142e88993163a0b547a580731ace0e0624080b48103038c0408f410d1102065368081010a038c1c085af0b66162c344899114de3b1c2e78fcb1b0a358c6d18dc102a2098c1c48131120929be0718fd693231a245368081010a038c1c085af0b6605c40b487190e2e05b44c882d50b9e037c1c780b50a1604c40398d631b8234840d38151031a2162536ca6d1ece1a22536c48b0102021407183810d1226447e5860e94231f6424a460f89161c4c38a86950d6e1abc6c28da30c4a098c346860e932316bc2d987170e263d2c3b0c4fb0bc11a26040808501c605c421bcfcb1b5d020604280e3070216cc27385af02e201b40298081086e1d847b384791b3e1a242e882c3035e054404f87570eb620f441887490f82017c00383e28ec310dc04083df0702021403680530d6e1abc31284790c26206c3e088310eb6027c0d7817713261d847638d590c2e098c50847618d5e0f7c35b86250e261c546c486950c2e2dba3a9c49b08791a266d985cf1b6917466d98ec71abd10de040808501c60e042d785b50b66139c0b8806d00a611ac21b90411ece36446cf82c90d1a12543ee87df10621edc3e0876107d2027c0bb8b9c886f11ac040808501c60e042d785b50b66139c0368053103617440bb809f0dee10da2e8c6af07be1adc3128b7114dd02061ef808501c6)))) (q (q (q (ReplayFast.packedGroup 6 0x97c7c9400f8102038c03f82d3001e119c237847b08ea00bc06f80b511e619f4476402f9b9a371466c85ae801f01fc16980e3005e003c0da89e91e9605b43a9400f80fe0b4c071838d001e00bc03f82d3208202040718437089218444668446889336cc06f89eb0b7602d2223cd911b321cbc06f88f3016910de2a981f3073a2334218439d9b6611fc6d741f39b3211fc6ca400f80fe0b4c21b802f00fe0b4c820808100da038c029839d159e027c3ac883f0f96111c007806d00a601fc8208acf03e50e76017807f208201b4029839d159e027c2248db3090236da224c759107e1f2c017807f208202040368b7508921204242839f1b890e76017807f05a64104040806d01c6014c567809f0eb220fc3e5839d088f36446d989eb073e36c21cec06d00a607ce04f8081119a1d7440f87fd0eb220fc3e5802f00fe0b4c820808100da038c37e8d9919c61cbc5ca89eb170e32942cf84ed09d6365c1ab83530c8a18ec1cb842d0ae63af2017c07f05a6020403680e3005e07cc0da89e91e96036c3a980b50b66142c0398079116236bc68e8db102d6116a0f9c1f3005e01fc169808101c6111c1ce86111b6e36bc77984f90b7716ec6d8461185a6410404080e3086216cc2d78cd90b720d645c188b10c9213e46de45b98a163652218cdc31b3a3bcc1ac90911b910e76036805300fe111c69e809f0eb220fc3e5904101021bf42188ce71b2236bc779839d1b61111e017807f2082020403680e300a6111c567809f0eb220fc3e5800f1b2236dc1cf85af19b236c2007c75b10621f043ac883f0f961d8c03f9041010201b40718053089216cc2d784e719b20f8c536800f1a6d1126040806d1b3a18441cf8dc8888f00bc03f82d3208202040368053159e027c3ac883f0f9610c46c8839f1b6201e46964431805e01fc169808101c610c406d80b50e5e23ca218c75d103e1ff403f904101021cbc5c3859f06b217046ad402f80fe0b4c071838d005d0e7e1cb90a283e701fc07182d3071900be01781f3036a1d4c2438dae83e700bc03f9041159e020403680530dfa027c3ac883f0f9607cc6738d911b5e3bcc2438db11b6e0e763248b9d17063294218839d073e0d6c1aa872b088e112475e41f380fe4104567806d00a6027c3ae881f0ffa1d6441f8763005e029c04080e300be05241ac8b83170e192433c8b810c42370c2428dbc829336742438d9480bf4104036872f172a2e1c2cf84e706b216d42e085bd1ab6366c0af813b03e603847f5402f80fe0b4c820808100da038c02985b9036a27a43a98d91090a36c41cb8649173a2e0c3e6816b1062116c4e9874b1a3a067469a802f0292017a2dcc07f20822b3c040806d00a6027c2dc8759107e1f2c5cb8db7090a36c41cb8b9c972f01fc8208acf00da014c04f8759107e1e1c3b185b9014e0b4c0408b7506b205fc00690aa96eb41046ce848514db1d6c41887c10eae20f43ec90411e22365a2dcc0ad00fe0b4c0368053013e1d5c41e87490b7229b43068253041a35cc018826b00c129b6029809f0eb620c43e08757107a1d247be90cf04d60e4400383931ae6017c6d6820d009e052401480e51a6923a663b83e90cf231ea2dcc06d00a6027c24583df0b16122405380810b7223361ac872f170d16e63ae881f0ffa108c245807f05a602043978b950b3e13ac2dc90d28ea706d40db8db68ceb038c16a838f064a3d2c029826504823cb40ff90588b9f0b5421bc0e3071901fe0718f4900fd100e830809e827b0b14796407f8102038c09e807f1b66037c201846720460bac4664403827a01fc6d980df0102038c2018db709020bac21b4403827a01fc6d980df19ce3604040806d01c6014c37e81b70806063c04f8759107e1d8c3c387cb05d636bc7798db10b7602d41688d91040619248518b83194a09d4218800f073a0e7c1ad83550e5619840bd857b1d7916ee03b908911d90bae6c086b70d5e0f7c30b862511d2326c5c08c9f016a19bc1688c9d1b220bac1388aba880704f403f8db31b0201b4029847d08fe36c46d7818f02e30e5c30b8fb080ff04f404080e300fe05c423c81db9f96119c07185af1f7236fc03c875282e3119c23d847908ea19d466f407f836a04f4036805300fe05c40c7809f0eb620c43e086131e4a01fc09e8171036a01b402980e3031e027c3ad88310f82184c3ab883d0ede1d242d785b50b163f5c76385cf1f96358c6e0815103b641ec0c4818d1aea3f4c690417181021adc3578481090e154c6c486250c2e2f5a03fc13d0102038c03f81711b1a362439780df170e23cc05a8359209505c60da806d00a604f403f818f013e1d7440f87fd0eb220fc3e58757107a1d2404081711de6100c1ac8b83215a2e1a201cef307be06d403680e313ae100c80482d10b75275e6e68d9d0eeb037c5494403836a0204071872f172a23cc2cf8775016a0b446cc85b509ce02040368227085a110c20184ab1b3618dc28d8ca88eeb05a438c871701be034406d86711ace069c3a8c18d13ad089e0298391000e0fe402f80610c620d3c65441718102038c35b86af0c4a337c30b8c9b1702327c1ac872f0cde36746698c9c80ff06d409e808100da014c05680b3031e027c3ab883d0ea21d243ba817114da11fc6e68d890e5e2e1c1ac8d990ce23fec1428281005a35e400c802303fa0a1c12f907b044e) (ReplayFast.packedGroup 6 0x1296215805f094a3f3c6c244a580be0d540368053031e027c3ab883d0f2601fc040826309da129452e867305d113b621580812012108c50b909f0861129603b809f0eae20f43c98f2f03fa36ea215c05f06aa01b4029818f013e1d6c418877d00fe0f7c21584a506b2360413186171f45129635786b70c4a02045c18b870cf22e02215c6af0d6e0f7c312818f00be0d5403f808100da014c2158d811b22098c03b861719363cbc64f81fd0cde0a0c1438f2688570204007805f094a0d540368053031e027c3ae881f0ffa1d6c41887c100fe10ac6be84ed0c2628446c644ed81663452215c05f06aa01b4029818f013e1d5c41e879300fe098c85486af0d6e0f7c31280810855129635786b707be189438987151b121a54215c6170856327222dcdaf1b02098c1fd901f1b590d560da81af0ba21d4a15cc35916bd01fe02f800f0102038c6d4807f1ece35fc0b48da31f16089e23f816d1b1e19241328a5682db0b6415c41699ece35fc38c86b70d5e1c541ef86170c4a326c5c08a5504be05a4137864904e2369455d8f39056905a66c782d91ea501fe02f800f1b523e640078d9f036a01b402982cf013e1d6c41887c100be02040b4904100fd05a66d483990902184a03fc1691b1d017e237848b001e020438987150d2a116c03f800f00be3d9c307881b00da038c0298d7f02da027c0db8fcb1b5505b607180530eb21d6c41f88310f961df40b68d8f00ee0b64142838f1ea607f4192825f048105b67798da5010201b4851839507fe368202fc48b001e1c4c38a869500fe0204071816d00be089c82083550d1a10fc5c2843106b216e42d9422780be05b4245800f0e261c5434a808101c6089c2528f8f0ea512960c7816d0916003c38987150d2a01fc040806d00a612946c083550d1a154c13180770c1a3c9c7978287204112960c7806d00a6027c3ab883d0f2605b4245800f0e261c5434a807f01021a3421f82e904c63c946c6405f82da122c00787130e2a1a5403f8081094a41045678355036a017a1aacdaf1b221a34779835480bf01b4029809f0eba207c3fe8759107e1d8c82080a70916003c38987150d2a01fc04080e309da121c02f843089db36543468359170912960b6848b001e1c4c38a86950102089c24387530102122c00787130e2a1a540b682271de6063c05980ad00da014c2528d811b621a341318ca11e4e192414382811b211296040848b001e1c4c38a8695044e121c05980ad094a0a0414384ed087e3632276c06d00a6098c79444a58916003c38987150d2a01fc0408431087f1a343978ca6844f1adc35786250aa505b6245800f0e261c5434a807f0102367c6d1816d1de6369425284ed1b561cbc21f822689db038c7c74227836a01b402982cf013e1d7c3ff88210eba207c3fe8759107e1f2c3ab883d0e9202045ca872f09ce167c341848d044e10b2252c00f00ee40cc6bf826f059e06d4040806d00a602cc24382851ea636ac0fe825f0e5e3cbc21fcca50cda329a03fc48b001e020435b86af0e261c541ef869500fe3d9c3128553087e35fc30b842b9f92326a03fc48b001e1c4c38a869500fe02040718053085641040b684ed0ea616cc2d7868d0aa6139c2da84a489db10ac8208acf0102003c24587130e2a1a540b6807f00da014c04f87570eb220f441f87d90f9613b46c8868d073e23bc2488d1f1b6113b62159041159e01b4029809f0eb220fc3c387630eae20f43ec87490102003c24587130e2a1a540b6807f01c616ec1ac84ec8b771a3465384950e5e16d42d78d9c8857122c00787130e2a1a5403f83df010201b402986b70d5e063c312842b013e06d42a98d9e88570f7c35786b70c4a122c38987150d2a038c3ad88310f8210ac27385b30732154e346843e87330f7c35786b70c4a367c6bf8dab06b71cbc30b8c9e82d301b4029800f20de027c3ad88310f821d6441f87630eae20f43a4826f0102038c8218b8a80ff122c00780810e261c5403f90411ece1a540b68169036a1d4c6c884850d1a0d566d88649194105a6040800f00fe41047b3848b0e261c5434a816d159e01b402986fd013e1d5c3ac875b107a20fc41887490fb21d8c3c387c102d213b41ac835b06aa339c3468ca71942125424886470c7a19e42b990cf07d21b841cc8ebc89db0204036805302fe2e14001800d00c20b84139416da0862e0c5c3866f170905a624587130e2a1a546c88d8f0d1a329c650872f0cf236747d084851b2d01fe1ef848b001e02040b486b70d5e1c4c38a86950c4a206c0b681b5036e10fc3468d9f1afe36ac03f8617090a326c324884e887f329c6508679193901fe05980531afe3d4c03f861704be3dca0b6c00f1036122c38987150d2a02cc040806d01c6014c04f816d0eb620c43be843f071e0c948018d7f08b71a341368a58887f003c40d816d04de01b4029809f07be1abc35b862509161c4c38a86950102116c276843f1b1a360424283590dee3f945b744ed87be1abc35b86251afe410c30b8b8088b7003c40d8081084a10fc4668d80887f01b41318617198910964668d9e82db003c05980ad02d2122c22d8281050a0a1c01383df00da014c04f8757107a1f640b6843f084a122221fc43f088613ae346849088b70f7c35786b70c4a1c4c38a86950ea905b66bf8cc91ea501fe07180b3071e0c940568d7f1ea6)) (q (ReplayFast.packedGroup 6 0x1a546aa8493087d052e0a28ef300be000c07180530296025404e805b090a16cc53984e707220e8c7b68d4b1a8e35346a1803304c605a4030414b828a3bcc001822700be05147b682050846000c0298d471a863f7c23c80c304c633147b9800904850516194819b00be063c7b6800301c602046a38d4f1a9a350c0388475028a3f2c02d41458186014c04f87570eb620f441887490f261df413180c300ee000c071832b0046039414182851a520a1c0528fe705ca050c0a2814b0d1a34fc6a985d51aa10cae03b800300a60cac83d805d1a8200ac019820f00520e846a5432b81c6014c0a18139064a404c120419b83360ca68208f6d01010bb66d286491b1d066e02f818f1eda0f7c35786b70c4a3ee400187130e2a351c6a78d430c2e066c0d8805b1a7e3b1c34a8d5116de1a341be8ccc8337185c03880031a8e098c0618053064e100a0b6c0e30182030c7c890ca81b341bc8158d8e80bf000c81680e30e2e1c5402f80d920820b4c0b683990102122c03c843d08822dec5bb40d980be000c071819b01b201e477984411a9a00940c340d98336063c02f8f6d0006036407180531a9a350c6a7808100e211d403b8ffb05360b4417684f91a82344402d8d5503fe097c05c872f1e5e19b453d419b831e017c00180e300a6066c2d984e7084a108c03c843d0882110c013802507220e8c78c8d4b1a863f7c019847907d61ef43df87c5107a20fc3ff87bb0e7a1e041dd83b90f52000c06c86510bce336c02986fd1ee235141018fa32006004c12f832b065212cc79d442580be038c0cd85b309ce063c7b683df1f72000c0298d431a9e020430b83971ff60fac6a087c503fe097c3ff87810485066e35786b707be18940c7805f0006038c029805b084a108c03c8441004a0e4478c8d551fbe11e439783e511f21f04418875b013e02e40cd8f391a21109602f84251eda000c0718d510eea0202212c00300b6063c7b680c507be3ee40018d431a9e185c017416d8e321c5c0b640818006429202fc05f010202cc8208f6d0733000c06c80e31aa227ac80d40818006017c1cc80811eda354423f8d4c873302cc056800301b2038c24084851aa237140c3864900460a146cc408180be02cc00180e3073227ac04043998006016c0c78f6d08ce02cc056800301b2350c6a7901b00e23fec14d82851a8234440fe80b91969017e001839900be016c167842480bf02cc056800301b2038c27c848500be19246de44259eda031423380b3015a000c06c80531a9a3bcc80d8d4f1ff60a6c14080711a823444143809f0062112c7e2808287333db41cc43fb8c2e35f21ccc0c508ce029c059800301b2014c167839920823dc480d848500b6027c3ab883d0fb242fa1ccc003059e0f7c062846701b21adc35786251a86185c1ce901b090a35541cc8b1c873b000c0298ffb05363504688825f0e750e660018d430c2e0f7c35786b70c4a0b3c062848b08ce014c02d84891aaa1cbc47c809f0eae1d6c41e88310fb21f042ab4355859635f20b6c0750306061c073816d0169066e00180e3018202e40628d671a4a066c6a842279eda35320b6c0d101b606aa0b4c3e3012f3d443a440819eda354202fc00301c635346ca8f95030d016e0dc8f6d1aa900be02980710e8a3e82001c0e30102000c06180c5005e016c8658da91e7242ec7b381691afe089c6d1405b805e000c06280b90182026404b80b7010201b407182d51e9605e41c78d671aca344c039829b016a356c23f8d63073e1f34418877d0cea0cd46ac402f8006031406180c1010205b40178993084a36aa017c16d01c6020400180c301720314017805f05a627ac1aa8db10c92295c0368081000602640b68355018a038c02f82d308920e7406180b9005e27ac6d8839f0f9a20c43e080c10ba20e5c3248db71abe014c02d895507c6057c2748db486ab038c0408003018602e4062802f00be0b4c4f5816d016e0d645c188b116ee1204466906c80bf05b407180810006030c05c80c5005e017c68e8f391b6219245ec41db9b021adc35786251b5e185c64d416d8006030c0b680c50182264c04080e3017200bc86580731b1e40cc1cc8f9882db038c0408003018602e4062802f018222dc537805f20820b4c6ad8d9d088e1cbc23f843702da255c02d8a5c82db3674645815f18f613a46cd407f8d6e1abc1ef86170c4a327c39789d6805f1adc3578da91b6619c41ac88cd17062e1c6e686490cf237145c08ef3090a00bc312405f8102003e81a907e8007000c02f80e308f611e423a81db1235000e007808100fe000c7b3881b02da09b402980590d6e1abc5078a5d14ae19e413886490cde29547768ef30c4905b600780031ece206c03f805f0102038c35b86af06aa0fec0b68d7d04c6297452b867914aa18941ef874120110fee0718f3100050d5622b8d988007017c1aa806d00a601fc0078003208240ac04f8757107a1e4c040902b04da2f645ef866f05d1000e02f835500fe02040368053031e027c3ab87590eb620f441f88310e921d8c3c387cb0efa10ac22d80031b6636bc7798db121460e541fd8dac8007020402f826f086e063c1aa806d06b22e0c0bf800d04e60a347f78ff700be0d54036808106b205fc00180e101c6014c1318f2d21a2017222dc42b00be0d540368053031e027c3ab883d0e9201fc252845b1b65) (ReplayFast.packedGroup 6 0x1c5c38981bd039635942ee8dc90b821cbc659408180b6063c7dc8fa900da1aec35781bd0396052c0408ffb067641fc2ac8d7b1b9a35a414d81691a4d02060408d9c82d3112c05f80371f8d016e001816919de103435786b70c4a05a46a18d4f1a92016c03b82d105361c5c35d871503e6089c19d8461064e0ca20b4c00302d233ec20681691b0236bc30b86af0d6e18940018cfb00b609bc5378db100ee0b44142802305361c6438b86bb0e2a05e419d8227027211846d9815902ba112c0d48d2b136d05a6036805b00ee0b44140828705363fec0da81870656103400181691a010cae06f847f016905a6001847519ea01540b44187836a01b40c34329853609bc194835516e20cac6c4432986522d321aac6171b7e3484195c44b167a19e459f432996ae109c59d42eb86ae0d4c3968ebc830f1abc7dc8fa900b601dc168828500460a04143829b1ff609bc38c87170d761c540f9822708c2061c06b80b5067604e40a0815902c205742d281a91a56260c1938b711b1636246ac85c71366112c86a422781be0e020f9c05b00ee0b44142817903371abc35b8625000633d467f85ad06b6341a0c3c00302d234020bcc0230d761abc35c833b027205040b0851082d3000c67a8d0319e633b41658037089602fc041d0490105016e35b86af00b642940da87531b6236046c88fcb0c9218946d781db0c2e05dc5c84149800633ec1ef907d030d038e20b845e80ff0d5c1a9855b0aaa1cb4032c6450c763af202dc7170e26016c852814900fe035c0b48fcb00ca057407184ff03f2101c2eb406580b6429403f81691f960f7c0a4806502f236c483e8649030f101c6db8d5f0e2e1c4c2ee8db30b82324a0bccfcb07be42947b8835902f2246c397840721b905e61ac8fcb07be11d432488b3170615641048d69107e1d6404f80c9080e3f5a0b4c14902d205c676e8fbf1ebd05a635786b70c4a052406b87190e2e05a46d88d811b5e0bac30b8649172205cc4f38fbf206206920b4c6af0d6e189438b871306b205a46c38dbd0c2a185c3978b6f1b9216bc2d984fb02db129c2f041698e2e1c4c0a585af0b6613ec20e85e082970d643248b9b0e5e27b203fc05b029201fc07183f10292038c0ae80a7029616940fc407f80b6052423380651ee205a47e584811f5201fc6d88d871b7a021404f875b10621df486a900280ff3dc402d814902d23f2c7d484810b16119c032816d1b0236bc03f817082db0d640bc816d212105e64cb8fd682db0d6435786b70c4a3ea4233864904122e4441f8759013e03246ac86171ac505a60a583df08fe05a46d88dc906b21cbc86e41698e261c5c2ee846700ca05a46db8d8d1ad2373421880550192411c10441698ab210dc4668d5f0b821924649414b883a12220a4c0030d6e1abc67a8cfb1a020d643248b830b5a3f2c312868b19fd05160ae853103f1038e0ae8688810b37140648d6480ff36cc0648d5e80b701947b8800319ee365c6a28d7d00aa11d402d815d00fe021404f80e31a8a365c6c88d9d013b156400740859b2e11d46be80550eb61d74418881f0f821ff404e80851b3902760018cf702ba365c23a8d451b221cbc2ac80810b3e168c4ab851d0816366a03fc00319ee05746cb84751afa0154032807f013e0274071cec71b3202fc68c80d9807e403204ec00319ee05746ce808107e21a22040c6b70d5e365431283fb212d01fe0018cf702ba11d46be80551b221d6c3ae8831103e1f043fe808108ea1cbc2ac85a309ce1a2202dcd9708ea35f402a800319ee35140328f711ab6016c03f809f0137032420e8d9880ff11d46be80550eb620c43e0807f010b3f2c2d98d9509ce0e5c1fd83ea80ff1d7440f87fd1ab611d46be8d911b3a1cbc2ac859f0b8201fc84c405b9ab6365c23a8d7d00aa019435b86af00b6027c0648d9903e6120423f83fb1b3a189484b405b88ea35f402a875b10621f0402d808182920e5c1fd83e480b71d7440f87fd0eb220fc3b184751b221cbc2ac805b0b45019603282c7058a3602032c3551b21017e192907f21aa15641938d8c80b7139c042400381c6016c7a0805b01c6020403c8f3300b6000c071805f1eca351202fc0650006351c6a1826301023bcc6a6842300be027404a809b00a63f7c7b98fa281033db402d80e31eca0202032c05f013a025404d805b0006038c7a580651eda350c69f81b31aaa3f2c6a680810c2e0e7202fc05b00be051406c80e31e81051602d80e3018203140a2817902d9036602f807901c6052c0c38025088202cc06c414b80be0194779805b0006014c35b86af1a8635346a38263057e189423c86171f122224803406580f2016c00180e300a60b547a5838f064a3db46a18d3f04ca053c0328749107a1de4166902680bf016c0718f4100be3db40a2c0c30182016c00190371a7d017e7b6805e81b3038c1c6805a80bf017c0018d471a9e350c23a82630006353c038805b200e020202fc5cf00b7000c816805f0006038c029814500f23bcc0a5904101b205a404a809d0362016c24285b30b5e29cc21e84e70722110c7b68d471a9a34fc2e983e31aa21ef476684ea82d33bcc00182270006038c0298f6d1a8e3dc40618479013e1d5c3ad875f107a20c43ff87490fb21f04410816914e600941c883a31a9600cc8574169800611e46a380c30e261c5423e84851aa2))) (q (q (ReplayFast.packedGroup 6 0x3e0068d8100b6367c15f8055000633ec0368d5f035e031c811809f0eae20f43c9826105d21a3420e8db2801b01b402d8003036a0814006805f03823b1c0078d011b0e36946e2805508de032c346809f013b1d5c41e87d902ba0354040cd6103f1003e02d87130e2a003402f8ec70d2a1aec357800f0676027434680811b1102765b48c0706f22cba040d01d0cde0c9c599400f8d761abc6bf8ce5001d01960018cf71a060d64324902880bf1aec357805f1b921cbc19d90d51665017e35d86af013a3634675800f86760c9c02f400d80b60814006800f1b0e36946b28055018e02040e58dc8801f00340e5800e80bf41fc2aa855b0dfa066c80e400f80b6003c14d400d8e26016c10281b500da000c38b800d1a02361c6d28d6500aa031c03280770102372402f807b01c616bc2d985310bc202f43b9881f0eba402c04f40e388ce05f202fcda51aca031c03687190e2e348c0d3805f031a02cc4d689a70b5e19f42da8b128103000c6808d65036a01b423d872f013e2f7c5b6875702e620f43b781dd0b8216fc6e2841b1b8d01960018d010e261c5416e8d9706b60d6403980cd16ce2db41c080b50cde120434a8b68801b016c0068081001e01940718fcb02fd066e322863b162a0bac599417f99ba356435b86af0dfa18946b1861717ae2d945fe807f17ed038e03b8205036a01b400187170e26031c0718cf51fea05fc2d785b30a62178405e8773103e1d7404f8fcb1f5105fe35b86af0e261c5424084870d2a36243128fba81c7031c03b81b500da1c5c389805508ea027c3ab883d0ede038c0be85af0b6602f447e417d80aa01dc059848105020a1c1508f771e52096c6bc40e3836a01b4063805508ea027c3ad88310f82000c07185b309ce3f2c7cd8cfe81c701dc00180b309020a041438f78817b16d4066803f03ba062424d808e80cb162c10281b500da1c6438b81a700be02cc2d785b30b6a139c0328d5920be344c02a80bd013e1d6c4188fcb0f823e6c6b14065836a01b406380651a2e063443882b880cb06d403680550572063423a809f0eb63f5441883970c2e1f041f5400f80b605f4071819b001e06d403680c700aa081423a809f0eb620c43e0809d081a15542ad8ceb08ea015435b86af0dfa18946e183970c2e0fac5b28bfd17ee1b841ab835300c905f600185ad213e341a071c09d1ad102063898205036a01b4001871719f235fc6ae8f8d013a36ac04080e30b5e16cc29885e102fa101c6d186171f3e3eac0b4417d80ee07f40ff8283054235c20b4c0551725038e02a8481090e36a46d18169072e185c7d7408180aa06d40368d1b0176027c3ad88310f82017c0598f9c80bf01dc38c87151eaa0a02006c71300b608140da806d0d6e1abc38a82dd05da02040be805f00e6033405a84670902121c34a8fa90c4a3ef41ac8329030e1d6441f87630f0e038c006820902fd038e066803f00e61c5c38a8273050e038a02fc05b0e320bb438b8715056a069c11383990102016c102805f090216bc2da835480bf016c38987190e2e069c113835916be020402f805506b208140da806d08ce121c104883f0eb205a4194c9971b7d089e38c8715056a081437e8ce31afa356c68c8055031a0ca44cf8975131626b44d385690ab619541b383570e5a1b9a0bec0030297423467b408180b602040be822703e608140a5908b1b190bb6176904316cd0e668398d1682fb05f40cd40819afa05f4040438196be2db438b87131b9216642c88b5d16022d821adcd971b4a1c6438a90b886ab015438c87170e2a0ad40d3832906aa0d6c1ac8b5f0e2e1c545b3842716b21044231435b800641cc676435586b2357468d818d13150ca60da806d1b1e34646ad818d017a0ae60ee89a7133e1dcc2148b10831f1d7404f417d80aa016c10281b500da089c0be83590536003c2ac8d69018e2d9c214809f0eba207c3d9818e853702746d5417d80f6122c0be800e844f1c6438b8715056a069c113835905362d7c2ac90731a4d0a6e6ae8d1b1b5606342ac898e844f34646ad8d9d031a15644cf41f3800633dc2d682b883b70d145b5419b813a36320c7c32720f1061e2348ff281c7038c048414b80aa06d4036808106b2080c0c38759107e1e1c13982870295061e0b48da91ace3734063905282d311a404f80cb019235720a5c03f019a01cc38c87170d5e1c5435c8fc30122069422f80e502b210542008f6281031c4c38b85dd1ab636746cc85590b822f4a02fc5af0ec216ca02dc05b015202bc0d6805f1a92353c6a1807100aa0b2c8528ffb05360a0423a8d411a220a1c01b8081010602ec0de8d3e8103000c677844d0896352c2088d5080bf017c0018cfb081a020202fc0810006017c2068d0080bf020402d81bd0396017c20380030e321c5c2d68d0719e2233467b829b034e1d44676405f80b6072c0de818f01020f7c0d687190e2e1c5481a8169053611840d3805f029505a6036816906b2422c2188d691b9a11d43248209019220fc3ac88b3013d052e83f814b02e6260a0bcc54b0bc105a638987170bba36646ad8d571b3a17045a48c9706f22df20a5cb1b1632109c58b408180b602046d88d811b5e185c35786b70c4a1c6438b81bd212a357c2ac81db0c923644537829b031a069c4e840818102016c0e5841d03350206357805b0d6e18940408fe51b8a) (ReplayFast.packedGroup 6 0xf8a0c3c02d031a061a19bc01107c90cc619b83310d8516c624085b08c8b124c79087490f8e1912323c21104711916030800707c50ace1d083f8855f0acc39282ae8c7b011c06782ad033f067c046463b81560e1a30ac3a7074a1b0a252c4a50f11058e06a81631f05184e1dc843f0b9118460a190868c1f04ec378833a8c173eac1f240839ff20182035c06b0105180e02a8f2e880701542014317809a0c5a017c471005d180602b8f728bff044476545fd80de40fa2fdc0c5091d175623690668ba30b04174439f80e20e7a2e7c47b172916ee02b90028b731bfc7ed45ad88d6433a2d1c705158d158e37f8f0080c3014c030405d80a60172031c05300c51586380864a8abf1c0c2b0455d8e0615722adc6c70bfd155e363860084830154120427580de09d20bdc06d02f50f9e02b83e687cb015c1f2442f80e210ba1f1c05707c50fae02b83ea87d3015c1f4424580aa0912124c0550491090e02a8242848f0154123442d80e210b218ac6cb0629134e36484d289a31b2426844cf8d92133a13cc06f04f110ce038843286bb1c141ae45558e06158a2a9c7030abd13e63818eb686c31c141b0435f8e0a0d7a266c6c9099909de037827689db3acc4d444eb8d8e180a272c6c70bf5138e36385fc89c320e441544df90721e8a26ec839101d0e76422839c896721143b340139062004a252c8310eed124e41e909c88b720f43e444578f721eba224c7b90f41111e3dc879088831ee43b6443f900e201221ec8070ff110ee40387f0886f201c3f44431900e1daa215c825103110a641287d6884b2094408435390a20d4a20dc851102910463db882288171edc3ef44018ffe20821fdc81f0ff90fc640f87728777213438843b990961c421cec8430e210e66420871087032124388435b908e1c421abc82f0d4d0d5641686a686a7209c35340138e7e004a0c3c0c100a6061a194c359036a0b1c1bf413d80aa04f20f4c58503d10c8e381903c86431ba478a427f80ee09fa13ec07704f9024e0398092812301cc048431f8da60c7a18ec6d306410c6e03c843a850b01dc14242ed8da2137a047c073011d0236039808c85d71b3c30542dd8da2139215cc6d109c10a8636884dc85371b4427142838da60c72140c6d3064509ce369831a830301d40c0418580ea061204dc4230135000e0018d06844f000c68242098006340a103c0031a0108160018cfe83e7000c67c41dd800633da0d1c00319e906860018cf08337000c67641879a6601720bfc1bd02ae3cfa0bec8250f1d052e0de815d027105160d187270341038e335845e817f07042d940bd8ffe1ed204fc26104ca37da04ec595156d026e7ac800c80ff1edc3e9406580863bd202dc0412061003e24e845e801b3db40069041214a016c007800302e233ea02dc00f02e2016c007800d2082000c67c8d010e261c540f98ec70d2a019202dc00f001a410438c8715159e016c04d80e3013a01fc15b409d81b63dd204dc35905a606d48208f710006340423a81f30c9207047638b83116a082427c883f19fe1d6440e8397030e000c68180bf19da192445a847501b60b4c38b86ab0d720bbc17a82870d0e09dc33f878b0c1a1ffc12987d10032009c2178443088a023c67e819d0c66104c26f83dc80b7003c0069041000633dc02d807f807e3d7a02dc00d001e000c8208cf701c6036c16987190e2a35b2007c05b017a016c6d8800d2082364400786491b3e1c4c38a8695207636ca02dc00d2082016c6cb835916da2d9c3378679013a2da202dc00d00b6107403f4085841a08e203fc00d001e410484687130e2a1a5437e8d8f19c636643468c0717fe2f6c03f8b68801f0034001800f19f605fc0078db1001a41046c88649000633ec6af87170e261c546d9841f082e36d42f0845f1b5a171c2228c2a801f0034001809b1a0205fc007809b028a000c680800d2082365c0da8acf05a63dc40a48dc5010a11bc04f817d0295051602b81451b79052e06b82d30eb220fc3c3819a8137003402d814b211a410404d8d5a8297003402d817f0295066e82a903e82ff1a4c0a4414b801a41047b8800f00b606d4567814b06b205240bf840d030f3ee404f8649116505fe06b82d30eb220fc3c382ef050e40fc0bec1fd0c5e094a0a5d041159e366423a814b081a36520a5c057072e027c3ab875b107a20c43ec87c102921a1c7a7414981ae017e16982f480b7000c820814a801f00348208f7100061abc35c8753001e33ec6d88d911abe36dc06b84730ab22b3c32488eb029236bc1cf87cd0f9620c441f87c10eb2027c05d8d1d007e019c0b08db50a2213a4474400f801a41040078dc91b2e0d643978b6c801f00348208ce1211a3672006c00d001e000c0b88cee801f003402d805f001e351c35b86af0e261c5434a8d510d1a3dfc312814583963f2a04ec62f16c9017e02d800d1a8e34fc0638d490362350c02a8d4f00e2081435d86af1aaa3e1c04f87570eb620f441887930efa0cec80c832705d22c541038b32801f000c20e8cee801b016c00187130e2a01b40068cfb1b6236046cf8055057e003c0e7902300be070476385d10d2a032c3468145013a061a0a2cd810d6e1abc7e586251b5e154c30b817716dd038e0218f5e80bf1aec357833b00be02f6001841d19f5017e0018cfb01aa1c5c38981bd02ba04fc0fc81450bad)) (q (ReplayFast.packedGroup 6 0x1b5c75448a98de21442453c30302160c72452c3750cd6022c15a48a387820f4c014489b80e601dc3348231056d22562a38efc911f0ed415c48898fc21fb4279487b8af203f42dc487989363b6243bc22109d5137e32984de90eb153c77e4871872e3d3242dc5370f6d15262a48efc8a6714cc3db4859886e133242bc4271d5921562c384608eaf19843ab48518a8a0bb2427c65311291e7e212879e909b15f429487a0909738ec0c68e009093212410f8225110d212643f82211145211e2f384e28eaf195446a46fd8962133a31dc63b0dfa216c08088648dfb03f407d889a8c77216443680ff10e916e62578519099d137e2f38271084e1582196c073003a005403a86fd02890496039807700ea385c72d828d1cb900d609280350c7622bc00e80a9027205040558387119602b405480a10a761edc39a87330b5e07dc26f832d10f621e4337887689bf01e403b80751cc239ac7368e6f1cae16fc32488f486bb14ec3db432d82e622fa0c3c381084a139201ac035024b22bc42388a480d31c141b3835c806b229431d8873015202ac1c380690c7622bc45f836905fa159c00e80a9027201e4039807502e6386c735835f0f561f9442581250afa15fc01a88bb117203dc258844d09a1049603980751c3602a405081f71182395c0c98e3702b604540c388ba80d30074054813900d214e40a0406980d222fa05cce49032238ba034c0a9003a050409287a10c7622bc0558387114a00d600e80a90272050c423887302e615bc1b486dd05fa01e4039806900ee01d43ab835f1c6e398470d87ab0f5a00d40c984df087a395c19688bb10ae3b7416284b11bc6154c46780b920e211cc2ce8f22830f15a40398075096214842678e5903263872092c0a901560e1c092818710960dc444986551189061e054801d0272049438f85b8824b049438d8186824b01e4006863b024a007405481390e5219342dcc5b9022a212a2dcc8bf02fe03dc31d88af114a21cc362870506d215bc45d84b10b7221243c545b98bb6233c2c583790b71049600e80150da61b440924187830e230439b8845919e231c33788c4830f0074054813902b205fc31d88af108a045445288bf0286061c423c379119d061e039884702ee05cc43a85211cf238bc6fd8345030d211e2da8075109239b2422c899015200740a0863b002a049425b82a101ee22bc422834111512116362856906820bec1b2870500e601dc437817307920f3c45388ad0cba0ee41ad8431106e065c18a807d043a0adc447463b915e00740548139028201cc03a8845108e214431d884d0e3a1c7c427463b815218ea428c07300ea1c8c392884f834e05fc0d4484d80f2003477f807700ea212c36983730e5221342c38849117222fc46284271d363a8c1ac8e72909b01cc03a858103d6069a425c8a506822262424c8c10a4222ea423c01d015204e4422814110921c7c4234849803a02a409c8845028201cc03a884b02fe21240d4484b803a02a409c8845028201cc03a81a710931c74423c7b711952116039807502b6057c0a2484389c221523c5c78b06b521063dc84cc907f1b147548835107b20341ce869d09c520e60c88e2090630b5c10a8252905f0b4c78e4801809202421aec65504e20e643d3835c8b971fd440085ca905b01bc15e902e90571ef41ba808e904f11d41cb861707d5209630b83e890470b2c0dc8fb4904316f42d041bf81b606fc05a481f804a1ffc758811e903b195c3e9481b93f620ca1d6c4bd0a120eb4361481987da00a23b5c5810a5212dc3b545578bce155a40ac44b088a382a408c0dd019e3842407c4110f19201e03b82d9016903ce0798f18900b013c01447ff8be21ff637786c28ff30af4100828904e90ba634682e88fe3070c076814085ef0bfc1b9828285e30bdc05282f08fd3161c04581aa8fbf19cc57547d78fce10943e9c5e509c51c262578515099d1c1e38687090e0e1f462f28f3a8f97043414147c98afa1ca2093c57d05410486093801702411f063598efc8f7b034c04847bb8d7e0baa3dcc43707711ede3748efc8f6b16442b485ca8f671f8c40684e50d4213323d7c23106391ea625b82b88f470f3c16e416d8e6e05b23d0c4b705d91e7617f831e8f2714f4150479187aa0baa3c7c4310771157e2c8855e8f171f942674787876a13923b3c5ef0bda00a22e6c521099e133407b83b5035611940e7848b0b9907b62b5876683cb07b40f280b48f03043c176477d8202065a3bcc53d0bad1dde1cc82fb0f4e0d823baccb91d511dce17d83608edb0464140476b82320bb23b3c4b10aa91d8e02a87c51f5a3cd47da800904851d8603980cf01691d7e024808e870b0d641c2475d8f2a29cc1d181fa812f0f9404b806086ff0b0481780bd06fd1d6e2c081aa8eb300cc1f2809720e11d5e7358e47032238b23aac1c303051d4e33584628bbf152c2ecc5df0e3a17623a8c139028213ec0b3474b846e0dcc11b823906020a0a3a0c06d00aa0b2c0da8f368e7f06f40fc473d8bea1b0a39dc3ad07561b0a396c11f0e570dcc13947118afe117a37ec1230b0a069a37bc4e10fee1572373c1ff20f63cf412046b985fe09ca355c0df21011a9e24383f88d171e7418a46898e9e102c24a44a5802e019a0ecc1d90ee23fe48384229840209d425282288ceb14ac25b8f168ce3171c247464b8726) (q (ReplayFast.packedGroup 6 0x27de112822313ed1ba629686e89acb08945534d5d8dde17cc3614c2f8b3216446404b038d7a1acc6ae497d985e25f42b78b02985f15a42ba897a984f30bc2b48573184d325e1a0834d123d30be617856d192d358e1a5834d12092e966b18ba50ada2f4a6b1c5690ae62e8a6b0cebb1d5127d611289f49abf267c2b489a09abb093431247758d8a1dd26adc56f0aea2f4a6aacd5517d1356637686c29a7f194469f4d57868e2b4a6aac5751355354e6a989bd0ae627826a9c57b0aea30b26a8cd51174a15ec4d04d518ae615d44cc4b41968215a45a1429f853e22b26a7c34b1435216642c88129a9b12bc63c4d4b844a088c4f84d299a5225e269ac36d1a6934ce2bc8d329a930dac1128ee49a8f197c5514d458cba0edc4204d438ad615c45e94d41876e1eca60fc56b0aee15c460f4ced95de33b46044d3f8caa2a7a69ec34b144534be2bf8d2e9a77129c2ef4d3987020d6c2128837062a1a8c2714d059a0a204a69bc0af03e1210636488409a6b0dac4ba4d338ae2268266fccdf062934c61a489129a5f12842eb4d2d808e024a477c3af11dd31f628b852118f934ae1db8a589a530dbc53f4d2786b6137452c4d2586d62a5a691c4dd0aad270e224831493672ed42ba899a935f26cc69189af0ae6270a691c5750af630324d9c5770ae215e44d94d21808e023a68ec9b11a39347e4e6857b182934765cf857b133533ae5df8ceb15b9346e1118a2a9a33194c68bc651174d34561a58a2098ef31dc5744d138ca6194461a4d1181a6023a683c6530ca226d2682c43709a5340e1a08b329a032b4c1a28a0099ff0d2c50c4cfd894e175a3dcc7b909a533ee41a85171d5133e638085e70ca233de77184e299eb10644e84cf394e611f42324cf1804a29ca677c36516d533b61a58a2c99d70d045904ce986822c92673c4bd005130c624589d08b9b161c41a883b0fc610fc2e64b0f961e30c2374c6e90a213396405855a99c710dc4094cdd99ba2bb2670c5350a21337e35284ce99bb0db44d54cd38bca195c0c34c6999a631a266dc0df05e933661b689a899a719cc6304c638cde19e46314c418b2216546204ccd897e1b0a664c4130bad32d61a28a269967006c11d45dd8e6e1772354c6a90e511dce1b2877298cf19b46334ca78a2e133c21b883b115932961ff8464994320ec754423387b208cc1754c9f8d8a1b2457e4c9d87960baa64dc6ff073a20d44564c8b8696259a63bcc010696289a61cc8351d5130c656a8c2b86d225e25cec4050c4a18e24a0c51b12811dde1b287050eed2c3e1b2836d13152c2e5878b0b0c9e2c32587c6570ca22c3a4abc0c512ad23562c088d48ea3072c3a8474588ee1d12174c0cb05d1208e02a8822904311b44104385858e0e12017c0c5005d2e2e32b8b8a8aaf19442ab4b1186d22c4239fc0db0e7d231e36888c6904b11e441241bf85aa06fa58bc0df20ad157e2b4855e82e33db40b845fd858e17f22eac0c90ba9174606385d0873f11c41cf45cf8372173a2ddc2c90b751e4e2be8792956f013c58b442d88d210b20e3c1c7156d2e6e0e3818093a3161c4e848ed837a23b23e5c3730f951c262b887089057034c41540f5838e03d2356c61b0d5909f616c827c91370dc444d45338e6a14ca427c661109d18760af861c9733185c1214b978e461c6c3bc4b95890a1e525c9c48d0b912e46365870506ca0e025c5c22309c514fe29f8efc970f14ac1504b858442197c3e94b8385a6095a5c0c023002e08ea0cfc0cf033d2df6106825496f7195c2724245812e0912121c097048523ae10188ea96eb0d9448b4b7196b60da44cd4b6f86d226724d8c56b1361155e1db8556941f283c5b786590cae30c25b7ca0f197e197461d4a0f8c9e194c3288c32936315e42bb89b0817302e47364839941e20e472c4b578afa0bb2370c6e50db61b846674b4d81be036c2ec4b3f81ae0bd259ecc65076e30e21c5c50307152cee2e38494963b07fc1658240963301040728159023d2c5e14b86091627083c11c4b118ade3c32580c6c30c2a2b3e2f98028958f15c4290883e885b0e54222842c84ff085413f4abb85960c9c20140f581ea3c6255bc4850b5d265e1b8899694f7036c0f881f905de0bd44f5c58106ea1cdc4f54a6f80f20ce41998f130d860ec401446b7841a0962356c6b10d5a1adc35e8f1305a6094a536c0490119297628c851d0a3e316a3a2c06d00ae13a40db87450c95296632e84e4931f185c4c74a558b060a6a50bc56b09621332416d03920a220b2508c4c10d85283e0c9818b1c3927ee35e829a8e8f1d1c75449ed8406180a162c2c51f991b9e12f86e693d719943944207806e01aa04dc09b040d1bf62b586fc93d3179c32884e293cf160c3d049d780160faa4e8c66b011611924dbc9b71bba373c0c68dda936f26dc6e981911bc126de0c9818b1ba1025e0088005012d21de32f88768eb30e4c3ac425b84b6097c6fc47e986ea1fa24cbc66904621eec13942438c02090a4c9c1ff131f0b341214957891e020e04187dc9237006c01080271d620ae247ec6211e390a7610a829d04fd23e61d1831a91eb06c47a348f39e260942477c3b10d8523b60ab813a91d70b1412448e98a6231fc2eb48d586ea069c3ad80e71e31233e129801f0169233641a880d09c9231e25b88c18de21b0a45bc5431e2d22ce2f384e4915b) (ReplayFast.packedGroup 6 0x19061d18c1e845319041144f41963e0d0456d4f3d8dda0fd43124f3b822a0a0279cc46909213cde730802902060a0a799c57d094e1cdc3bc4ca7895e329a798c657107f1b1c41f86990d2e33da797c1150a8a0ae2770c11905ed210e4218ee09d031b4c7404f2d8b061192794ceb105413c9e1b4839c9b073b7c6c14ef99df2154a792ccc10cba30f22f4c0530bd121f603b8073055e21f2791c4770c953c5603b82d701693c46238839707c52e6e0768b9a88b3034c23e8459011e006c18d45f981860182114c5f904513c3e23c81ff1dd91e062c28780972715cc5c9432382e60c8a428c58510a13c3617d836506bd076606081d89a4f179432e8d269e030be41a94ef593f60baa723c23b047236961b88f0685d30b0c1744385836a0e123a9c08b0ea534d61b98e469a6716146d2400f8b06003a4d9cd33136534a669a8d28846719ac11948b38ca222ca3c8c6670f2123b607288ec8a9b1bac2a6481f804e207a1bfc1b106fd3bb630b860b131d20f6363883c9d9f15b41ad4e978db6147c7544e8786e21ca26d7c83502e636ba741c54116ad371625386948ed315bc25880fd099e1da4588481b903622b26c7c5910ac535e603a80731af1355e039807908c5333672e8ccc819b033404848d38ad615dc4694cbf997e2b8a19fcdc5067e355a620c33b025a0e320e6c1cd07190cb62c28d7d021e0cb20ddc1bb1e3130be6178c4119290ece25e83b2990f1bc46c746e18dc2321a71bcd631c6d39b608781eb0a82176c0a280f505d9247e11a8e6c868f247c50483471209247e1a7891e99ff33fc56d4e8185fe1ffa4fcc2710525066e0f989f9033538ae1e384b90535388e7118e87051a3a026bcc0a1015235e2714c0791d9d38967128e971c560a3c7454e259c4a0a241488e289c4b38941468e829dc7070c09d4ed99e360b5417749f9847a27e414681dc9d9f0e8c0144ecd85b20a12765c64904e93b1e539800c9d831b041414ebb8676072409d4d998d9e23043678ccd1b3137860518de0993f1b2c64f4e6d86e639b275bc2db04a5358e6b18917069e28026edcf0905fe183a460c2ff118135366ed8d4d18a139b67618e611cd93ace3778e5d0d853ab65b6827118053a8e56f8e9b8696287273ccd4f15b939be07886c29cdb041c1414ccd8de23332735c107005139861808303005139761828e5c8a03140427b86c29cbb0c1c0144e5b96d60de45984c418b2a31e24a7cc41129d395e2c68bde9c93229c18e8301005138b60f28ae29c3738b470d44bf8de212fc18386c282131614758802902120bb242ac08b10a9391e086828098971b0419d4953927230241a68aee8eef1b2c3bb494f98861664625494d929a254c2cc894e9c6f2bb45158349126d38be5988a2b068624da074c0e901d61b0a6bfc34912711d4e2c387529a2b07e40a248d5869628a20f2cd1517d1021e0f280b5010e2352643c6d9190d34064008d7f15d920064008d009c5b38b428b8e2d0a4a24a23aecbbb0a2e2f2a21aced90eba10d476f4e2d9762147c4934e21896215ac6c54e1b977e2f3c28c893684df09bc70d4e1d82c6108270dc4230ac137ee49c834f1459367e2588d9e9bef152c0b64de38a6205b26c5cd8b0731378605385b28a9b1cd42a68efc8a931cd42a44ddd9bba15ac2b68c149bbb31442bb8c2482f3126c0bc4ddb896212d46244c458a3631125a4c56b1691214608788509ba715a45ee4dd18dda1b0c567c5f1159d003e33183c9001d37366ae80289b970d3c4964dc987860a6a6e3c6a50aa5370607b8dc09aaf355c48b4dc5867e2bb26e1c5131b830ed416e4dbf8ca2211a6dec52b0f4136ee1da8d729a07340c5774557876e34142ab4db9897a1ffa6dbc65f0ca22b2a674cce915c120b615e882c9a471b1c3808d22908f3aa475d88469b6b149428b894e9b5720343f188471b56133a6d9c7ed106536c667185569b5f1fd42a949f5844627d2629c5710ad2314a6d6c63717e136ae07b821d063936a610e827295832b0432786550ca22b0a6bacd7515dd02762c8809c9b4b043c2a382ec929b16442ca894c9ad716446b54da38e023b8c4594c4f8ae215a46274c4d8ae215a46264b05879235ca24bc497160936862688ce31165348e691835a99f31b1c67c4a17876e285c67184ea9b3f12bc5e14d9d8cce32726cdc64f0caa2a926ccc4bd1d85365e1a78924923f0d1448f4d9585c2286a6c9c525125936461708a1e9b1f12f43614d8d88fa1e526c5c7f30aa5362629d892a9b0f0f2c22f4c1f890a0c6a605cc1f1815303625884f8981730342b9856918153036606856d1895210634d88408ffb1b3c2f587fc9b0b0f141754d839de614426c0c8011aff2cc419e8a2a90030d2c1a08a0883d3161408781e9100206a2196c0a1015207e41964d7d80ea01cc0d44d7b8dba1b6c5914d7983f2069a6bbc7030e02328a5ecc7030e022f6264bc5730ad22cd219fcc9716620cfc49b4cf399e6118a5c3c4b7170d35d61b58aa8955b2ab432986550c9e2aba6b9c585021e35c62a282dc9adb194c32a8a949ad716545e1452d896e14b41504cbf97d20d045934c3b969215b459b4aa397fe196c5514ac98b2a3c3a556caad187619845644aad8cb2196c55646e9896e1ba2560ccbf0cb6195c5604cbf997e197c5644d69808a02324e9c5750ad2274a6b3c36b1541)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6240c041c7816e421c7ac907104ca38040158e03041a38a202cc05901b61e5c09881670286037c70880b717360ff47068fa10f8e1d3c8438f5920e20994700802b1c0618240e34b9b81be384406d8dff016e029c0518e0b102a41ac3a7840b091e16d42e085ab1c292cfe0d882c1092523d60d8806f058e063c47a905b03120ca40c08dfc93db01bc1638fb48f2f1e5c237880f880a3842402c46f1c211f562028e0c880f11bc70884070f2f11e4706468184da1ab4703467b8c2a2012338cd0f1a163d5402e8e010056083401980290c2a382a2cbc14302aa4134709415d8192015c23480710b2e381c161815d05ce3ed2305ce1302c241322cbc0c9072e11a420b88150b2e19ec0d881af1c1237f40b08e130ce21f747d68f1107ca139c305467b882e382c06b80c9072e015c23480710cf60f947d687dd1f6a37b415d90648cf7105c40a856101920e5c02b846900e219c43ed87d907c2124c33d842e8b2f165c70a8417102a035c0648469083e019c70980170ce21f747d68f1109ce19fe0e5813a8b2f105c40a80c908d2170424787dd1f5a165c788415d88d20e5c7d683e51e22139c0ae81b1035e38246fe860b8fe20cd4252c6171c050576161805700e211a406484930fb2107c06484691c2619c420b881481ab381c13480cb05861a3441882e505123812005c00b092902061cd80d502ba105c0de83df1a1e342c0408e0700ca3d7c7008015094a02cc53d44a596ee2a4c70181ff02963812040c479094a03540ae84171c160e4c1f18fad0fba06f434680cb0101129627381bd01aa0574252813a8b2f13a42b0c41f1c2511560628060838f0834723400b88f216b47d083e90016383c2cb81c71c29106e1648275101e19fa20ac4851f21104603789ec87e3098c6e782e985d20e6e20e8e1085d309841a1879705d10d0e30b84791f5a3ffc1f28011131d0b9e0d681af05173cac6fe41c78d1a032c235828b07ca3eb43ee84950b6a071c6fe81b51ece3822145c3911dbd002e1cb8e0f0726382c003800b05861a34065846b00ae3c84861840b0822110c24a828b0cfe1a0430686171c060b9c3208e1485cf032c3468495058616f43978e131c12105416d8dcf1e3a17a41348e00851715cc1cb83930736002c065846b00ae3424686865308aa1f54214841b0702158414582e683c31f64064806502c2384c59d8687167d052e20b8e0b081a10747068e310c2e0e4c305806f059a185c2dd8479064a052c6ff84171c160e4c02a8343083a107c7088e1307ca171c06487c31f5a0fc47da81e1036606bc0c48e15173637f279cc46f018a09b43468689210d3a6e1398f0716eb012c08f44fd96ea13f453f450997c214845db44fd96ea0d9c56a44f589fa13d436145038a0614247894e559cb63022727cbc117d614846044e3b977e26ac0808aec96eb0dac1b28a8c889b2dd44904445888a393c2268e10888b11442228e0e810703140418dec994318bc6f346cf8d9e1b4c106823a887713cc21d8ca0967711ac59d4e35809e0f72713c4451bda192470fc7db07c210ba70cc3250b7537b62228f389bcf20c441782b69baf079c2ed48e591ca24126acc5710aea25aa472ca2103aa259a46eca011a96288a46cc4b71ab122fe2c081eb1bed224608c88be911b224444b8367111922fe1b985851af922e645c85170a42239245cc8d90a36237245ac4af0a2e133a457c6671bad224e25880fd099d21ce45f8873112622d44578271118922d645c807900e601dc03a807d1c4e38642138173116920e641c8f609bb314f40b64dd78b060f546ab4dd5879e2e1a46dc57d0a7a1e8a458c7030e0a22c2469c3c91aad22461b2836b1121213e00a801f04751d5e3ab884f1529234646988db0ada2342438c71d0e3e35e2425c07300ee1c6c38f82b68523212c71a41919c3e39540c88e3a851f02ac054838c82df11c4438416b82d605bc7a6428d85220a346ea82891bb10a36146828f1bd135863248dec9abf3eb41f242919bae379c1488df493f7160c1ea89fb0f21356e38086530af60e72649cd61116527864e6857113c12c1e2ba8571138927766ad8d5e93a7274c4ee856f19252afe1b7857507392a0e1db88b294bf41dc1744a059d362f3a4fbca05160e0884541421f93ee2afc10f8a5e9f2f04c4680480b901613923afc45d0ebd061e2f281869b4719446d148e98b4a23a24c0c9cd01fe26027c9c4a903de1782197c6251f260cbc3614f95844227a27c9c2db11e53e461d78a729f1f03a40144f8d8da20cec0e48e6f118e04ea4fcc36713f11ece3d98c38812701140494f8b860209ca666cccd00512fde5508bf704e22d927c4cf5504d20b8a7c3c54105b93e0e3918727056903362c28f28807f00fc06647bd808e1ef27bdcec7074600327bcc84d0afa14a47bbc04d05413dd62c2829a8e2312843884f73864e0b2c1234c4b8d66312a7b8c20d066a0b6c1284b9988f22e627b7c58305b93da62eb80dd0bb53d8e364857907393d867098e39031a38f20ffce0b1c06383423c81ff07263bb27aac0311ea93d66018907085c741dc1714f5584d201727a9c39708e20f927a7c53d16ad3d2e17e835e9c6311bc23c8e309d8b072c762414b8296005c7af4f47842a0b5c1284ee39e3e010c0528066983f03b4771476389060ea41fc46038ec60f9400580110c05) (ReplayFast.packedGroup 6 0x41ac3a7840b0bf6110c21c43e19c16144c062848b1c1a108402b84e90102192c6ff8fad03663ed210bc3e11a1e342c2818e15042e086427a8e130b7a085470283ff1c163bcc252c46f0916383c22282750c920e5470f43e1804e0fe43b18467090e383c70a83e11c0608547028649081210341ff8e131b9e382c40a85bd072a387c2fd43e1890e38542338409081a0ffc7098dcf1c1620542de8395006617ec4ab87db04be0f84700842f041e19247024419860a2c0c6ae440188de11e423a8e111c1a383c03c832a86fb11bc4f7432f840601bc0628265064e1d0409e8dfd1ffe208c70a80ed0b2e421a179c2d1162d0a2e13185f884ef183430b88311c05035e2e081b31c1a11ac06b860d0c2e380c20f882f1c2638042d08f610ce6175206bc5c1036638341c9846b018a03241f28fad0fba175420f8e130b4219dc3a2828a80a3382c706839308d6015c03c80c50192121413b8dff00a2035c1fe8b7715260b547018e051c12185c0d88d5f13d9014603c848504ee37fc7068e0b1a1e342c6e782f30c1a185c701882f05a601445c1825300463e4453742f388d603140a7875884ef383423580c50192020406d8dcf16ee380c30b82cd1f4909d6062848b1c1e1114234848e835b03040a8907080c702046e78e0304ca380c30680811b9e11e40aa80631ee6264c1628e091c02381416a8b1680c71e0c7ae87c70e920f94003806282bf057c7f8413f88f204fc0dc81b31c1237fc16a81ad0c1a09d20d6c2d508f206b413ac0db018a03246878d0b14f60bd40af86871c2613a42de874307d106b630b8e0302ef0cd45c1413f818a11e402b82c900de124c3a48177027e185c701882f1c0200c459d8060827f01bc164847902ee015c062902f1e6a3c843e384930e9203247be85ad07d2001c27390711676050c7018e19027d05de02b80c51e421f1c24987490192343c3068f7d0b5a0fa400384e720e2050c09d813f0046005c18380f104d61ff4700823917020a94783402f85a60bcc14386ad08d60f7c6878d0b090a04bc7078fa10f7e1f147e883e10802095c30f81ad1c0a0b24324839f005e1a1413b837d02ee38246fe80f5065d06b62428e0f1f421f1c3a780c5052e380401881ac84af20c41298e0503fa070e1648eca825f0314064860d025e373c30b8e0305a620bc41888cf04a60bcc7008e05090a07f414380311c1e0b2432482750f123fe40d6c26b00c104be06480811bfe34240ae8e0f090a2ddc25240c988323844064846d03963852064c4191c2204bc062c0c50192095a097c1c31c1a04bc2068dce825f06b40978e0305963e220d6c1c31c1a3e740d68f2387fe382a0d6cf9f025e380c02a81ad20d61d2479184929f3b070c2048e0c838710647088fa31b9e04bc7018055037a37fc064846b038637f403681ad039238241658fb51ff23eb47ce861720e2001c1f24fa584ca090a7d1c4191c2211ac0e18dfd00da06b40978e0300aa06f46ff80c9039238241658fb51f5a072c70a841f1c2613a44124419883210746e7441988323e260e48e08883304bc70181ad0596070c0e581bd1bfa38546ff806d01823e747c4876f08313e260978e0300aa06b424984770fa910660ef85bf0832384a58bc297162d3c8e03681c31bf9158606380c304af37fc0408dce8267030c1608f89050e0a2413f8e04825f095c0de8dff0266373c097812d0ac22412099c1bd1bfe053c09981bd1bfe030402981cb1c2a07247048257035a01747fc8f231e8e381423d89ec9e47095c0968904826702bc0548d0f1a1600c40198e011c16083412982510dde0ccc099867a941b1884129468391fa3802167c46d0bd104be12b80a3015e09447a38019081a019c7068e050392070c0e5812f02c238246fe8e151c260d642748a0c84af06b405180af0392072c0de8e091c2a37fc34182cf1e46095c128801900ce058470985bf08f61cbc20b86211c1616847064f238d060b3c051812d00ce010c70082671f32381a341c1bd1bfe3e746e7856182a61582167c0af1b9e0b3c78e81fe859f373c02981ad014602bc30686210c3e383423c81c90386072c0de8e091bfa38546ff82cf0e5e01b40608759208a40bc7058fd108021a0c3438f2304a23d1c0fe8e050bfa0a1c17082f31c0d3c8e0548d0f1a1609341358333026619ec70045a189d23c8c2d087c387f61f0a7cfce1302a206f46ff4f9d837a053c6ff4f9b852e0bca7ccc39b082e382c19c83331a1e342c35686c3010237fc19a8e091e9a0c940648f99010237fc06483390666343c68586ad0d8603c419a8e09064a035c169883104a6381400c840d1c62019c7068143025a015c47a4f998c1a1884706805708d60e4c16783e50f863eb482d8fb5070601b43978dfd01ea385259dc82f03ff09ac7004149810237fc06483df083e105c7098e0b03fe3d8459d86870d1a05247034f61807a0e4c064846b00ae1f742058fad0c960f9427384e90c1a385441881cb1c0a01bc10082c900263c840708f4d02813d661cb83e4810310340408e0c9df716cc70a40cb9eb2032c03782bb09ce18341fa8e0d00ae3bea7acc47907ea38327a6c1b11e570cd4704480581be2012718cd0f1a1611a4235846d1c1e383470a85030ec5343630683e89a1301e4707841d1c222e6e206815d1c190ff606b80b483b301b40008dfd03b2)) (q (ReplayFast.packedGroup 6 0x6de0dc8f2a835b085c50641898192121c0c482d300ba233a0c4c4871c0e062428583f8831303141c883a10752382c7078469106238143468e268183053c060832500a6004406481891c0e0b4c20088f48313053c0c4418f9e3a38020c4c3250ac2014c00880c90f2e23d202ec0db1bfe053c5c1882f1c0200c406d8dff01be384402980b7014a3d34135805d1ff2094c4188e311c0a27b4795417b806202dc0d680611bfe09a406d8e0680ab098c15f8561002203247fc8fff210e434402a417780a63abc35b8e051c0201bc16380311ed505a63558e1082971e1406482db02d23814324814b1c1a188447e8e010ff2381c129801f042e0cac708416988ea20c47a8860d0c423d64706414b8f0a19240a587f91ee238020a5c475072e3d4470381770c1a0f92078c39708ea3d441f286171c06183478884e700ae1e140388011019203c470286490296381c169825303fa09e41ac815f9e3237f20a5c785002203242b087f909262cfc70081b9036a37fc78e8e151bfa02cc09d875503d616aa078c39708ea3d4413b83e481db121476a40e18c1a275a04cc3871c11025623f8e1080c71024709405584c60a2c00282408023018c0088e0705aa0b441698e091c0a380c04c877b00aa183419388ea80ab02643bd80630022381c1698e0305aa38241688e0500aa383419385ba80ab018c0088e0705a6380c02a809501da37f40368503013217e482280c5101d02660768dfd00c6004470382d51c120b44702835905a6380c10180b30a0600947e882790c9205a2008c0ed1bfa018c0088e0305b6382416b8e0506b202646e7826d141502660768dfd00c6004470182db1c120b5c70283590ac202940368017004602046ff8a0b081a019c706812900ae11e412a837f068a18c45b540118022098c1f880bd1b9d00462b080991c2a11ec0088dcf05d202f62068e0c8023025402a80ed1bfa01b42818fb51f5a40bc79a80c9017a383430b898f08060044002832507d62e247b540bd812a03b46fe806d0a0617a40198f2281331e5c02a8561012a018c0768dfd00da03c40778503004a40bc3cc8f350132382405e8dcf010237fc2e8868d073502f604a80ed1bfa01b428180630166009405e8e0d0c2e2aea05ec50b07f21834662409981660b647028203131e0264706409580c602cc0768dfd01e203bc2818025003a02540db81af036a38546ff8e09010206fc16d8dcf1c0e380c13180991732383204ccd0f1a16142c30c83f880c7018c04c8cf11c1d026606480991c1202f409a838e817b057c706847501c200740648063016a02dc04c8e09017a380c0768dfd0a0600941fc860d02963bea0afc0bd1c06185c0af416994e6383a0afc0e1003a032403180b5016e02f470180ed1bfa140c2388603035e37fc04082431b9d052e03681b71fd2100a070c0bd1c060384706840d0255038600e80c900c602f470183f11c0e0ff40954063817a380c07080631c0a052c095c2651b9d018e05e8e0300c60384702846700aa03b46fe806d0a0604ac70684870906385470781b70ab21924790807f02d104ae05e8e0300c60384702820308ce03b46fe8503131e185c3c184110f8e06dc0bd8e15072e030e2428e0e80c702f470180ed1bfa03240628e1108fe120423e8e0d1c2a383c30b85590312373c06180c11c0e37fc0af8e1309d2018c63a812b09321cfa0c4c0c5073505ee23383e482d3119c2198397072a3c8c70640e180460a1204cc0ed1bfa06d405e8e0301c2007401180c902d202dc06280b51c2211fc240847d1c1a3854707872f0ab2063c2748e1301321f3c1cf82851c0902660628e110902385423e8e0f0ab202643b283fb02f6167c0c485b503ae18746ff418f904e1f0c2e7416981da37f40da80bd1c0601540368503070a17e4817818f1f6a3cd41fd8fad0492139c1948e0d0c2e0fac00881688653139c0768dfd036a0074064850b09fe3854709872f0b9e20842ac8e111c1e125c21c424981da37f40368503036a02f470180550bf23c8403f902f1e6a092470a83290c2e38343b184051c1e0ffc7088559085a382a194c0bd1c06008c1428e0511d60c941944249817a380c02a80ed1bfa01b428181b50bf23ed47d6902f1e6a00943538e0d0c2e0c9c19b82488bf311ec23c84751c2a383470785d58a161d8a1c2c60d070a1bbc194c0ed1bfa02f4701850300460a14702832706510e1630680ed1bfa06d405e8e0300aa03c40778503004a005c0118d0f1a161b0c2f582851c0a080c1ac83850bfa09e414386491c1e175420882391c023b7c1108e150e5e2e3a2eac025003a0324233846f0636125c708438580da140c7e8879720890ca60da805500da0d644758b1b0efe3ffc82d8fb50cfa0e1205ec0ed1bfa01b407880ef0a06343c68585d5064a0ce409483350d8638240da85f91c1a015c82084791c0a0d642fd902f017a0ca22fdd0411c0a005c00e80c9016e031405a80671c2211f46e78e0f0d02192450945f981da37f42ea83351c1206d407780f11a1e342c19c86c3026a0c940368503004a188c3b183f91c1e119c23f84871c22385406285590e5e23c482e45d5804609422d0c62104b1140e28182c920823812281ce030596382415d80c9071913d66e785bd08da03141ff84f51c1509d62de80c502aa41ac3a7840b04ea16f423680c509eb) (ReplayFast.packedGroup 6 0x1405b826d14be421a002c0511b9e00440648013005638340178e11001200142438e15036637fc00380311322384c2de8f38800f00ac70680511b9e0044064814302aa04ec27f8e12800b00c40178e110f2e00ac7068013000e380c15f80511b9e098c00880c9028204ec192814300661d247ae8241048e001430687630566383c03f8e0a806701446e78013000e380c1318561210d00c60178e110f2e00ac70680071c06004c2b080511b9e13fc2858e131c2a05542de84f500aa383c3ee848f07fe2052004c02f1c221e5c0158e0d0026001c70182bf00a2373c13185610192017c70280611c1600cc01885e90e9201c40048f5d1c1e09042418807064e3822030c02b07fe383202fc7970026001c70182bf00a2373c2b0805300de3ed40288dcf0026001c02a8e02806300cc22a402f8faa00ae00980070017380c15f80511b9e098c2b08b98800f00bc009805f1c221a3423782d71c0a01bc16d8e09057602ac2b080511b9e004406480311c02083403080071c1a002c70a818907ea093c0a0400b80a2373c029801103720b3c249802b0fb202f2003c0511b9e001c306800b14be1152005cb7d041a01446e78011005600cc0148e0b078202146d2823a800f1a34005800680c301446e7826d0025017e017801300a2373c13682d71c0a01bc16d8e09057615840288dcf080a103c7068e0b08f20e4c01980610bd21d240dc81b11ea203c470a8dff07c6383c2e984e701d900c6018826905120b8c030402f802601446e780c9005e38447c08e0f00c63834136805e80c700bc407405f805e3844064805f1c2a120478a80b5018a381202fc47100e2004c2b080511b9e0b0c02f8f7d0bd21834018818e80bf01446e78011019206dc0dc8e09029604e43a48610805f004c0288dcf005e383402f860d05861a34005826d000f15840288dcf08aa00ac0038033006216b47058e010f8a1824106879904720a1c172400b8d1a11ac0288dcf0ac21d243a78f510816002a02fc01305be01446e78f1d1c0200c413484550e9a1e6406a402f802615840288dcf0c4223f40c48e011c2a00c4134846d0d1a025403140139c0e00bc02f8e110026380c16986210359004e0288dcf04ca017c7088e07002601446e780c9012e38040418e05058a1dec7ae8fd10e92030c0658e0f00f202d416a8e0908de0cba065c0971c02020c7028e0700260b143bd8fd11eba1d24061805f1c2201446e780c908d20cbc70482d5016a0316324888a8187080c703802f0166120c70790550385020e02f8e111c0e00bc0288dcf01922a4c06b8ab709061a1c7058e0f0066020a04bc05f1c22381c00980970e923d744c9409780a2373c018845480bf381c202802f805e1a4c04b805f1c05025e706802f081e382c1c980c308f23bb478782031c020bcc702402f805e383400980511b9e032470880c508d6025c7078fa11f5a1f7409f8e0500ee2ddc701812f0d0e124440a82cd01962adc12f8e00827f025c7078e0d1c2200bc064813f1c060b4c85a88ce827f004c0288dcf1f421f1479a8265058904be16882f4825727b47ff88ea81af0b447cd4097805e032403c8b771c063844706805101ae373a017ce0d002602cc01787230e4e082c35582f51c221a1c04b8ca11c05025e143846700a2373c16680cb04be380414b8e05027e080c04b40d7859a0994065c0511b9e03145cc40c380a204aa017ce0d005e082c0288dcf01860aa40ff40c3850e004c23380b300a2373c6878d0b0d560bd470886870d221ca414c82a51c0a3804100813f012f106c70a8649018500be2338e0d00a2373c00980cb1c22031430080970166343c685898f1c0600bc70784851c2a04fc702829d04160a64394869105e900be2338e0d002601446e780cb1c22031404b8601131e380c6878d0b08463e842448fad0f8e00bc3ee874f0d0e1a44347845509221ca40158031102a380430482a50109032e05986aa80ff122c2228083072a1154336874908b610ba009c0131c06185c03f8e0c812b16f4344845480ff101420483ff1c22382c04a807f01922a4c7028e130c1a1754708846f018a01446e780c91c1e111425283950c9216d42e3842f1bfe1f340fc8ff9028641aa04ac48700ff38541ff8e0b0812384c02882751b9d004e16981690c1a20c470280c9059201bc16988cf012a38340288dcf105e3804018825303fa119c0298011018a04fc70a812f090a1a3c707839704160a1c6f3825706ea1e243c68fd10302004c03f90451bfa05d41cf409585a606b404a40bd80520e841d48e0b1bda383a028c051073502062b081de80a302046ff8011019201440d7815e80a3032c05e8e07082e052406b8e150a1601420a4c0811bfe2e6c70740d7881a02f470384171c16020406b8dfe819702046ff80110192050409d840702c2384c206841d1c1a38440a480cb017a381c20b8f991c16380c1c9815d1c2a176427488e314920f8c12e8f5107c2380415d81e082bb10747088081081a38346ff815d1c1e032c05e8e07082e0142065c2e71bfd02f606580bc829302046ff80110b82171c3058e148197107c0408dff018a384c2e381530196077c701877104c20d0a065c0811bfe057470780cb1c02099c0a440cb802201e4021820d00520ebc0408dff0192343c6858f7114de38245be8f1f1e8e05040d880cb1c09))) (q (q (ReplayFast.packedGroup 6 0x34c3af42cf8042207a166c65d1a450b2e3628c9a8593160473642c58cba285a161c5770aad0afe1b6877c85671b4c46042a98dae1b820bcc57f02f10a966748bdc853b012c78142998afe199c24d8d86852f1cdc6974295883a105c4e8428b926607544d342898ae60edc29087b284f3045402e42778ae2210406e42758b0a043c2a287a284bf0ed452c42598eea3aa434e88cc8437093410d42578d921e2a124c13b0a9a0502123c3bf054109160878166848715043c042418ade05cc6c542178aee350204bc6c9012d082e1fa86ed096e1442101c541026205fc42640cb8da2032a0ffc80d0fc6138c38585b8832b04042bc819483fb138c3cf81b083c30784665867919a107863378673198d077e6818c0883b3333c66b866d19a9071e0e483351e7d070e3288d46837f3cdc0888f06836f0dbc03e857b1d720a520d9c583054101be0378ffc82ff05fc2ed41b185f60d9418a41ad85fe36620c7c4c51d79062638282fd1051060610e8d3482ef3c1c35c8111010905d636585710a4603fc0ba817682f72efc1ae892682ef1b2c2b880ff0d1505d6352878a82df146c42340958952178200cc0950bea200c00c811c82d31794372835682c322a409a881882bf3c2c42986fb0fea371c1af415d92ea0d9c4c5415186de0da4548414f8d921ee20a5c0190046047a0a4c0a51a6d04fe08b8107159d04f63828f2680e301c40b74139876e3682075c0eb19cd04ce17f8e811b9904be399832082571d9c118803281e30da43c78b1081db0114688408f819e0114047405984621c8c39380590f760c72070c5690b22172c2a940df985e32f206ec5210ee9035e01180170471035633187370b35032e39b87c881930dc4730831c818b0f5c52a40c385fe044418f40c18e4a1ae205ec3710f5d02660f785de812f15e407e878a812b009400d811c8107020c4e080fb15ed020e07e80ff12f501fe52e807f0a4a149c621407f94ba01fc6404081893607ea03fca5d0a463122031c06312b2252428a895080c7018c6da894480c714844a04061815e094a02fc3b51925017629787a080b30f1c1ed84db1c9101561b88303020e1eba029c6d31d0d01461e48f6e806719a417540318a2e00be25783b70aee1332015c22f02360c72009c9e10af215d462d40118e061b24710400b8cd62152003c6bf0d620cea002c20d0cf5000600280511b9e000406d8dff029e001c70180511b9e09940038e0300163d740088325027a381400280011ff6380458e8f1b1c11001e0288dcf000a000406d8dff00220cd470480c11c0a001c0988ffb1c0209ac48240118002001c00280511b9e0044701805d0dda00aa008c0c9002204e4002800101b6001c028801300163d4400384e7104900ae0058f51000a000400384e7014a01446e78d0f1a16017430688f30a0e383440283e88027059c27f8e0c80170014000800700a2373c6878d0b0016380c02e86ed0026384c27b8f131e8a001400080df1c22036c6ff80070026384c27d8e150b82002c701876f016e01446e7814f1e9a077a009c007000a01446e780010016380c02e86ed0e92036c6ff80b7014200446878d0b02a205ec8358e011c16259410683330cf5002e3a480511b9e0994002800101b637fc05b80511b9e053c8434001800e002c706850b1c2a13fc70980511b9e381c0008e03000a02dc02a87710fba004c708846d0b7a1a3424a4013800e002c706850b1c2a13fc7098e0700a2373c00280dd1bfe05440d985bf0101002e703800b0003381c00384e7000a02dc05080511b9e014c00880c9002604e4378833506663824160826d0056383401787490ce2165c0a78e151bfe11dc0db88110c8a000422a402f8056383470380130192004409c8333000e1bc42738d0f1a1600c4306861b005e1b0c2828e1480631ec4064801102720cd470482c1064a00140528f1d1c0200c4709904d1c2a06dc3978382806301446e78155026500ae0288dcf1c0e0324008801302720cd47048007000a029427f8e1302aa04cc3414013800e00140528d0f1a1604c40098e0d0a0e143c78985a08027001c09881431c0e001405b80a500a2373c00987491eaa3c7c70040139ea2001c09881431c0e139c0098e15058601446e78e0704da001405280c900560262017c4771ea20fa2015c4771ea2001405b80a500a2373c02981b9092603840bb4013800e139c00280a500a200446878d0b0a0a14343a88f13102209642358d0c800f001405b80a5014201446e780110192343c68581410276050c3cb80071c1a004c703802b1c060cd419c83331c1200bc700820d0cf6382c3ac860d1e3900be0a180510266373a015c0071c1a185c0098e07057e01446e78263000e38343cb8005016e090a009c0071c1a0044064814102761e5c0a18325000a02dc0288dcf0026382419a8e0304ca421c3a48f5d0c2e0912009c0071c1a0044064814102761e5c0a183250026380c30b8005016e01446e782cb0dce380406d8dff0362014c3ac8e0b156e04ac7024013800a036c6ff81b1000e38340288dcf01be384400880c9028204ec3cb8143016e014c02e860d0eb201647058e0f038e3fe40ec837c800f102400880c90276001402880071022059a004c51b0a422ec2003c009000e381a004c0510022032409d800501b6059a003c0511b9e0044064813b0286) (ReplayFast.packedGroup 6 0x7d4090892103aa14dc71e401193ba1c7c42d84b109861b2c1b18b6b1356232471d80c70dfa004478687730fc21fac16387f3088211242a981ed032a06c42c785930c86075c100806e81c30dfc07040fb8e061c1456c40f98d8e368a070c371006e2bb2041c03706e218c40418aec81b71bec3fa835f0d4a13e2063c7ab0f5a1f94218843d0dfa06542df8c0c802312c40b9870500221e2c2df80f0810700dc3188b6b01062f740b9800117d20dd46aa8c0901b6031c60040db96d61c1436583630eee0ee421e855f0c923002069c6751759031e328864f17e6189c60240b98692288205bca1f069236243db40838e3e0dc41ba8037135625e402ec35d12020d244b3403983a620d201bc3750de60dc439380371a022e1c6de83d102623bba01bc05d00720d2c50d803906ea1bcc1b882870a423e5c01b895280d7194c0a7405d80020dc43798e2c807301741b88001007201ac56a8ae315c2149c0ea8b11088220243da8aee80d70dc448b837115aa04c402e837115c205cc0008ae30e0a0dd44be86f300721b141b18ad30dba0bf40418ceb09621484035878b0fc21fcc1a981ed0c7e2ba2041c6f306e2017457081730e0a00041ba897d0d8a1c9c1b186751baa2b6c572865d0776115c1c281de80d7148437e405d86e20dd44bc403980020dd41b8808300d6017401c897880bb1bcc71685211cf100e602e814700720dc40418131122d017603583710002020c02e8ae315c22b740b984b101c22bba01cc371010600e4569408386ea020c0808c8a8107353c035c72701ee36f202ec3750e4e0dc401dc0f713162b5408080fb16b60174490403986e20c94400402d871a006616a869480030dd41b887210e3200b416b884d0a66006400080390075000600c83630e3e1c64390872706e20dd40008513005a01ac0418019005a213416b837506e21c8438c803881070dc4400406b8a66213416b89ab17ba30240b9803902fe2cc472d832a807312fc098811c803300e41b883750a66006403589ab00e315bc5ee406b869a0d040358131068601b62b7892a80d70a942b78982803301ac016872706e20dd4299884d1baa3e5c00c406b805a0004289839b00721b2c1b183b50bd601ac4618da3118901ae42682d700d900e603583630e3e1c64390837106ea00b40008513073614cc5708ad500722bb436289790ade0ed45ec8ae700e22bac669860515c900e64bc81730ade2bb442682d70072047425f833e807300e45774071909a0b5c1ba83710e4e3bc46f1406b86e20d8c38f87190e420dd4016853315da2b5444c8ae1109a0b5c035806d81ca2b3a035c6ed12f205cc2b78aef109a0b5c074811d0073080c2c5815f06f204c4569402d8002144c01c87270e3e176c1ba802d073d015e5998345145900e6000837506e21c7c143858b005a00e44958bb30a4a216c5ee403980722b744938533069a2efa01ccbd90a261c7c103871f06c6015c01c89210a4a216c5b54039896215ac36481730aa61fdc3fd88370fca110422b853300d61b5c292815f0022245c1bd82fb02020afc3b9831509c2134401c834b045101ae1c3893702a62c4202bc9390a4a14cc604403d8af205cc2588ef91e9500ee58a832d15a90006000802d8a6a0dc438f87b71f2d0006000837506e20e544264001871e14c41ba83710e4e1c7c14381210742169c2d281830a1600ec71c8e4d00da015c00085e1107238f422c82a3055a0aac16881af1ca2390c71f8e451c9611c41cb82bd040200f4063816b1059000602b8375030638e414381490ba607c476e8761071a394c05b80db1bbe02e4000846b1c8a00b40da82c1072601ac1f08e5080770dd40c1837101fe020c0b98e710076073c1d4403b80ae0dc41ba80ff010605cc31d818302421c9c38f85e11072116415182ad0556034c05a82bb1cb239cc7338e651cbe031c01d8201065e074407c8070865f0cbc48b40838106250c0808918875303fc1d480fb065d0ea657089170ed22b7207fc3a901fe24521f0c44308a223e4725439388960e4a1d0c3750a621c9c38f83a0875303ec07e8ad68743176c1cfc1bd05e50e6e25b8126872b0b5c777439388d201aa1c7c53106ea0dc438f820685e73da40f885da840f1edc1a141d38fc61bf201bc3430dfe327c1b1803717ba2efc1c38b6b119224dc2b5817309620bcc3b4878b0fc21fac0e881d30fe61e9c22084490aaa154c78682bf036211cc1bd844f040d00de1a186ff193e0d8c1a6892b10ba249c490856b02e612c408084cf0f161f843f587f30f4e110422485550aa615947868b11057e06c42ce837b089e00dc05d806a870f0e1c4c080fd01f62bf21c3c9491206040448e438595aa168c5694383939e15d462e437f8e3e216a1bec65715e50d5e518865714690d0e4bc8901069a26aa194c3370cae0ca219bca2915d60d2449a432f8202249a07fc32f131a03fc47f432f820203ec491432d86822daa195c58b0b461cc42b1428b85162f92194cae5125e0d2451143278db612d42c68ea91b6613ba089cc2f1951041608281130051080e2be8202842f197410b419586da0652179c56b11250ba636888d885cf19544fc42e591220cb215fc579057d0266254809880570dc401542e3837a264216dc5831b91066e7ab819a8553198c388419d8de60aa2047c19d011d0b5e25b8f7885a3)) (q (ReplayFast.packedGroup 6 0x110e22189a288f310b44b34477934a0dbc550447582320dcc143847385060f441df8e6088e33ab4554446f98a62faa236cceb0ae232fa235c3730e560a0408b8e6088d30dcc73082bb0505119e58a83671509118623089cf0aee26fa230c5790af6305a22ec9830af22c8222dc5790aee26d222cc4591512194454544598caa197c5a941c3838634fc5f7445584e60a0c06b8b7488a30d14505441180360232205c4110af2102a227cba70af6268a1c9cb0707263152217c42f1ab228f21fdc56d0ae63242158c3fb0561112e25d8ec286c30bf4138817306c11126552836b15d50b2636882c8888b15ec2b78b3488870dbc54f44398de606d21b6c57906d910ce2bc8577137510c634f84cc885f15e42b8896e885b0dbc4f8441f8af215c44f1437f8da61f2c1b9810d1a6a1aec1bf41ab86822b9201fc03f03550ea641883a881d303a408f441d8a2e2f32200ceb1080105960b285d68837290c28b8a4c882328bc2bd896a881715dc4b441b19e0e1c9c0d844078bda17bc1cb416f81ca04ec05781c902dd100e3808a788753094c16982b082ff05fc1d44401820a3a0a1fecb9f0cc22a5a0c6ce331cea063473d416f8bde094c0034009801205ba1fdcd2105690fc61a7896687d71cdc02443e9953e0d9c5b1436d86da040412b4109877e04221f2c65f157d05760ae836906de2a321f1c027003608e21f0c57b181d0f5e4fa8a028137026c0cd43c38da23ac475943b3988a31521d4ca3b0a3628f2167c01b059d0e5e08d83968743160c1cf82ed05420f0c082439f8b0612e4758810507ae0b721cdc5f30d7a17c408282ec848b3ddc176418583d60912073c0e7030906de33081b6872f042c0144097895e025a04ccde101310e565f7866f17e90e4e583857913b10e3e1b882ff1b4a17fc13940db86d20de46c7859102e6036c429437f86060dfa1c3c52907350e1639b84a10afe17821bfc58103d61d6c4f580d50f7a00fc3a885dc80a715fc029435d8b020d360f583439eda069219fc4d50f810b461b9876c859312dc6e842b7876a3b92157c1150f39090e05380b103e106ee0dd81a8828b0bd415740f586ea0b42068c2b1056e034417a40498b0a0b24121810f0a8207ac10085e10bb6012422e80f50289014e33580528667087467c432f843a27a2196c70f076e0c5434c869b10b22dea195c10d0fd10a262bb83b705121a6434d885914b10c5610b8c3885ab014416a808c819f15fc2508663052e178421a80cf033e014416ac01b1dbd0b46335808b056d0b1e17f837104e50b0610e831e837706ec0d542bf8cc607ea15ec7031d7d06ce1e181b28577045c73542ad81ca04ea01ec3690079017629280fd00b90aae1b48f62854b1b045ab429b8d820a6a0a2c1a510560512151c66d15d10a563818ece8513197414442918e6e33f2143c11906e63b047ba426984c237a2128c57d0ef108f63288daa845309a46f9421f8afa3762103c36706d225da101c6eb112908062c282dc8327087c4fb418b83160a420c8cd6b19d9062e0c881930316385a0fec57d098107b61658cec83c33d9c00641df8db61b5c5e841db979e30242cc8bdc83af1b1c3648c5e838314f42be82dc83633ac414d407f990e3332031c07f00c502e65918bcf068a287201ac1b1041a00d412980ab16fa02e420f84170086056409481311c8e00a431a8633123601bc0ce80091d5220cc3f681d7038212bc0ecc4b51765075e5e881d5979a19cc5e441c189e635ac72b41b1841a00d412980b3015e2df405c841d008606c472386331ebe04c42d985df17ce2f943378bea8363056405c416f978a145c5da40ef8db605ba01ac20d008618ac11d80850c3618c405c862f0c3e107c206841702b2391c0b68251006a1b040778e61015e02cc7978141076614442c581b1052a1e520d8c423043a2f640ca81b1036a07440e0857903a715bc5d941d186d22c540ed8a0a8383195c3638cf906b60e6426e87f309c61a842ae8b4f14ae0d1465141b596522fcc1a28a2283632f6c75a856f17fe33e45aa8a67068a330a0cac96713060d144d540b980861b3c10680651dc6019c06c80a1014a3c7437783330c56186c042823b02da0dc40ca81691b7202e20d7c3af1d01065638a90410569060e335808082ff145c2908a4882f716cc2ef416d841a021411d8371050505ae1a28b2e82d305640728b090275057e2f081c10bad051e26b8eda824305b42538e1c81ff1b2c372822302d21c1c4e140e18dd6153c77e87330c6226b44d486731349034e6238cbb191a145463740c784fe08f419d40b980823e3a05bcf070711020e68f85790aee26f2037c1e103b101762bb83b71a0a34aa028c46114da117a01dcdb7158a195466040378cbe197454a40118a8a0142000c0e1006e000438f801117d21edc29d80b912590046008871f006e2f7405b80e0802300dc01d8011177e1c9c6ea803700762fcc0088bbf00ba1974069405d807600dc0088bbf0e4e36f407b8083006e2fec2f28b6b01c2346c0fe403b8e3e00dc008832101c2286c1a4817a80231c7c00885130f6e148c01b8937026200dc5b580e106ea26ac0b984c306e238ec0638f0d0002396c727401181c200dc000837506e20a1c008803b16d605cc4d5403b850e0dc41ba8001006e038400887270e3e00ec0b9805c8077130c4c5803b06ba) (q (ReplayFast.packedGroup 6 0x1b743628ea9042e20d2100c181068e20040d2c2311a69060638086dd068e20040d281c303022f845d3857307d21dd20c0c6dd030235440ae820083031b740c08dbe834b1b741818d5104020c0c0188801068e1bcc0da86dd1d5220d46df821d0aaa14bc0d2430390021b7421c8ea9106a2034285834684031c043628ea90eea20d41008d06860307ac1954059822a01620d2c3710d8a04542dc81a48533199c1b982730d7e0c0c18082eb078a0f6401440dd8afa04540f580dc83cf1c9c3928ef48313224408a82db018a1f2a0a0c6670a9618ac1e58299093602043b19011084102e624a8af50a362be2019c57d0a82050420b82dc80631c0436e83470de61b1401880330312079c400832f068a28a405c81951436193c2bc85171d521dd441a821708590f4e2b5899e878308c444d8371132e09cc1e083d31cc10cbe1a385410afa045402c8b571c560b7436084bb07aa21cc761831e83cf18cc0c4c6f3036a0d140f3880100621b7437986c50896134c19785e70ca21c0422283db095e0d8c0c48f631315134e1a28a1a88971bcc362837114360cbc1edc6510e020ae4257856309f50cbe41a8ea90a2e02e215cc5e70e02203441489e905f236a20eccd9f03b1079e40080330dba0d1c37986c50a8215f408a82ed05ba12b436083b505060dc40e1845105fa0ae40da41418a822d5c0b384bb03ce050215cc7010bce202a10bc7e306e2226c118899704e60a041da8303060203dc088802909a60f144cd8b711ab62e7a05ec3d5080e0b6c2258a5480b3016444d82310b4202f471583db1cc100ce018834710021b741a28217047a26cc0048ea9106a169c41a87e30de600cc05c423d822a15141e785cb00220ae448d84ef10e6112a10bc347042e00244d986f301723aa441988350e021b1411e81c3073a0d8c2cb8442847b1c0437986c506e206d411e8a1a842f04542a28011042e20d47558ea8842f20343fa85cf116627a41da821d09dd00ce44d8231042e02f435f83030065085e07b88b50b750806380839d1ab6345a0d2c5e70e02203441488b3095a223a018c347006207ac2c08801021a03761b980558fe20692024c71f009100c61a28a21068a080400487010dba0d1c3798ea9106a20343f180310b9a085c50d80dd0caa340402a89f0842f1c0436e86f3042e037432881b4842f33ac5db8373065e0a02018c6dd0402002475488350fc60d1438086f3143600c42d580b90e1203dc10b45ab8e1a0a1a10bc0551a0100c636e820100123aa441a8817101a0d1c018843913d216ac10e8d3509f900c636e820100123aa441a8031042e2f1a018c201068a286c38783630dba002475488350fc620cc1a087010d8a10e411e803080ab226c1188055017a1afc019c301114600ca2ddc633177a18ac2dd45cd81ee04341a08add0e122b7a10bcba1042e2ec2100ceab040109d661c8d73076a20343fa88b304e908061a3810f0dba3aa441a87f50b9a08041da8c9304eb2c1413a85cf974e2f845e3885717a917362a283468b9708c41e785a08b832e5400645bf94ca195c53a411984de04621b3ce6104e50a1e5108a1b13e2282c1b380dc84df0a1c44883c704dd0aae4b38a0b0556286a2d3c7010d8a259c51085a713e10b464e88e29001504661688119050e013c3a545bd9a9623741108a7e80632b7c56d803115b916ee3368bb886c32f4c1b08b608b5719442d545b985f209ca2d6c6550ca62a1a2d5cdbf0bce324c10e83b501e911162c984fa852b11144c28295130d169e32a8abe880f1e44457840713f516861b888a7025600cc35f802a818b1b04062437f9e120dfa0c2c54103090a262908288864f146c19342bf89420afa0a3c3a5028d075e36281d685b712e416d459f8ae21732120c705048109de290827681e31c14078459d8dfe210a09cc65d027103762b880dc82671b4c099459b85fe3a6a166c5770599016644d80588257226c095426f923e11aa07ac0f504de1d4a2cbc23d0abd0dbe480836f1225164e54c836f133908f62f3823c8b1f2c541b489828ac72dbc5ae456197ca2eec3848bca847b12bc780823c8abf2a5c1b7899a8abb26641b78a948aaf26b41b78aa88aab154c18a8b708aa72d641b489988a772d9c1b489a68a23185402683dc89f313e43c9450f8da612dc42682d702163742121c57d0e6e14f4253821f0bae090c05f441d883a2ef2286cc4f17cd142e1978d348a0f26242b78b4a818b0c041cb80c51cc1140e5a084ff8ae22d22261c4c3124d13ee5d88f63133907660ec8bb088eb224423a44f987a20efc1cb8eb11e9d13d64378575115513be16e872705010dae500836b13e113a61b28b6489b7359c57344d79a4a2b72266c4cd16c513565de8709179913361b489a2898714846c944c1822a213225fc4b50b320902105c52b041505ae0b58a2889530be475e414f876a053a252c4a50ae215e44ed44a598ae15d44e34489891227242bb89b8891315e42bd8c10886710cc2444499820222d224ac5210a2e2bfa249cb510aea2622248c6ff0805123e24789cb0aea3162247c5710af2277a244cc130af6272a242c3970505091e1e8804b05b904162a282ed0a8a091c08244838dfa22d463d448197a2145c5e0447f88a2281a22dcc4d17c10f8622d83e0876731f41d9447d80622f2223dcbb90a4a24c21f0c3e11389) (ReplayFast.packedGroup 6 0x1c0401886510bce032407c8cf9076a087469a80c501e601640b5818905f2063c36b8056831f1b140c78774831309cc18f87250e3e0444040819f02f105ae5a3866f168903ce67c821d01f21b1432887010732179c1b8827305f22c840d484c50dea0d4a062c0c90d8a19443808381084a02f401880c4819320040358031068e0d8c2c781eb0b0204341a140558de606d402a88011af602f438080310ca203243ba8b210a2e2c8a064cd7b00d600c41a386c506c603245908b2307b633ea02ac031165200c413a8801017a01ac38083470d8a01541c08425018901561b1858f03d61604086805481930c0423340c5963e2a0c59040bd80d60d1c40081151d061b0414183630de60a6c0da406b80620d1c379806b0192031428180bd1a0103160358031068e03cc06281ef04dd03160648031018a13fc0f140c581e603240358031068e09e408a8d7b05b6062424984f51b7e031416040f3819201ac01883470de611b465f8575160a260a064c06b00620d1c40080f3017a09bc100834700d6200407980c90062069433387010d8a2c9c5428655070209dc3ba817d076a1b6459585eb0c4e0bac504816b162a087417082e681930dc406440f380621c0436280f308b2119c1ad84dd087227a40188a8504422822100c20103c700c459040f380622c9c1a3803100d6200410080f316420dc42908b2903531c043288cf90eea087434d828101ee095a079c58f06e2022c08685870fd21f2c0d481e301e50806400820100d700c414c8031047a09bc018823305aa1c0403585ad0eea1b64018862b165501ae0188233047a0b54400870106e208c44cb8281076a03dc17e8b4300d62cda17ec997076a00c43808b1f1642194c13b42d5846600c41a38801034b163c0d2846684df2c9c2908b20847b0d1c119880104de08f2119c03104660a6664b8c3a846700c414c8031068e2004119858f0de60b5417e429b822a33e407c821d076a3cec18f872705350bf638086c504ea0e042158b1f16522a1458a84df16490b561b88f3b066606d214ccb27163e2ca41448b20846700c41a38b1f04662ca213ac6510ca62ce2119cb2705122c8477f8b231af6146c13a40bd915e045405e4201868e07be08a8010832b01dc0c0c073014202ac0b8c2f5056904ae27286a109a100c60188cb4819f145c18a4069895e167a02cc663030100c602c8031068e1bcc362880104f204ac0678345143627c40ca84510af20bf4034837900ad033e4008059068e161c0868373069a04ac1a380591002033c3198d9b02e1033e09583470062016440082790dba08cc10080cf068a286c0f7839517e107be2bf83470a6a05740e182990e4a1c7c24d85e10bae07bc2d2843500a2023400d8a7285330aac2f387010d8a33e43ba821d065e12a413940cf8afe14d43698663070a1cdc2508297019e0e240f787290b4a10d42088ec6846720041a3810d06e60d74100c80100b20d1c09581c302e300c413c87010dba0802095c34700620164400800102e2032644d823101920444081812b078a0d9a064c2310cd60c7406486bf1b090326118889b063a032435f823282e31bcc0da8347100200c402c82790532134c0b882ab8af20f4a0b8c801068e0164018800105320aac0b886dd04f2134c24d83610bce1c0436282d5065e0cac1aa842506810d861a282fd08fd0d062f3857f0cd6000438089e9116608741da827308be1b0417c86b508463bcc37b858b19c10cbe25884c516be267c1b480f885ab194416a41718a6a0004369838509420a5c06a83890b4a00347bd8ef302e2108216ac6c51d5220d416a82b886572f6c3378bde85ab20d425882d485570d1c018805910020a6413c86dd068a1bcc50d832b036a19443808ea9055620d216ac99f027a2d7a13cc58304f10a660008587021a35f416a823105310b5637983011dfe1b741a281b51a6a288450d821d0a4236fa0c0c5350afe0e14250829703de0b5421a405980b2060431581ab9efe19bc0d541d183d616040868373068501661a2805900ae19e43138a2480b307446b686c5065e01640188347100213041bf8d1d0e020d6c26e83450de60d02197c059068e20040e8837f02b9074640083c1030307440c080590e020d1c37986c51a320cbc68e835b068a13741a0c1b514362a0c50c41d183a20d1c02c832f917e0c0e02b866f02d506ae603866d17f906060c0805900620e1c1da83471dfe13041e781aa850f15ec2b6899e83570d047a081ab12f215ec07c418180b200c41a38eff09820c0c0c0421799b22baa0c0c34115a901661438181065e01646b682171aa20d1c018818102ba0d944d08a9d0e021b141dd845706c10d966b685130e021b141a083bb070211042148365022a09e43d4872710e611ca1b2cd6d12f22b6c53f807d06ca0ed41e780f915c90d9628987a901ee2b840cc84270b8e114a197c52109a501661978801042e00c400081810e021b743628d5100b20d141e085090ca2179c07c8cf906b6087413982f909c2131450d40598a260d1c379811500b21ea41da80f903690cbe10b81d08657148451041d18de607440ca430386ca30aa10bc181042e1484143c3451441085e1a380311dfe134a0c0c7010dba06046b682171aa205743ba4217830235b401887010dba0d1c77f8201868a0a1a0c0c3470302200402c82011aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x33fc5d641398aee04e21bec65d06f913fe17081b689f729845198289148113e65238a63051228e2277cde116990ea631584ee81a303441d444f59d46146c71644ef800e1bcc63b8ced0cf21236512834b15cd10ce44c834b110110c646a8aea84971b1412588351d521a5c420424b8fc6092a0f6c6f303d9106e73c85171d45102e20b82ea84370c1410d4407a0823b3419d41f1882607c21e0c40f1991092e218839c81a320c412580d083ab029414240078782001c1b986b90061001e31580068183093410d8c4b025a3d92003c0c10062101c3198131000e120417e851703a9001e0188407000e04c40ce86331b3a057406086c51d522f642198aad1971101e203863303ce37ea0b2c4a102c9101e248803101821b140ae8407000e18cc6ce840b078a0e740988835033a3aa420d848d092b19cc512448d948e145c5284407818218cc5168407091a149450d448d921a242c336890e800f17bc2f6879d0186040c229848d000d101e0ae8491115a20d424a8a1b1ec6259a0f3c34f126619bc49a40c1879e00c417f81e70236042c20380c105d621cc3b344898a3a2b22219c461086619bc24444e5948e088455a44e18396375a26fc10705fe1b4c11582bb0cf606bc3a944d390ce2194431828910d1130e03b8d790e46060225fc8fb11ae04e446f44a980e6028468a441f883e28aa251c2ff0e5512564f88655144d10ee36d843a892708c41b886d30c2a38d4002866b02e1098e13185be88cb125c232448d84321d9c0558252890f013c6b844858c3603a223fc71f0505017650d8a23120a286402e896688e7244c28f8a98843f058c10f417180e602840b8414580ee01cc05080ab028911b62bd829488d7007c01085f488cf1b4c323406581b2019215ac7251b89019603282b488bb33e4600441f883e301222ccc351932109c66042db8d920b6c6d3445382060444014445185ea0ac2225cbad1802109c5ee444584221cf2216c1eb02f10f6e6898f2486af0f6c1ab8a668857088467c4429985a3054291893c883f0b8455343578cb20d5a208c41113aa15b44de44118af615bc61244098812189212ac25516fa3e2a1fdc3b71a4d00ae015837104e608ac12d43db8cba0d5a1eccc89196e145463543c5878a27f43308a3487ab0f54293851b120d0f56524851f12110c762b4896c812b058c04a806683cf079c18e43d38e061c1454743cb879e3cba1b3c3671562196456643c58cb619644f94395806238ba164c11b05910e2e369831f0d860874138438993560da45b54385903a338c384438398f21c2464a41c5989231441918c5a81e315bc07841a7838a3e140d3415f8afa057a1bfcbad059a2efa0ddc1bb19810de66428c650a2a32c2076c6b31e9d023e04780ed0bc10d9e330865b187d0d9630a8a1086c3178c3c3402f9d5220d43f1880d1b7e1f4c6418c37005e31821a6c6c507721dd421b869b0db20d32003c28f000d05960b285dc86bb042c08d86d30052185418040bf8e4e1c7c2f085d70842121c05f42f38abe145c2c942518a0a0bca0afc2511bc2057a1aac19d0ee90d4e20f8382869b26cc2678bb8868f19741dd434396da0da44d64341896e06cc1cb89e68667198c24e83c91e590cbe49f894b0512256a196c5771a89060e04583bd03050a6e14d8eb486570efc1cb429b96e20a6c266411382262b3432b8ac48607152c393871f1f2507c620785e082bf057c0f885e08603046c79442718bc60a520ddcb8d04e22b12051c1bb0122028c78c409d813a2a720e9cc6b03a62de217ec2fd18c631a217ecc7118ce31b216dcc5b18de123460a42ab96e2145c2b141d183a231442b789cc81930aac06442998a82045414c42d597b21dd2162c4ed08861574196855e8583197c32b8aa4857b3ac427c42a98bca0a52152c57b1dc90a6e196855285330a9414142958d8e33da143c92b0b2224b2140c3f9084109e6381870516fd09de45c88e111ee1454473426d9d8a1082132c2650cb6196432b8aaa84cb099456186611865099632e865f155d044e32d865f1985037e61780df0226163464742079106221c44582c31109078e235822b045e11a2012c7170e2a00347bd802482a3081c0a88994813f027c0f142638ca2193c533416f8bd605ba0d2c1a500f20e8c12d42618b320af212dce61090908a6114825b1bd6098c74542299d2608a473f4201809a03a205dc0bb1e85027e1308265013d078e0f1826d040109d613a826104ca37e213acdf304da3a4a137c94712be2554162893a847b0da425f402588ca1e5200dc0250036047a119c26d04d6099473e409f813e19246fa42019d1e192474841e39ac237c20d2c04d009e0a0207ec0fd0349074e1388ab283a315e42b589d4835309cc141804b1da106962bc870506d2095a0cfc3fb184215a4614418f8afe1cdc14b84a10552057c7d340f381e62eda093c57d05ba049c39b84a71e6604840af838a82d72e8428f892481e7145c5e340dd850e2e8c2b789988193074c4cd40c592de15bc52940bd8ffe2b3c759406b8db6146c3ba40558986149c2928bb4806300c459683030c66015202cc11511b50156035880100aa0d1c018805903a2117202cc5670e161c3c3628541022a0b741da80590a0e22cc26e80110529016626080dc80af27fc04684a30bc101560188b2900d60d1c02a8801017a) (ReplayFast.packedGroup 6 0x2d92044c3d5069e0d84496406982620004317800b1b4a04541b882ff04e6087407b819d00123aa46df88350fc61582010c6fd116a2f0a007c4831781002e3798e370262000431786f3001602e47518e2d1cf206742578ea910661fb4676859509e5002e000862f0a8a000400580110792127400783330ec6022402d842080170084005805c804315143c084ad0de63a8c71681910a3610ea005c21d0de603ba000c6f30bee18e403480fb00020fd404586b91b4a0874117822b01ee06840ca801d00f2166c0108753081e002a010c0a100ce02b401084d307ba12ac1a784210a26081a0cac5f70de618e403480fb0116369400086b9045e08ac0d080eb032a06d40cb810705a2082e7628160832b000435c822b045e369407581a105fe08741fa84e70dde18342fb8325032a1b5c0da810708d204cc1c88715080e01940ee820507ce1f1479a88eb0346071c2898dbf04de0d3c27d41c781d605840e385c0836b000408441a187ea14ac105810b1dd604dc76280670b5e10841df8ee881f703ec163808a81f701a42fb86f30c721bbc04586d305fe08bc1158da506e203ec03185510212041c75d824f141a186c01a82270d8612b40d0858705a2137c335840f1aad068637980630aa2089c07b82ff0da61bbc2fb85110842122c0ca86f300c622b441d843f106a1f8c60584cf036a253c1a7829f12890656197834f09f1042617f81a881f7022c6d282ff0de601a42fb86390dde042c75d861b05fe08bc1158da50dde042c75d803505fe16a40858ee10da637ec0fa80fb11ca06841678881078503ee1a7894d10c2000c75880bc8117358c034c131032a0b1c2fb86f3032a085413d866b01f60dd404580b90de63a8c7168e790db601a475440fb81721bcc7518e2d1cf22c3c36d8ea9106a1f8c08480fb158d09ee33586390a8a00442c183c91e2e355c1cf821b04f604b42328169092e0224144c1b9016908560ca85f70de618e402e8f09051204161ba86ef0a8a043c3c08d730b0a35f436083d1020a086c10a827b1881098e131834b161506562fb86f30c72065414d83571b4a03dc784821d136600241af8b710ac6329c1a14357801219ac379821d1d4638b473c86db095e15c475488350fc60d5c1ba808b0b3d0d5e0848b0f107d0a6e2fb86f30c72065410e8011022a03be7518e2d01de31da0cac6f3043a0d5c1448f090e7226bc0ca864d001217dc14d883e832b0dc40ca8da502060dc41178f090da617fc56783ef0b121ca41bd824f208211440538f1b0f2a00321bdc6ef0c490a2637985031c5a0a2473c435786ae04546d243578de608742fb85031d4638b41ab86db0a3615cc41f8ea9106a20342758dbb161d0d7e4ee8cf91e622ffa191c89d10da228444b8323113d0c3e3f1879b101a1b1c2ad8cdf061e132441441099366195c0848aea81f726cc58780091d5220d43f187750e0a03ec1898b5d16c21c245ad410993522f3424c8bbc819b042406641059d620412120cbb30ad22ed20daca3d148628ec0da8a2e837318e41f98420832f104c67a417f8d5e1aa205cc17f069602e2078c027196502ee37f83b9087a0eec22b844102e60904078835f0aca065c0dc837b01750df64bf857915f50c76363839d107a03ec11283d283cb0f2409340c5818a15d418e41b58b2a2e4a093c53d024d01761d4805d174e06d41d4805d099906d61d4805d03ca0df40da844f08721b145fa86ff073a20d45e382cb1d2e03cc157892e86fb0df40f2866100ba0ea41638a9e86fb0ea402e843884bf288c1a7892e836b0ea402e86f3144606d41a78131125d07961d4805d019f34f4572405d80ba0d8c01886b9161e017203ec6db019d0176018805d00fa07641578d1d00fa00c402e81d9055e1e7407b81e504972e845d78ca7173d0796018805d026207666cb8a1880fb017467f4039807222b202ec05d1aa20174018807d03b21ae415783710262002432e824b0596139441f41d983b2017432e86f30dfe097c1be81e500d63a8a1becae300d62b7a12fc031026201f602e865d0062358c17f86b91bf61c6439386ff05961974362835b09ba144c02a825f07aa0d3c03e892c84bf12dc46382a10bc6097a1b0c51b125101f6035892880bb0374018805d06c201f415781d886c301f402e80310cba04c45e08481049507663798cec80fb37ec02ec03106fa0174157807d0af605361f8890080fb00c432e837d05fe1ae438c805d0dfe1b141ad84dd03b20eec22082cb0a260abc1b8847300fa0d3c43b82211252248448083b5036e08f46c8812717b501f64b3890500fa05320ecc38706c2231a02ecd1d00620df437f865d0d8a0d6c26e805d02621bfc32e86c506b61f9426e879d01ee1ae41b881d909a20fec283ca971f2a2eea268ca271506286a23ec8bd0a2e22ea02ec05d069e24cc541892680bb0ea451385e700b90da637f865d0d8a0d6c26e8369152e286c5c28bb887f70edc268437d8dfe197401886f30d8a38dc0988ea306fa0d2c4b38a0b047a287a1bec6ff12f22b5411e8ae086d31bfc32e86c506b61f941fd847c86af0da41a5835682a71bfc154414d82a605340cc424b876e092a1b4c37d06d112d625a824089731494165446d8bca11b21b4cb0d0cb22bc210dc5f3043506ce25c81b28323064471640978a32025a120c369048103be32880ee8a07)) (q (ReplayFast.packedGroup 6 0x1bcc70d8ebb115a1bbc41a880d01de0d3c50d8a1d144a17940ff40ef922624145c2893080ab002c6fd86ff000201540a680ef106a22b407a834f0a4e288207ac913125a24141b789330aea10aa077c6c701de0d3c4f883e5144103be363891307ca24b202ac0ef0de2002c0608dfb05fe00042fb8ee10e560bdc07b804b010a0cec1bb8055115a206c41a82870fc60d3c078ca1b0dfa287a077c00b1bf61bfc00086c7011222b441a883b087e03bc0a680f10cbe2afc6e58a2081e32a6454e8489122503be00580c11bf6022445688350fc61b5c17f8ee10e560bdc10e80f71b7e158206ec0e51d75032632f8d488183002c6b140379a860902005c1310016077c7848001006e0304385865f152e2a645548975095e145c54d8a8d1d5216646d740c1801600dc0ef8f0900021b1c047848105e61bfc04c80c907021094283851715323e545e540999436145c50e408f80023aa441a80990192023a04cca1b08f2259c51686ff1ec5022e05e8acf018101260ef8f0900020024045865f152e2a7454c8aa9095e0122045cea9106a000404589b3011f023c3638221151a04f44ba408b88f210bc03ec7750596100a01bc00b03de00da005c00b1d46106c00086db0de600fc04540498b2a10ea005c03700020124005854500220ccc1e481b3202235a4317807c80171bcc2fb8639006e151478b86b307420c141e4800105e23a8c2fb8237058201242c186f3049a086c19d800b05b204b424b842103720f7c40380990bee08dc69486f31c5a277428d8327107e08a41eb407d814e127c1404049960a00da01fc5f70b7900de000803f00923c2468e805d043a00dc03e808f05e6120437f82950bca18bc1b48ba880fb347402e821d006e1b1c03e82f309021bfc772841d0146145c1db8ba08147266c54b8b9f1b2a06da047c15d107d01f602e821d0bee0b1441f4049807e1bcc751850300fa39e201fc0010bee1b4404785410afa00fc17f82af022a0a6406b8e8305ba1c7c38c86b3000a138419d838d016616cc1e0403f811e17dc0008049007e08dc02e403f8afa07ac087803f0309012604780010092037402e408f8002023c17f811903be0abc08a821d02ba0a0c3938bd913ba00dc3ba8dc31dc9023e00085f7046e028c000808e8147028c317819d06c6000437984f5006e3aa441a8ba50639028e05183630de600042fb826501de01746b983b51c5a3a8c281851b0ae61b6c12c40ef800203762fb8236814700042fb8237011f017408785851ae621441e881e90976028a02fc5f70c71003e1b886b90456369402582bc8017056416e4001801e1bcc00085f700be02fc317800a801b1cdc33283710d7208ac6d2876b026e14a41c3857d01960d0404781a51eb60032005c05f001e0dc417f85f70de6000400580bf0de237ec6d280f701ba01dc03c828f03020cec006866b0c360ba446882b3095a12fc337886b069e222a06ec53107ea0dc435c822b045e1bc46d280eb057a06d409a8469027e060c09981c70c4902fe37883710d720bfc31c86650e6e129c017833b026e00b202fc00b00be01a600e80a90275017e00783710d7208ac117800b00020af402f81d90212060c234405f80021bcc00783710d7208ac11782bd001637ec36b821d1c360642017c82f0d29003e6b1800b8262003c31780010016003c6d2811502223c24253802f015202b4769817a805f0004005800f0a960dc435c8f091b4a0e3c01783bd031d00be10e811501ee00bc3ae82ab1a3a33e2017c19d0e8e00bc6df870b00422eea007c845000217dc379854b0c72002c6d2838f07de003c335857f09360ef4210845f02c63b240d7400f80160dc435c8da5043a045407b8f0900d2003c36b805f1b7e0c544d88ca71831003e230800f0fce10944f48c0280d32f640348480816b0bfc31c86ef06e21ae41158da5020602642a58115067604b40ab8169049e02d463f828503723b2424940698bee283c02f8517136201a460d866f183101a61db82ab1dc9017e5dd866f1779002e005841b00d218bc751800b083639e425786db0de617dc7548315106a140c40b80bf04c631dc06e85e700be03d206ec6f319da1bfc75488350d8e17dc1318c770bce19bc6df8829042e0c341be81ec817f1bcc75186db0016106c10e808b9b7e31da034c0010de617dc31c88bf18ee2c3c064865103d9002e21980010bee002c31786f300d2041413d805c80d315f42a0839b01e2091c2008e5d049a083c0348185082e35ca034c12d0dde0cec04c857d0a820dec7a483ff080a103477983f3017e038c2d98b970561002e00086f30bee18e41f5812703ca33b402e8b0f076a140c37f821d0cba037477240018002002c6d2837105fe09cc1158069011603bc6fd837105fe09cc115821d1b4a012c07d8107032a127416841958dae076402a81919b7e0c545dd40fb86e20422077c62f02160bfc13980b9015202ac1478f1d0c1d02e629584b705fe09cc025825b065605841f68eeb00ce09b2045c00b06e20bfc139821d0de601a404580631bf61b5c6df8da50de6018c6fd88ad106a1f8c07b856081170004317800b00d237ec04488ad106a12cc1b882ff04e6087436b8dbf1dc205346d280f70002022c199807b13a60a2c29d8198811737ec04488ad106a2034770814d05fe09cc10e86c703b219742bd813d0fa6) (ReplayFast.packedGroup 6 0x12bc28a85951111016e31b8631036600ac318863700b6023c5fe802b0c6e18c402d808f15ce03f401586370c62016c0478bf902620302075c3b70191030632b86ff179212bc28a859506da038427486c701920cb430983b518622ea2047c08f0bca063c07582230ce603040988bcc81831b7c37f85e5095e14542ca80c10e1a0c3c3f784f281831b7c37f85e5052a0c2c060405b805618c40c8805b15ce00ac0c8805b0c6e023e3ef8aee80b704c411186eb0a9e3bf438e86310c6e016c5fe8bb917f21bfc32b84e9011e3b9202dc63701fe016c5de8673178103fe5e886731799016e2f2863700b603ae6038657171610945c88b6c80b718dc37f867301d6085c188830b00b634ca075c5e5044618dc14a865d17562da400888b705f603dc02dc4ad01fd00ae375863702a603f46d283710d7208ac11782ff00561b3431880610a6e216c07580fb02c21c6c38986c303c6162c1d685e3074e0ec43a981b306e21ae410e85f7141e138c409843f05fa016c291818480b736941b886b904561724245842100b6075403241918c6e18c40c741538c6e0cdc0c881630ce618c40a941919402064431b85f70652058c31886ff0692088c49885e5089a0a52015c0fd0dd6064c17f8da50056009c2a183bf1dfa1c7418041938c6e0cdc0b18631032219cc0a941918c6218dc19b849502c728b46bf8aee82a724c41a48ae681fb03f431b863102a6058c7848195091e0d4c33984a482c7054c31b863102c611bc2868673177215c45f1416381fa18dc318854f02a606440b185f7046e0bc4098818f03260b8474581a50b8a16dc2e18e771d1a3b5c744419397ce15cc2ba8bab160a26a20bac4951451058e2fb81930ad2058a0a9c6eb01fa153c77e871f0c6218dc2fb81c703a600fc78481310d7205dc783821d01ee2c640a984ed0aae19cc23b41538cbe0bc40a9818f04ea05d45e8851517d505d667c86c70dfe0ee421b8560807f07a401f85f7046e197c178817503da1bfc6b781eb145907b632f8ee5052a17945738bf9144a01b417084cb1d15074e31b86310321071e37580fd0a9e3bf438e863705e218c42fb8195046e0b040e3803f03a607a62248d750ce6136a0e9c1d303d21bfc6b781eb85c2301a0f4c2950176179457341d3940228b437f80ba838f18dc0ca8631037106460c88aa4837313f401f8aa90dfe17dc56082a91541065617f8203022a11fa0bac4d702a72f040a98bb882c70f5c4fa8221150103f60b181950c6218dc07e817482bf0bfc0cb815f063e06d606b81a19d763c74057813a81fb0bfc375863705e217dc0c780fd1dfa1c4c38f84551e0e1ae408b819701ee119c2568505006e06140d081b397ce06965f1867317d506862fb8ac103422ef45fc85230fae133a0d0c19105c206845dc8bfd17ae148c2c88ea083431f4c3398813178210dc29184ce81fb1bac31b85f705fe144c29b819708aa0d8c4d985f7158206140d08bb9179226945b284af01f906862f287d3052a204c382843716b62d7443d898a832f0bfc25182f7022e041c0428eba83232a843398aa8830b061449a418f831e28a20bac63102f60cdc0ba81910309065637585f70a8618dc77e87130e3a1c7c318819505fe3c1c35c811b06ba02141098f8c832b0cdc0c2818f03230d241518ae6831f1254516411d8d820c14183824505da033408e4185926219cc49c417586d627c451689051402286c32f86ff02e906066988a7e82f728845718349125905ae480834912f1058e10e8163094600fa0b1c21d0dd600fc17f86b90f3a1c7c77e885b0a8618c40afc14b00c3018475b80dc80c30cec03082ac827b04f40acc23304d2379209ec26704ba09ac6f7412b89ee0cc208ccabd1aee25dc5688a91047a2ae2082cc7318de19bc63540f99b620fea00bc017048a1b0475d40f59bba10b40e840c98d8e3b941ad831309ba1f9409540498526074c1db8c3d05ce2dca005cc1d185a26f45b98c250b1a12d2000c5f70de60004005801f002a00740248239019238dc077c2ff0e5a1e72064c5f70002002c00a801f0472032417f86b90e561c9439388d300b903266b180498016005400f80010bee08e4024843300f201cc78486b900ba1c9443c40498bee00040058015003e08e421982af02620122060c6c70fa102ee11280c9011f370402a406d844a01563638d38801700040058dfb01de0534036834f13e211e432f8055143615e425c4055800203bc036834f08f2002c0a68055011e0e1c1da8a1f01f2289a047c00100da0d3c4f8865f01de11e4005814d1bf61b5c37f8a1d0a3e1dd42b78a1e80db002c06080ef029a01542da8dfb0dfe0004363891310be2174482836f0cbe0884047806d124e15e449082cb1dca0a5426584c50d4602ec495406d870e0ed40368ee4811f0004489865f029a37ec36b86f301ea386c04740f592262414110865f06de1bfc17f85f70afa041428980f501ae091c0428ebb0d661e4c78b83b5054a05aa082c9130cbe1b5c37f806d0ee903e62b780f881eb1ae402e871f0936057a077c055001603046fd82ff000217dc770872b05ee08741f180d701ee012c15d8085042603bc378833b06ee03d41a78a1b143e149401c40f58b0237ec493892b096200e428980f510a63c2c2c58291126a3cf4339847a81eb0dcc6fd86d70d8e0ae449940ef8002))) (q (q (ReplayFast.packedGroup 6 0x3004604867917f5002e243800a800700540088001000604c400984a305ee012c602802b05fe1b4c25186f103c60e44115837309ce0c9402f860d1b720fdc38a8717080e01940ee820507ce1f1479a88eb0346093c01f81f3054e0bd466d81a7014e009201fc2df0d1a22940f08d8d041100ae2fb80850472084c79e805e8027000c00a801306e21ae41158da5017203ea009c003002217dc015805f0026035c0258085159e3cf2009c0010022005402f800300560bfc35c87250e321c9c01f8013002200041788b19027a28aa009c5f7022635dc0a886c700260d6c26e82ff0da636e407b86f10c3603a415982011802041402284ad1506095c6798428807f042c164402b800200442fb811302a21bc400a82ff0d8e0c7c1418d77043a1c9438c87270c7236f4009838b19f23b941dd86bd088e107c2fb81130de20fd431283b50bee0f8c10e816d008e2b2c679804880171bbc0b6805b0675000e00a82ff002200042fb800b1e123b8425182f70aa2018c01581e30c721bbc02a80350b52037c00184df035e112c753402b9e12065c377863880170054005801100020e241b886b9043a355422e400b8022005436980010bee107c178800b07c6035c01b86ef005600fc08a816903e63b6c14e403f802200042fb8113083e0bc4005803700561bbc10e81511aee00fc78d805b00860cd40e481f702ce1514204801304e1016e78d86ef01ae0214567837b039207dc204840d02cd00fe00a82ff05061c9c38c8725002200042fb841f05e2002c01b802b0dde035c10e86d3067604b4042824f000a011c0a884651aa61172015c6ef0bee035c1f1801505fe3aec04280470096013c00a82ff05061c9c3928011000204ec33f80b101be33cc3ca844b1d3d002e17880010022107c2fb811302a2005417f86d30d8e1ae43ce87250e321c9c6bb80f7006e00fc78d8f051ad2016c08a81030186004c045813307320d6c0148147075e037c3f987e508c63a7c01583831802109c005405b8f3a0bfc19a80558dde037201fc6ef002a004400082ff067609fc3aa8b6b0b52037c74c8e9d06b239a201bc01100bd00ae4e681c516f1007e048819a802b00040088aed002200040158015003e33b445f8c050cde31da00ac01f0056000400889ab19ba33b437f8037177e15e400a85030afe00fc6028df7039e01543288c7680ab15e408086c701920eec1da844100d100fe2bc81010dfe004400086571a36015201bc037000200444d58cdd19da1bfc01586c7007e301409381e5076a140c32e857b0c5e3b940c3822314e100fe015857d003e152c00080111356337437f86c70cae00fc281857b00b601546e08ee680b700440008d1a807f15f42a583c90cea3c5c24d80e317ba281425684230ade098201bc001002200ac00f80370a962a9c32f89ab19ba33b437f803f0cbe33b437f857d03ca016c05d4069833201ec15f405b8af6140a01bc00100222a9c6b289ab19da1bfc015801f0d8e107c0db85030afe152c0088001154e197c4d58cdd006e00fe5df81010af201b201bc65f0022000403880ba805700440008aed002238b40008cef18ee28ac1118dd319f1008e6bb86c712e6285453e8a4f14ee296c328823c803f004471b40158cba03aa008c5f70dd6004400f8015004600ac17f80370e663bf40ad8e47063d00de015802300221bac2fb887505fe02ac03b86eb0e361c7c147817102ee0cea015c6370022008c01585f7109e15340a2805b006e18c401f81b880b7153c011402b8bee004442780230a9a02ac05086c70a8e080c38e871f0e66212c09882e505ea0b0444688b1005627741dc843d0646088c67c88c4805717dc427887f10fa031405d4023802202a400e85f7004600ac2998248805700ac00e8015003e03bc11c8da5023e0dc4054807300ee1bac3668d7910e2130c38b8f831dfa18b4034882f1bb611ac095402b8dd600ac39a853e805702b40548069064216bc38e86e907fe14b2011c6eb0a9200ac2fb8011109e028400a8067015201cc00e80750046048c0fc84a902d6062c13589b6804700ac00880ad015217dc0118079025e16bc02d407980d2004202dc84f0156028403c807300ee051419b82f50302212409282e11c461564746402b9102004637585490021005e17f815f1b4a0dc4030822b0d710046008803700550046015801101fa36941b886b9009608ac7588ee1116e3542008c02b006e005c01589dd021e00445d2401782f600ac00b873300b6080c01b405b805615a4011c023143d005e0158571002e2ef45e086730c622ee200bc02b002e15d42b4857301c2043c3188011184e067c3398c22802f18c400b402395c20d244954017866e058c01585710aea03f4375808f1dfa1c6c38f80c100b6159c2fb811d0046005c33a8673033d008e068820d048e08ea00bc0171d76008c06640c182d6259a047c02b0ae2150c02dc673177100ae07e802b00b63694060808f0c6206ca060c6eb0e66056c77e408f8056016c07e808f018218c45fe40c18d9a03f4015805b071e0bfc37580c11dfa1c4c477873b06e21ae40ca8da51e120c5c0478309028600041928631026204b40b484210b622ee41a88bc90f4a14542ca8f511d4e3d4c75240c18a9e00aa047c3710d7208746d280f7032a04c40478bc1180e0e145e8408f8dbe19cc5de8bcd09aa) (ReplayFast.packedGroup 6 0x329a01bc637005f00045fa8bed0ce62fc200bc001002e00ae12f8bf2802f0bfc36986eb002e00ac030810b03423aec35c82190e3e1c6419f86c280570bfc18f8da5036900a64f28b8d193211640dd81731cc500961058420802b00543158024802b009431a8633002900960008025019e18c45f940258002033c5f68bf31b5a19cc5fa4015804a00542468bfa804b10c4602402383c219ea00dc5ed026a00a200ac67319d9004e2be854108023ac41e382a0801f003c3ba401180722f52007cd9b154500366578cad0ce632aa001c16f05d5000600180110002232a001c00d0262003c3178011002a000c006800f002617dc1c785f107de0dec127812d071a02d2009c00f001a000c00a80110002004c31785f71aee035c1f1821d1e12054437782ff0da6107c178801b05323c1c0bb81bf02d207cc14e81fd004a23b410986ef06760dec78d8d6902f2126c38d8ca4803717dc01d8d77043a3c2417f86d30e4e0c6400d8023004b020c2fb803b0d8e0e040be8ee519f2012456540239aee150420882b705b9006e39387190e3e1c942fb80d70dde152c1818179093618f42eb805103f610541e68b008027004400a800d1e120004001800f05fe1b4c35c879d055e030c38c87270206022c05e802907560e9401580230bee00ec0e88d7702a21b1c20f82f102320e04110817d1d0a0624024400f802a0034784800300220004009821d001e369408a803700360e242fb83db1aee009200dc7371b4a3c242bf805300823f4c812400f802600540068f090006004436985f707c6006c18c8111022a18e400780a5015e02cc6b483f9005e15fc1ee85b30a96129c01f402f8bee01041ee802e80831cdc25081650cc610d201fce1d1a75003e2fb8639007e15fc06a800f204900fe39b85f707ba152c253802f0e461a5427782ee805f129c2a5873700561a9c2eb402b8a960482012c0831dca0a542f28b3c803717dc00880150006003400982ff050618e400d80b3015e1c7c2fb86390e4e035c2d98df705c633f200dc7270e3e003c15a4019841a00aa009c00d0006004400a85f70d721e74393863902ae37da007cef71bed0036001801505fe1b4c2fb800d0dde004c00782f7027e00640f18db907ee04dc00d824f0c49006e389858111d2021a00cc2f7027e045c25180851e79003e001801505fe00641b8800f03510066009800d0006005417f80110da600042fb801908aa0d8c392871f0e321c9c6dc801b043a0094023804f007d009637786d3004a191a00dc001002200542fb82ff00060034009801908aa2a9c36987191b721c9c39283630f3a006c022804d145633cc600822106fd006e00680150bee000c00980190f3a04d408f40198dde0bfc2be884d0a1e12dc16b85290e261c6404a86b907c602146c1833b0136015c6964013801a1bbc0018015002200042fb80131dc2128c17b8107022e065c10e822b01ee00a46a68c0103062efc6ee802e8027005417f801306e206a400a801306e21ae411782ff001a369402a824d057a000a009c011000200546bb800d0dde000c17f86d30bee2a9c0a8803b002611543928719003e30041108bbf0032035c75d8005010a011c040801a807f2efc6008cf300370b345d640198002004400a8d7702a217dc01d801f154e088417f84550e4e1c943ce80f700aa006c00c8045009a2efc60081d11a9a33cc017c0f91759007e488803f12e5006600a879d0bee0bfc22a87190dde1b4c2424013801a005417f85f700263c1c35c805502360212009c003001a1bbc00a82ff0da617dc38c80c700260c6406b8ebb000a0702009c2ff0da61e7410d82cf072d00360018015002217dc009800d1dc2128c1b982f7022e03dc05f86f1002a0bfc00886d3000217dc31c8085067630045df80191e363b648128067003d00662fb864701aa12b409c8bac801b005400180130de20bfc36985f7001a03ec22a871f0e321c9c00c83e3088a009635e82ff0da604dc2808250803317dc0008011002a18e417f84550de20064515400d802a000c009801100020094006806e804b000c009852905ae12dc426857d002a1bc417f85f7004a1ae41f18467010a360c389833b012a3c6c6b4809a804b000400880150006004c553852905ae21342be86f105fe1c7c38c8319012a231c1ae80c704320cec78d8ed91ad204f41468e2502aa244200cc00100222a9c110801505fe1e740a5802b00320cec0208ed902b1004e0018011002a1b4c00085f700263b84251837305ee005c10e80f70d5e01bc06a8c01175a2efc70d82c28027000c00980110002005407b82ff0da600941b886b904560184357806f0cca03540658d4d18022eb409c8bbe804b004400080151aee0bfc36985f702a200ec31c8737004a1ae422a821d0096035c2be821f010a2c4c75d86af02fe03540178c010d1e3ccc0938641013d00be4b98a7108da28da012c5f70002004400a8639154e0c645158221004a00640268045057e016a015c73704a60b4c15a40258bee090c31c4019802a039407740138006005417f8011000217dc18f82831b4a0874392871f0e321c9c06b806f0026016c250802f004a0064015405b98020e240418cf8807f293c04b8a44805700947c281cd0bb9009630781bd03961772009c013042608340768f8c802708e402781268007000c31780110002)) (q (ReplayFast.packedGroup 6 0x2f7431b863117b619cc5eb400d8d8e0d1a005c001006100260008d80800f2134019400580022cc2001c395000300140988005002a3c240018001000e1534461889b1162057446581410eae016468e847d0081001e0018001000e18ac4614007800602b40548015051e001478482ff0156028400088cf0676312c37588c3079618cc4d982771186226c0ae88b1001d00160018015000a2184465834f1101001600386290009001e17f8003015a02ac05480a1003a233c147860e800b000c00088c28007001431580030262004c002c003026200540018005001200b437882ff000e1c6406386b900960034319800a801b019c01a8f1b0675002e0ee847117ee19cc7bf4007802a0014001800b0c66001a005c0090096002a003c015000a001c03786350009002e116801b0359002617f86d3063e0a0c11682350e32006c03f40058006000400287130262216c0154005800604c400280010c6e00aa002c0030262000400a802b00061bc442d871f1e0e1ae402580f70a660bfc36986f9000a2edc09a811f0012078c11584bd07da18540b08eeb00ce0092004c6f108ce12b422d86c9001210dc267800d0a4625744b0867312c5002613c83e915820ee2002c6f10da612dc10880b8800700143178002800b000c3158011002a0014081800302222b3c005838f00120fbc1bd4009802a00447848005022a03dc004802f0206000c005838f004e0dc435c86ef05fe1b4c1278035002e04b41f78c7f08420e8c01140179e12045407b854b005d002e00a8011000a045407b8f0900020bc40048039005e152c0058169003d002e00a81030006044456781151e121bbc17f86d3000209340bb808508a61c9438c830301ce0d940d7827f1ad2020402e8028800b005417f8da5063e004478480010012002c00b80050032152c17880431446007e01d82748033004400a8f090012002c00b800305fe0a0c38c80050dde0cec096838d0166152c18f827d1e36075c0008da504f20bc41f187270e3e1c9406b84cd0da6391c5678467011a10645ce84ad15820f7c1ff840d03f6175c1f0831b0b160e743f78019144603cc04f8cc0803309d42788a4a800b00540088f090012002c00b82ff05061c646d2831f01ae000c37786d3049e00d4002812d0606152c63f8288802f00046d28279099a0e4c5f983b315820102005c01505fe0a0c39387191b4a0c7c06b801100061bbc369800b0a823e1c1cd800507fe0dea005c01500223c246d282ff063e000c14187270015004e000863100550046000802b001318c4001c01500063c240048633002d0026004801500063c2425182ff05ee041c0d086eb1dc2386c2518f0905fe0bdc08381a10daa3b8475488350fc637ec07b81e701e1002600a80031e12005c319801500063c2425182ff05ee041c0d086eb00dd000e0088633002200540018013005a0874004803f003234740ce86c501ee007c24086ff0132092c20e80a30a2e2a6427f899c803f34740228ea9106a1f8c01040198032005401f819d002200b400180091a5a004c18c8235045a045415e81d9029a37ec04487390af6007c32681e7006d007e08a80891bf60bfc030817f09b2007a022cd1d0abe0ff41658bc0806f11e403e401f8b5207d437f814d0af605740738355031a198404e400980260054001801101ee00b401b803f033a01140a080091d5220d43f1801e808b0c64084403f80220064319806e806f00443338013002a000c18c8235045a006417f8115057a160c03086330e7205fa00fc15d17b226cc1a680211776195454b40038026005400c80110d721c9438f8727006e00fc001811102061d9c175815703e1000e00180071aee1ae4393871f0e4a0d8c016814b02de2a9c17586330816007c0f882f10292094c09e403f80260054008802d006e024c00c80071aee1ae439283631aa6000c5538a2b007e0444081876705d618cc205840f05e2107c1b382db027a0e045b5883102fa0a34600826b05cd00fe07b816f00c62efc5d682eb0cc2053a001c6b90e4a0abc1e78002806f005435c87250022004c01b811102061d9c64e40378d721c940b78c9c8027005400c8011005a0bfc18f815d043a08b411a8037007e004c0238633008a1b140ef8d1d00922ab416a8481083a1bfc05185171532267427f8ba08093077c24883c501321dd2022c21d0089011e0168140807f004400c8633007d007e51b8661003d01165538d77083e2eb45df86c9036e26aa01fc06f1bf6079c0ba4037802a004400c8037007e00b40ae863317b226cc007800901a60f643368378801f01bc0ef800e8083077c3ba403f85fe0a0c393831f1c5604a47614037802a004400c802d006e00fc31982f100c615440fa8c1f067226cc020827501b220e40a689aa808305745158a2913e2124432d8354807f0bfc18f860705fe0c7c0d082830e321b4c737403785fe0c7c11a822d079e06c2016c37104621ae200cc635002300540008037003200b46d280f717e603cc5fa8011176d00be000839317e62fd45e38ca7176d00b600080370886006413c8bf303be03cc4d18bb70af2070c3ba4019805e005401b801705fe0abc08a82831b4a1c9438f8727007e150400c8e8318961384253802c807f000413c84cd17e6268c5f08bc70aea070c035403b81e62fca01cca4b12e229ac5348a3f0af2) (q (ReplayFast.packedGroup 3 0x472a88bf135600f4007400d800a0d1431b8003002222fc1c48b6b0012000472a89ab0e6e152c60486ff0c662fcc2608bbf001e03d40b9803d0b46162c22b8297001a2eb2008c633000a0d1431b8bf30d8e002460486e30dfe000c0008be900222efc0098373021a34d43e580b7043a0be472a862f17f6095411f85e51c8200545e785391d2a132c2638ce4802b12bc2ca859c802718dc002834513562dac31b8005068a2fa460480db001d00460028345181211d45b5800f01b626aa004c005068a002431b8aec800b004400580048013002419e801180022ccc3188b2b000218dc3398b2e801f00045928bdf068a) (ReplayFast.packedGroup 2 0x618dc000863100050006000818e800700040058a2a800300141a2800300023014604866f1801000e000863103563fb4000c009000a0d1431b8003002200040068bbe8003000408a8006801b00141a286370022000c00681db16d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33130 : (runProg 6 (evenMask 217) (s33130,get4 s33130 0) p33130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h55 h64 h75 h84 h93 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s33130 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2585,Z6887,Z2585,Z2585⟩⟩,⟨⟨Z269,(R (R (R Z4140 u32 32) u84 84) u96 96),Z269,Z269⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5200 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),Z5800,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u55 Z2849 55),Z7506,(R u55 Z2849 55),(R u55 Z2849 55)⟩⟩,⟨⟨Z459,(R (R Z4738 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5386 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u75 Z2225 75),Z6008,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z646 u93 93),Z4950,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1577 u32 32),(R (R Z5561 u93 93) u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2390 126),Z6416,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z877,(R (R (R Z5120 u32 32) u84 84) u96 96),Z877,Z877⟩,⟨(R u100 Z1866 100),(R Z5727 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2649 116),Z6942,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4288,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5242 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2070,(R (R Z5832 u109 109) u117 117),Z2070,Z2070⟩,⟨(R u57 Z2945 57),Z7727,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z489,(R (R (R Z4813 u32 32) u93 93) u96 96),Z489,Z489⟩,⟨Z1339,(R (R Z5433 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2254,Z6076,Z2254,Z2254⟩,(R u126 Z3206 126)⟩,⟨⟨Z699,(R (R Z4984 u32 32) u96 96),Z699,Z699⟩,⟨(R u65 Z1689 65),(R (R Z5599 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2426,Z6504,Z2426,Z2426⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R (R Z5153 u84 84) u117 117),Z938,Z938⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5753 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2726,Z7098,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4444 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5299 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u109 109),(R Z5858 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4859,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u28 Z1398 28),(R Z5465 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,Z6240,Z2281,Z2281⟩,Z3322⟩,⟨⟨(R u71 Z740 71),(R Z5013 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1741 100),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2463,Z6640,Z2463,Z2463⟩,Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4000 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z975 28),(R (R Z5174 u84 84) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1974,(R Z5779 u117 117),Z1974,Z1974⟩,⟨(R u62 Z2792 62),Z7334,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,Z4584,Z387,Z387⟩,⟨Z1195,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1195,Z1195⟩,⟨Z2186,Z5902,Z2186,Z2186⟩,(R u57 Z3030 57)⟩,⟨⟨(R u75 Z581 75),Z4891,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1472,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1472,Z1472⟩,⟨Z2319,Z6320,Z2319,Z2319⟩,Z3390⟩,⟨⟨(R Z784 u32 32),Z5040,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1779,(R (R Z5632 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2506,Z6764,Z2506,Z2506⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2602 116),Z6892,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z289,(R Z4171 u84 84),Z289,Z289⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R Z2024 u119 119),(R Z5812 u117 117),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2881 55),Z7517,(R u55 Z2881 55),(R u55 Z2881 55)⟩⟩,⟨⟨Z473,(R Z4761 u84 84),Z473,Z473⟩,⟨Z1288,(R Z5399 u117 117),Z1288,Z1288⟩,⟨Z2232,Z6029,Z2232,Z2232⟩,(R u62 Z3190 62)⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5571 u93 93) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2396 u109 109),Z6432,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3521⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3835,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z887,(R (R (R Z5124 u32 32) u84 84) u96 96),Z887,Z887⟩,⟨Z1885,Z5733,Z1885,Z1885⟩,⟨(R u116 Z2694 116),Z6978,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4340 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1115,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1115,Z1115⟩,⟨(R u100 Z2074 100),(R (R Z5837 u109 109) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u75 Z522 75),(R (R Z4829 u32 32) u96 96),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1352,(R (R Z5437 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2269,Z6108,Z2269,Z2269⟩,(R u126 Z3210 126)⟩,⟨⟨Z703,(R (R Z4988 u32 32) u96 96),Z703,Z703⟩,⟨(R u65 Z1698 65),(R (R Z5603 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6516,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5158 u84 84),Z943,Z943⟩,⟨Z1927,Z5759,Z1927,Z1927⟩,⟨(R u55 Z2735 55),Z7141,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4461 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5307 u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2145,(R (R Z5865 u117 117) u127 127),Z2145,Z2145⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u28 Z560 28),Z4866,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1408 28),(R Z5481 u109 109),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2285 100),Z6260,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3351⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5017 u117 117),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u100 Z1749 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2475 u64 64),Z6664,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3661⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,⟨Z982,(R Z5181 u84 84),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z5783 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z7350,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4632 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5348 u32 32) u96 96) u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,Z5930,Z2194,Z2194⟩,(R u121 Z3047 121)⟩,⟨⟨Z599,(R Z4910 u84 84),Z599,Z599⟩,⟨(R u62 Z1510 62),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2351 62),Z6340,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454⟩,⟨⟨Z795,Z5048,Z795,Z795⟩,⟨(R Z1790 u36 36),(R (R Z5636 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2518 57),Z6795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5110 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1857 100),(R Z5713 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u55 Z2626 55),Z6896,(R u55 Z2626 55),(R u55 Z2626 55)⟩⟩,⟨⟨Z296,(R Z4200 u93 93),Z296,Z296⟩,⟨Z1088,(R Z5233 u93 93),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z5818 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u116 Z2922 116),Z7582,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z480,(R Z4766 u84 84),Z480,Z480⟩,⟨(R u28 Z1300 28),(R Z5413 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z657,(R (R Z4975 u93 93) u117 117),Z657,Z657⟩,⟨Z1659,(R (R Z5577 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2404,Z6460,Z2404,Z2404⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z5142 u84 84),Z908,Z908⟩,⟨Z1895,(R Z5739 u117 117),Z1895,Z1895⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7017,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4392 u93 93) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,Z5266,Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u75 Z529 75),(R (R Z4833 u32 32) u96 96),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1379 75),(R (R Z5441 u32 32) u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u100 Z2273 100),Z6124,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z5004 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),Z6580,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3606⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5164 u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1937,(R Z5766 u109 109),Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z7159,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4516,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5312 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2161,(R Z5869 u117 117),Z2161,Z2161⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z564,Z4874,Z564,Z564⟩,⟨(R (R u28 Z1417 28) u32 32),Z5488,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2291,Z6276,Z2291,Z2291⟩,Z3372⟩,⟨⟨Z759,(R Z5031 u109 109),Z759,Z759⟩,⟨(R u100 Z1753 100),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2487,Z6715,Z2487,Z2487⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4069 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5185 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5787 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u55 Z2828 55),Z7379,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4645 u109 109) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5367,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2211 u11 11),Z5972,(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R u121 Z3060 121)⟩,⟨⟨Z606,(R Z4915 u84 84),Z606,Z606⟩,⟨(R u126 Z1544 126),(R (R Z5538 u93 93) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2360 62),Z6360,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨(R Z805 u96 96),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1796 100),(R (R Z5640 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5721 u117 117),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2642 116),Z6920,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4264 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R (R Z5238 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u100 Z2061 100),(R Z5826 u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2939 57),Z7640,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,(R Z4791 u109 109),Z485,Z485⟩,⟨Z1331,(R (R Z5423 u93 93) u109 109),Z1331,Z1331⟩,⟨Z2246,Z6056,Z2246,Z2246⟩,(R u126 Z3199 126)⟩,⟨⟨Z678,(R (R Z4980 u32 32) u96 96),Z678,Z678⟩,⟨(R u1 Z1674 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2413,Z6476,Z2413,Z2413⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R Z5147 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u109 109),Z5745,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7064,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4428 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z5283,Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u75 Z1387 75),Z5458,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u100 Z2277 100),Z6144,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5008 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),(R (R Z5612 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2456,Z6604,Z2456,Z2456⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨(R Z969 u67 67),(R (R Z5169 u84 84) u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,Z5771,Z1954,Z1954⟩,⟨(R u62 Z2786 62),Z7303,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4556,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5332 u93 93) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z5878,Z2175,Z2175⟩,(R u57 Z3020 57)⟩,⟨⟨(R u75 Z574 75),Z4887,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1461,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1461,Z1461⟩,⟨Z2310,Z6300,Z2310,Z2310⟩,Z3384⟩,⟨⟨(R Z779 u32 32),Z5036,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1757,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1757,Z1757⟩,⟨Z2502,Z6720,Z2502,Z2502⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4112,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1049,Z1049⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5794 u109 109),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u55 Z2836 55),Z7457,(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨Z441,(R Z4707 u127 127),Z441,Z441⟩,⟨Z1235,Z5375,Z1235,Z1235⟩,⟨Z2220,Z5988,Z2220,Z2220⟩,(R u116 Z3114 116)⟩,⟨⟨Z620,(R (R Z4939 u32 32) u96 96),Z620,Z620⟩,⟨Z1566,(R Z5549 u93 93),Z1566,Z1566⟩,⟨(R u62 Z2367 62),Z6384,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3498⟩,⟨⟨(R Z809 u96 96),(R Z5068 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1817 u67 67),(R (R Z5644 u32 32) u96 96),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2567,Z6835,Z2567,Z2567⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5080 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1849 100),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2586 u52 52),Z6888,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z270,(R Z4148 u84 84),Z270,Z270⟩,⟨(R (R Z1074 u93 93) u117 117),Z5201,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5807 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u55 Z2850 55),Z7508,(R u55 Z2850 55),(R u55 Z2850 55)⟩⟩,⟨⟨Z469,Z4749,Z469,Z469⟩,⟨(R u121 Z1271 121),(R Z5390 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,Z6012,Z2226,Z2226⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4953 u32 32) u96 96),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1578 u32 32),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2391 126),Z6420,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R (R (R Z5121 u32 32) u84 84) u96 96),Z879,Z879⟩,⟨Z1871,(R Z5729 u109 109),Z1871,Z1871⟩,⟨Z2655,Z6953,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4292,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,(R (R (R Z5243 u32 32) u96 96) u117 117),Z1110,Z1110⟩,⟨Z2071,(R (R Z5833 u109 109) u117 117),Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z7783,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z490,(R Z4816 u93 93),Z490,Z490⟩,⟨(R Z1340 u92 92),(R (R Z5434 u32 32) u96 96),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2255,Z6080,Z2255,Z2255⟩,(R u126 Z3207 126)⟩,⟨⟨Z700,(R (R Z4985 u32 32) u96 96),Z700,Z700⟩,⟨(R u65 Z1692 65),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,Z6508,Z2427,Z2427⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R Z5154 u84 84),Z940,Z940⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨Z2729,Z7114,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4448 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5300,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2136,Z5860,Z2136,Z2136⟩,(R u121 Z2964 121)⟩,⟨⟨Z546,(R Z4860 u109 109),Z546,Z546⟩,⟨(R u28 Z1402 28),Z5466,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2282 100),Z6244,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3326⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5014,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1743,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1743,Z1743⟩,⟨Z2465,Z6644,Z2465,Z2465⟩,Z3647⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4008,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z976,(R (R Z5177 u84 84) u127 127),Z976,Z976⟩,⟨Z1975,Z5780,Z1975,Z1975⟩,⟨(R u126 Z2812 126),Z7337,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4595,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),(R (R Z5345 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2187,Z5906,Z2187,Z2187⟩,(R u57 Z3031 57)⟩,⟨⟨Z583,(R Z4893 u127 127),Z583,Z583⟩,⟨Z1500,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1500,Z1500⟩,⟨Z2320,Z6324,Z2320,Z2320⟩,Z3443⟩,⟨⟨Z785,(R Z5041 u127 127),Z785,Z785⟩,⟨(R Z1787 u36 36),(R (R Z5633 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2507,Z6770,Z2507,Z2507⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1853 100),(R Z5709 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2611,Z6893,Z2611,Z2611⟩⟩,⟨⟨Z293,(R (R Z4176 u84 84) u117 117),Z293,Z293⟩,⟨Z1078,(R Z5218 u117 117),Z1078,Z1078⟩,⟨Z2030,(R (R Z5813 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u55 Z2882 55),Z7518,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨Z476,(R Z4763 u84 84),Z476,Z476⟩,⟨(R u28 Z1289 28),(R Z5404 u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u75 Z2233 75),Z6030,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u62 Z3191 62)⟩,⟨⟨Z653,(R (R (R Z4966 u32 32) u93 93) u96 96),Z653,Z653⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5573 u93 93) u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z895,(R (R (R Z5125 u32 32) u84 84) u96 96),Z895,Z895⟩,⟨Z1888,(R Z5734 u117 117),Z1888,Z1888⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6988,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4344,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,Z5262,Z1116,Z1116⟩,⟨Z2080,Z5838,Z2080,Z2080⟩,(R u121 Z2950 121)⟩,⟨⟨(R u75 Z523 75),(R (R (R Z4830 u32 32) u96 96) u109 109),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1359,(R (R Z5438 u32 32) u96 96),Z1359,Z1359⟩,⟨(R u100 Z2270 100),Z6112,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u55 Z3228 55)⟩,⟨⟨Z704,(R (R Z4989 u32 32) u96 96),Z704,Z704⟩,⟨(R u65 Z1700 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u109 109),Z6524,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,(R Z5159 u84 84),Z954,Z954⟩,⟨Z1928,(R Z5761 u109 109),Z1928,Z1928⟩,⟨Z2744,Z7148,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4464 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5308 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z5866,Z2151,Z2151⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z561,(R Z4867 u127 127),Z561,Z561⟩,⟨(R u28 Z1409 28),(R Z5482 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2286 100),Z6264,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3353⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5018,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u100 Z1750 100),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2477 u64 64),Z6676,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4036 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5182 u84 84) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),(R Z5784 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z7364,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4633 u109 109) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R (R Z5349 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2200,Z5942,Z2200,Z2200⟩,(R u121 Z3048 121)⟩,⟨⟨Z602,(R Z4911 u84 84),Z602,Z602⟩,⟨(R u62 Z1518 62),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2354 62),Z6352,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3456⟩,⟨⟨Z797,(R Z5050 u127 127),Z797,Z797⟩,⟨Z1791,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5714,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u55 Z2630 55),Z6897,(R u55 Z2630 55),(R u55 Z2630 55)⟩⟩,⟨⟨Z298,(R (R Z4204 u32 32) u96 96),Z298,Z298⟩,⟨Z1098,(R (R Z5234 u93 93) u127 127),Z1098,Z1098⟩,⟨Z2054,(R (R Z5819 u109 109) u117 117),Z2054,Z2054⟩,⟨(R u116 Z2923 116),Z7584,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z481,(R (R Z4771 u32 32) u96 96),Z481,Z481⟩,⟨(R u28 Z1302 28),(R (R Z5414 u117 117) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,(R u126 Z3195 126)⟩,⟨⟨Z663,(R Z4976 u93 93),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5578 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,Z6464,Z2405,Z2405⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R (R Z5144 u84 84) u117 117),Z909,Z909⟩,⟨Z1897,Z5740,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7031,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4405 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,Z5275,Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z5846 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u75 Z531 75),(R (R (R Z4834 u32 32) u96 96) u117 117),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u75 Z1381 75),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2274,Z6128,Z2274,Z2274⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z714 7),Z5005,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1706,Z1706⟩,⟨(R (R Z2453 u109 109) u127 127),Z6584,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5165 u84 84) u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1948,(R (R Z5767 u109 109) u127 127),Z1948,Z1948⟩,⟨(R u62 Z2780 62),Z7163,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4524 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R (R Z5314 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2162,(R (R Z5870 u117 117) u127 127),Z2162,Z2162⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u28 Z565 28),(R Z4876 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1450,(R Z5495 u117 117),Z1450,Z1450⟩,⟨Z2299,Z6280,Z2299,Z2299⟩,Z3373⟩,⟨⟨Z769,(R (R Z5032 u109 109) u117 117),Z769,Z769⟩,⟨(R u100 Z1754 100),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2489,Z6716,Z2489,Z2489⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4072 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R (R Z5186 u84 84) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u55 Z2830 55),Z7384,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4648 u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),Z5370,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2212 u11 11),Z5976,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3071⟩,⟨⟨Z609,(R Z4919 u84 84),Z609,Z609⟩,⟨(R u126 Z1545 126),(R Z5540 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 Z2362 62),Z6368,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨Z806,(R Z5062 u84 84),Z806,Z806⟩,⟨(R u100 Z1797 100),(R (R Z5641 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2548 121),Z6814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R (R Z5117 u32 32) u84 84) u96 96),Z859,Z859⟩,⟨(R u100 Z1862 100),Z5722,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2643 116),Z6923,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4276,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1105,Z1105⟩,⟨(R u100 Z2067 100),(R (R Z5828 u109 109) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2940 57),Z7674,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,(R Z4795 u117 117),Z486,Z486⟩,⟨(R Z1336 u92 92),(R (R Z5427 u93 93) u117 117),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2248,Z6060,Z2248,Z2248⟩,(R u126 Z3201 126)⟩,⟨⟨Z680,(R (R Z4981 u32 32) u96 96),Z680,Z680⟩,⟨(R u1 Z1675 1),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2415,Z6480,Z2415,Z2415⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z914 u84 84),(R Z5148 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5747 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u55 Z2722 55),Z7068,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4432 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5287 u109 109),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4855 u117 117),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R Z1389 u92 92),Z5459,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2278,Z6152,Z2278,Z2278⟩,Z3318⟩,⟨⟨(R u71 Z733 71),Z5009,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u36 36),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2458,Z6620,Z2458,Z2458⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,⟨Z971,(R (R Z5170 u84 84) u109 109),Z971,Z971⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7308,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4560 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5341 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z5890,Z2180,Z2180⟩,(R u57 Z3021 57)⟩,⟨⟨(R u75 Z576 75),(R Z4888 u127 127),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1464,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1464,Z1464⟩,⟨Z2313,Z6304,Z2313,Z2313⟩,Z3385⟩,⟨⟨Z780,Z5037,Z780,Z780⟩,⟨Z1758,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1758,Z1758⟩,⟨Z2503,Z6732,Z2503,Z2503⟩,Z3690⟩⟩,⟨⟨⟨Z247,(R Z4120 u127 127),Z247,Z247⟩,⟨Z1050,(R (R Z5191 u84 84) u127 127),Z1050,Z1050⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R Z5795 u109 109) u127 127),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u55 Z2838 55),Z7483,(R u55 Z2838 55),(R u55 Z2838 55)⟩⟩,⟨⟨Z452,(R Z4712 u117 117),Z452,Z452⟩,⟨(R u57 Z1242 57),Z5379,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2222 75),Z5996,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R Z3120 u92 92)⟩,⟨⟨Z621,(R Z4944 u109 109),Z621,Z621⟩,⟨Z1568,(R (R Z5558 u93 93) u127 127),Z1568,Z1568⟩,⟨(R u62 Z2368 62),Z6392,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3500⟩,⟨⟨(R Z810 u96 96),(R (R Z5069 u84 84) u117 117),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1845 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2581 u52 52),Z6852,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5081 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5650 u32 32) u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2589 116),Z6889,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z271,(R Z4152 u84 84),Z271,Z271⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5209 u32 32) u96 96),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u55 Z2851 55),Z7514,(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨Z470,(R (R (R Z4755 u32 32) u84 84) u96 96),Z470,Z470⟩,⟨(R u121 Z1276 121),(R (R Z5393 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2228 75),Z6016,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4955,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1579,(R (R Z5563 u93 93) u109 109),Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z6424,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z5122 u32 32) u84 84) u96 96),Z882,Z882⟩,⟨Z1876,(R Z5730 u109 109),Z1876,Z1876⟩,⟨(R Z2665 u119 119),Z6955,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4320 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1113,(R (R Z5244 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2072,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z7827,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R (R Z4827 u32 32) u96 96),Z491,Z491⟩,⟨Z1341,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1341,Z1341⟩,⟨Z2258,Z6084,Z2258,Z2258⟩,(R u126 Z3208 126)⟩,⟨⟨Z701,(R (R Z4986 u32 32) u96 96),Z701,Z701⟩,⟨(R u65 Z1694 65),(R (R Z5601 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,Z6512,Z2432,Z2432⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z5155 u84 84),Z941,Z941⟩,⟨Z1925,Z5755,Z1925,Z1925⟩,⟨(R u55 Z2731 55),Z7124,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4456 u32 32) u96 96) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,(R Z5863 u117 117),Z2138,Z2138⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z557,Z4861,Z557,Z557⟩,⟨(R u28 Z1403 28),Z5470,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 Z2283 100),Z6248,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3328⟩,⟨⟨(R u71 Z745 71),Z5015,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R (R Z5618 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2467,Z6656,Z2467,Z2467⟩,Z3649⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4012,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z978 28),(R (R Z5179 u84 84) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1976,Z5781,Z1976,Z1976⟩,⟨(R u126 Z2813 126),Z7339,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4596,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1205,(R (R Z5346 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2188,Z5910,Z2188,Z2188⟩,(R u57 Z3032 57)⟩,⟨⟨Z585,(R (R Z4900 u117 117) u127 127),Z585,Z585⟩,⟨(R u62 Z1507 62),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2321,Z6328,Z2321,Z2321⟩,Z3446⟩,⟨⟨Z788,Z5045,Z788,Z788⟩,⟨(R Z1788 u36 36),(R (R (R Z5634 u32 32) u96 96) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2509 57),Z6793,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z5106 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5710,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨Z294,Z4192,Z294,Z294⟩,⟨Z1079,(R (R (R Z5222 u32 32) u93 93) u96 96),Z1079,Z1079⟩,⟨Z2044,Z5814,Z2044,Z2044⟩,⟨(R u55 Z2888 55),Z7519,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨Z478,(R (R Z4764 u84 84) u117 117),Z478,Z478⟩,⟨(R u28 Z1290 28),Z5405,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2234 75),Z6031,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u62 Z3192 62)⟩,⟨⟨Z654,(R Z4969 u93 93),Z654,Z654⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5575 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2402,Z6440,Z2402,Z2402⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z899,Z899⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R u116 Z2697 116),Z7003,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4348,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,(R Z5264 u117 117),Z1119,Z1119⟩,⟨Z2083,Z5840,Z2083,Z2083⟩,(R u121 Z2951 121)⟩,⟨⟨(R u75 Z525 75),(R (R Z4831 u32 32) u96 96),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R Z1367 u11 11),(R (R (R Z5439 u32 32) u96 96) u117 117),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2271,Z6116,Z2271,Z2271⟩,(R u55 Z3229 55)⟩,⟨⟨Z705,(R (R (R Z4990 u32 32) u96 96) u127 127),Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6572,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5162 u84 84),Z958,Z958⟩,⟨Z1931,(R Z5762 u109 109),Z1931,Z1931⟩,⟨Z2772,Z7154,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5310,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2157,(R Z5867 u127 127),Z2157,Z2157⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u28 Z562 28),(R Z4868 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1410 28),(R Z5483 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2287,Z6268,Z2287,Z2287⟩,Z3357⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1751 100),(R (R Z5622 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2480 u64 64),Z6680,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),(R (R Z5183 u84 84) u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),(R (R Z5785 u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u55 Z2826 55),Z7366,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4636 u109 109) u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1224,(R (R Z5350 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2206,Z5956,Z2206,Z2206⟩,(R u121 Z3058 121)⟩,⟨⟨Z603,(R (R Z4913 u84 84) u109 109),Z603,Z603⟩,⟨(R u62 Z1519 62),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2356 62),Z6356,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3458⟩,⟨⟨Z799,(R (R Z5053 u117 117) u127 127),Z799,Z799⟩,⟨(R u100 Z1793 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2541 121),Z6806,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z5113 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1859 100),Z5715,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u55 Z2631 55),Z6898,(R u55 Z2631 55),(R u55 Z2631 55)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1102,(R (R Z5236 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z2055 u36 36),(R Z5821 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2928 u119 119),Z7601,(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨Z482,(R Z4785 u93 93),Z482,Z482⟩,⟨Z1313,(R (R (R Z5418 u32 32) u93 93) u96 96),Z1313,Z1313⟩,⟨Z2243,Z6048,Z2243,Z2243⟩,(R u126 Z3197 126)⟩,⟨⟨Z675,(R Z4977 u93 93),Z675,Z675⟩,⟨(R u1 Z1666 1),(R (R Z5580 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,Z6468,Z2407,Z2407⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,(R Z5145 u84 84),Z910,Z910⟩,⟨Z1898,Z5741,Z1898,Z1898⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7054,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1126,(R Z5276 u127 127),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z5847 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u75 Z535 75),(R (R Z4835 u32 32) u96 96),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1384 75),(R Z5456 u109 109),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2275,Z6136,Z2275,Z2275⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z719 7),Z5006,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5610 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2454,Z6588,Z2454,Z2454⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5167 u84 84) u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z7293,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4540 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R (R Z5871 u117 117) u127 127),Z2166,Z2166⟩,Z3018⟩,⟨⟨(R u28 Z566 28),(R (R Z4879 u109 109) u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1455,Z5496,Z1455,Z1455⟩,⟨Z2304,Z6284,Z2304,Z2304⟩,Z3375⟩,⟨⟨Z771,(R Z5034 u109 109),Z771,Z771⟩,⟨Z1755,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1755,Z1755⟩,⟨Z2498,Z6717,Z2498,Z2498⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z5187 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5791 u109 109),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u55 Z2833 55),Z7392,(R u55 Z2833 55),(R u55 Z2833 55)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4660 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5373,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2217,Z5980,Z2217,Z2217⟩,(R u28 Z3081 28)⟩,⟨⟨Z612,(R (R Z4924 u32 32) u96 96),Z612,Z612⟩,⟨(R u126 Z1546 126),(R (R Z5541 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),Z6376,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3488⟩,⟨⟨(R Z807 u96 96),(R (R Z5065 u84 84) u109 109),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1799 100),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2556 u117 117),Z6818,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R (R Z5118 u32 32) u84 84) u96 96),Z864,Z864⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5723,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2647 116),Z6928,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4280,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R (R Z5240 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u100 Z2068 100),(R Z5829 u109 109),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2942 57),Z7702,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z487,Z4797,Z487,Z487⟩,⟨(R Z1337 u92 92),(R (R Z5430 u93 93) u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2249,Z6068,Z2249,Z2249⟩,(R u126 Z3202 126)⟩,⟨⟨Z689,(R (R Z4982 u32 32) u96 96),Z689,Z689⟩,⟨(R u1 Z1677 1),(R (R Z5585 u93 93) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2417,Z6484,Z2417,Z2417⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z916 u84 84),(R Z5150 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5748 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u55 Z2723 55),Z7078,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4436 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5290 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z5852 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4857,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u28 Z1396 28),(R Z5460 u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u100 Z2279 100),Z6160,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3319⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5010,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u100 Z1739 100),(R (R Z5614 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z6632,Z2459,Z2459⟩,Z3642⟩⟩,⟨⟨⟨Z162,(R (R Z3997 u32 32) u96 96),Z162,Z162⟩,⟨(R u28 Z972 28),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1963,(R Z5773 u127 127),Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z7309,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4564,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1177 u119 119),(R (R Z5342 u32 32) u96 96),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2183,Z5894,Z2183,Z2183⟩,(R u57 Z3022 57)⟩,⟨⟨(R u75 Z577 75),Z4889,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1469,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1469,Z1469⟩,⟨Z2316,Z6308,Z2316,Z2316⟩,Z3386⟩,⟨⟨(R Z782 u32 32),(R Z5038 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1763,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1763,Z1763⟩,⟨Z2504,Z6733,Z2504,Z2504⟩,Z3691⟩⟩,⟨⟨⟨Z267,(R Z4124 u84 84),Z267,Z267⟩,⟨(R Z1070 u93 93),(R (R Z5192 u84 84) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2007 71),Z5796,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u55 Z2839 55),Z7490,(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨Z453,(R (R Z4720 u117 117) u127 127),Z453,Z453⟩,⟨(R u57 Z1248 57),Z5380,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6000,Z2223,Z2223⟩,Z3124⟩,⟨⟨Z623,Z4945,Z623,Z623⟩,⟨Z1569,(R (R Z5559 u93 93) u109 109),Z1569,Z1569⟩,⟨(R u126 Z2386 126),Z6404,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩,⟨⟨Z811,(R Z5070 u84 84),Z811,Z811⟩,⟨(R u100 Z1846 100),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2582 u52 52),Z6885,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z5088 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1851 100),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2590 116),Z6890,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z287,(R Z4168 u84 84),Z287,Z287⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5810 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z7516,Z2878,Z2878⟩⟩,⟨⟨Z472,(R Z4759 u84 84),Z472,Z472⟩,⟨(R u121 Z1277 121),Z5397,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2230 75),Z6020,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u62 Z3183 62)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4958 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u126 Z2394 126),Z6428,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),Z885,Z885⟩,⟨Z1879,(R (R Z5731 u109 109) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2693 116),Z6976,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5245 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u100 Z2073 100),(R (R Z5836 u109 109) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2948 57),Z7837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z492,(R (R Z4828 u32 32) u96 96),Z492,Z492⟩,⟨(R u28 Z1346 28),(R (R Z5436 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z6092,Z2261,Z2261⟩,(R u126 Z3209 126)⟩,⟨⟨Z702,(R (R (R Z4987 u32 32) u96 96) u117 117),Z702,Z702⟩,⟨(R u65 Z1695 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,Z6513,Z2434,Z2434⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5156 u84 84) u127 127),Z942,Z942⟩,⟨Z1926,Z5758,Z1926,Z1926⟩,⟨(R u55 Z2732 55),Z7139,(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4460 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5304,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,(R Z5864 u117 117),Z2140,Z2140⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z558 28),(R Z4864 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1404 28),(R Z5472 u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2284,Z6252,Z2284,Z2284⟩,Z3337⟩,⟨⟨(R u71 Z746 71),Z5016,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R Z5619 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2472,Z6660,Z2472,Z2472⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4024,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u28 Z981 28),(R Z5180 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,(R Z5782 u127 127),Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z7349,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4616,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R (R Z5347 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,Z5918,Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z598 u92 92),(R (R (R Z4908 u32 32) u84 84) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1509 62),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,Z3452⟩,⟨⟨Z791,(R Z5047 u117 117),Z791,Z791⟩,⟨(R Z1789 u36 36),(R (R Z5635 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2512 57),Z6794,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5711,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u55 Z2625 55),Z6895,(R u55 Z2625 55),(R u55 Z2625 55)⟩⟩,⟨⟨Z295,Z4196,Z295,Z295⟩,⟨Z1082,(R (R Z5227 u93 93) u109 109),Z1082,Z1082⟩,⟨(R Z2052 u36 36),(R Z5816 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u116 Z2917 116),Z7567,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z479,(R Z4765 u84 84),Z479,Z479⟩,⟨(R u28 Z1291 28),(R Z5412 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2235 75),Z6032,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u62 Z3193 62)⟩,⟨⟨Z656,(R (R Z4971 u93 93) u109 109),Z656,Z656⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5576 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2403,Z6452,Z2403,Z2403⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R Z5138 u84 84),Z907,Z907⟩,⟨Z1894,(R Z5737 u127 127),Z1894,Z1894⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7005,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4372 u32 32) u93 93) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z5265,Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z5842 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u75 Z526 75),(R (R Z4832 u32 32) u96 96),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1378,(R (R Z5440 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2272,Z6120,Z2272,Z2272⟩,(R u55 Z3231 55)⟩,⟨⟨(R u7 Z707 7),Z5002,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6576,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R Z5163 u84 84),Z961,Z961⟩,⟨Z1934,(R Z5765 u109 109),Z1934,Z1934⟩,⟨(R u62 Z2774 62),Z7158,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5311 u127 127),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2159,(R Z5868 u127 127),Z2159,Z2159⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u28 Z563 28),Z4869,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1414 28),(R (R Z5484 u109 109) u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2288 100),Z6272,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3359⟩,⟨⟨Z758,(R Z5020 u127 127),Z758,Z758⟩,⟨(R u100 Z1752 100),(R (R Z5623 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5184 u84 84),Z1023,Z1023⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5786,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u55 Z2827 55),Z7367,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4640 u109 109),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5351 u32 32) u96 96) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,(R u121 Z3059 121)⟩,⟨⟨Z605,(R Z4914 u84 84),Z605,Z605⟩,⟨(R u62 Z1520 62),(R Z5537 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2358 62),Z6359,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3469⟩,⟨⟨Z802,(R Z5055 u127 127),Z802,Z802⟩,⟨(R u100 Z1794 100),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5716 u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u55 Z2632 55),Z6918,(R u55 Z2632 55),(R u55 Z2632 55)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4260 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5237 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u100 Z2057 100),(R (R Z5822 u109 109) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2938 57),Z7639,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z483,(R (R Z4786 u32 32) u96 96),Z483,Z483⟩,⟨Z1322,(R Z5420 u93 93),Z1322,Z1322⟩,⟨Z2245,Z6052,Z2245,Z2245⟩,(R u126 Z3198 126)⟩,⟨⟨Z677,(R (R Z4978 u93 93) u127 127),Z677,Z677⟩,⟨(R u1 Z1672 1),(R (R Z5581 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,Z6472,Z2408,Z2408⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z912 u84 84),(R Z5146 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5743 u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7059,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z334,(R (R Z4420 u93 93) u127 127),Z334,Z334⟩,⟨Z1127,(R Z5277 u109 109),Z1127,Z1127⟩,⟨(R u121 Z2112 121),(R Z5848 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u75 Z538 75),(R (R Z4836 u32 32) u96 96),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u75 Z1386 75),Z5457,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u100 Z2276 100),Z6140,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z720 7),Z5007,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5611 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2455,Z6592,Z2455,Z2455⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3922 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1951,Z5769,Z1951,Z1951⟩,⟨(R u62 Z2783 62),Z7298,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4544,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5330 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5872 u127 127),Z2171,Z2171⟩,(R u57 Z3019 57)⟩,⟨⟨(R u75 Z573 75),(R (R Z4882 u109 109) u127 127),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1459,(R Z5499 u117 117),Z1459,Z1459⟩,⟨Z2308,Z6296,Z2308,Z2308⟩,Z3382⟩,⟨⟨Z773,(R (R Z5035 u109 109) u127 127),Z773,Z773⟩,⟨Z1756,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1756,Z1756⟩,⟨Z2501,Z6719,Z2501,Z2501⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R (R Z5188 u84 84) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u55 Z2834 55),Z7400,(R u55 Z2834 55),(R u55 Z2834 55)⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5374 u109 109),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u75 Z2219 75),Z5984,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨Z1553,(R (R Z5547 u93 93) u117 117),Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z6380,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3491⟩,⟨⟨(R Z808 u96 96),(R Z5066 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1805,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1805,Z1805⟩,⟨Z2560,Z6833,Z2560,Z2560⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z875,Z875⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5725 u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2648 116),Z6932,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4284 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R (R Z5241 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u100 Z2069 100),(R (R Z5831 u109 109) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2943 57),Z7720,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z488,(R (R Z4800 u32 32) u96 96),Z488,Z488⟩,⟨(R Z1338 u92 92),(R (R Z5432 u32 32) u96 96),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2252,Z6072,Z2252,Z2252⟩,(R u126 Z3203 126)⟩,⟨⟨Z692,(R (R (R Z4983 u32 32) u96 96) u109 109),Z692,Z692⟩,⟨(R u1 Z1678 1),(R (R Z5598 u32 32) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨(R (R Z1922 u109 109) u117 117),Z5750,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2725,Z7091,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5857 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4858 u127 127),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u28 Z1397 28),(R Z5463 u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,Z6236,Z2280,Z2280⟩,Z3321⟩,⟨⟨(R u71 Z739 71),(R Z5011 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1740 100),(R (R Z5615 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2461,Z6636,Z2461,Z2461⟩,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3999 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,(R Z5172 u84 84),Z973,Z973⟩,⟨Z1971,Z5777,Z1971,Z1971⟩,⟨(R u62 Z2790 62),Z7316,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4580,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5343 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2185,Z5898,Z2185,Z2185⟩,(R u57 Z3029 57)⟩,⟨⟨(R u75 Z579 75),(R Z4890 u117 117),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1470,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1470,Z1470⟩,⟨Z2318,Z6316,Z2318,Z2318⟩,Z3388⟩,⟨⟨(R Z783 u32 32),Z5039,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1765,Z1765⟩,⟨Z2505,Z6744,Z2505,Z2505⟩,Z3696⟩⟩,⟨⟨⟨Z268,(R Z4128 u84 84),Z268,Z268⟩,⟨(R Z1072 u117 117),(R (R Z5195 u32 32) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2010 71),Z5799,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u55 Z2848 55),Z7497,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨Z456,(R Z4737 u93 93),Z456,Z456⟩,⟨(R u121 Z1265 121),Z5383,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u75 Z2224 75),Z6004,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z625,Z4949,Z625,Z625⟩,⟨(R Z1574 u32 32),(R (R Z5560 u93 93) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2388 126),Z6408,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3503⟩,⟨⟨(R u1 Z814 1),(R (R Z5072 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2584 u52 52),Z6886,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33130 ok33130)
