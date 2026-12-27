import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 6493992579054663139336) (lf 57349)) (node (lf 2885984291) (lf 963882479503720524) (lf 792724797103849504) (lf 2885984291)) (node (lf 1026937276964839618) (lf 126451354222632) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510338081) (lf 7896125303430559924288) (lf 6510338081) (lf 6510338081))) (node (node (lf 79174032212100) (lf 3359083) (lf 7453151215494289850380) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 1117021359777448042) (lf 7969930279830390702118) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 9150566939844758159404) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2031846) (lf 1053962166686400584) (lf 2031846) (lf 2031846))) (node (node (lf 9731940489) (lf 123154362794024) (lf 8191029990041315360788) (lf 9731940489)) (node (lf 62126769446953) (lf 918820093407363100) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 1035945568885194804) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 1117009263874408532) (lf 2007269) (lf 2007269))) (node (node (lf 5972959241) (lf 125353386082358) (lf 738672804677025814) (lf 5972959241)) (node (lf 105015911276715) (lf 136347495350312) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901719) (lf 1053959967663112246) (lf 8120901719) (lf 8120901719)) (node (lf 3227925) (lf 1103500669920936016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3342667) (lf 6789167505832317108232) (lf 1204359)) (node (lf 55528357404707) (lf 1053958868151468043) (lf 972885277557686304) (lf 55528357404707)) (node (lf 963883583311200390) (lf 963864884029079596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504023779) (lf 8486466149786613104704) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3506547) (lf 6789095450437302304780) (lf 42334217805837)) (node (lf 24741897609229) (lf 1053928081825529884) (lf 7969903263730184568880) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 117653515976756) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1071986469458690250) (lf 1117021358502264904) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403111059) (lf 954857684640038923) (lf 747678904554356756) (lf 10403111059)) (node (lf 102266595197074) (lf 1008892085954936860) (lf 102266595197074) (lf 102266595197074)) (node (lf 117112149942421) (lf 1117018059967332404) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264353848) (lf 9150621006130030886998) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 120407060603027) (lf 981886982677020730) (lf 7231871356900223533078) (lf 120407060603027)) (node (lf 12953575611) (lf 112155286896680) (lf 12953575611) (lf 12953575611)) (node (lf 136354006221012) (lf 1053968763756265526) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490077) (lf 6051198663690790535176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 8781478916191355863048) (lf 4630618117)) (node (lf 30239321546787) (lf 1008926169741606923) (lf 7231916400593078714404) (lf 30239321546787)) (node (lf 12101460469257547055112) (lf 8412580083304722071596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676963) (lf 1035933474928508992) (lf 15906676963) (lf 15906676963))) (node (node (lf 7527046286980775231620) (lf 126452897726475) (lf 7969732107153134878732) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 981870486713958428) (lf 7674737355146901635140) (lf 130303739076749)) (node (lf 13893198023) (lf 1035933474257109044) (lf 13893198023) (lf 13893198023)) (node (lf 110620845065368920025317422) (lf 8486511192379956658252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85771907383428) (lf 9060286516) (lf 6494001592850987663380) (lf 85771907383428)) (node (lf 35737953558581) (lf 1008900880973791272) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 1008911876090232886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 991345) (lf 8634112177562782056544) (lf 991345) (lf 991345))) (node (node (lf 1279038238836817932) (lf 1116998269764829248) (lf 7674674279463350894614) (lf 1279038238836817932)) (node (lf 1597507) (lf 1053954470104891432) (lf 1597507) (lf 1597507)) (node (lf 122060489244826) (lf 1053944574500208698) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522857) (lf 6272568599774962565128) (lf 3522857) (lf 3522857)))) (node (node (node (lf 188423) (lf 3318163) (lf 7969930263337716285448) (lf 188423)) (node (lf 31339370061863) (lf 123154631360608) (lf 7969786164642314584102) (lf 31339370061863)) (node (lf 129207314784459) (lf 918828889500385324) (lf 129207314784459) (lf 129207314784459)) (node (lf 15504007367) (lf 1008922871206674504) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433735) (lf 9060122664) (lf 7969876222341210996748) (lf 1433735)) (node (lf 11879702699) (lf 864776895194464284) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1008918473160097844) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 8486484175180238897236) (lf 811091) (lf 811091))) (node (node (lf 117658348609670) (lf 9329049652) (lf 7674674278363839266836) (lf 117658348609670)) (node (lf 4362543145) (lf 126450682724392) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571270) (lf 1026932871938015286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 1103483072902791176) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 125353386082376) (lf 8191291199919214952470) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 117655261069352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 1026922977138868282) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424565) (lf 7674539163777948139528) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 7674584199774221926408) (lf 155659)) (node (lf 11208532131) (lf 1035940071326973963) (lf 882802288551657504) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 136347495825448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 9150503900445091135552) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3506539) (lf 8781316788803793485836) (lf 1138699)) (node (lf 102815948431523) (lf 85765396955164) (lf 7969786166841337839658) (lf 102815948431523)) (node (lf 114912724082829) (lf 1008900882047959084) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 1035951066443415624) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940553) (lf 125351036780555) (lf 6125012668180596998164) (lf 14026940553)) (node (lf 106114751766673) (lf 8634031075386093895708) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1008926169741606964) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 9150566962934502342742) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573028832359645192) (lf 128649974431755) (lf 855766396733489174) (lf 10330573028832359645192)) (node (lf 104466155454618) (lf 963872580610506792) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426865737) (lf 1035947767908483126) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408153) (lf 6051162634893771505672) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3457357) (lf 6789194527430081380360) (lf 1335435)) (node (lf 55528894308389) (lf 1117009265149542484) (lf 999907975236206624) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1053936877918666796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 8265123235300205346880) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 7674539165976971395084) (lf 81000834017453136398098442)) (node (lf 1351106279510458380) (lf 7822194192156302082076) (lf 7674728341350577111096) (lf 1351106279510458380)) (node (lf 6376005711) (lf 128649974431796) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 954875278705459276) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 882786895388737556) (lf 14161240211)) (node (lf 1387137825643986964) (lf 9150620974244193681436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9002984002601856041108) (lf 1117021358502264884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 8486511200076538052698) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6862900449933387776138) (lf 1116994970222805003) (lf 6494019608349008805910) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 123151745351720) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 1117021358502264886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7010429355525432049672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 7305793433487435923464) (lf 10000343173)) (node (lf 56628540153895) (lf 1035947767908483083) (lf 7969786163542802956324) (lf 56628540153895)) (node (lf 50032947060803) (lf 918828887084433452) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676901) (lf 1116998268758130752) (lf 15906676901) (lf 15906676901))) (node (node (lf 385055) (lf 85771235524636) (lf 7231889365801174908940) (lf 385055)) (node (lf 1062944631225090188) (lf 1053928081825628188) (lf 7969930296323065118788) (lf 1062944631225090188)) (node (lf 16040714439) (lf 112155286896692) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 9150611993433217990732) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 112159514787892) (lf 7453232284685629177876) (lf 954848892909928580)) (node (lf 35737953558569) (lf 94565516541992) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881991) (lf 112155286896694) (lf 122610110881991) (lf 122610110881991)) (node (lf 925761) (lf 9150639026026098540640) (lf 925761) (lf 925761))) (node (node (lf 10537353364) (lf 112155286896651) (lf 7305793441184017317910) (lf 10537353364)) (node (lf 5570617411) (lf 981901273039798312) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 918836586081779770) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7231799291609604079624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3514795) (lf 8781623031379431981064) (lf 1237127)) (node (lf 26940786647049) (lf 125351842578443) (lf 7453313359374526644262) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 8412670155297269645356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911015) (lf 116555749425224) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695919) (lf 9060139048) (lf 5682272796012252938260) (lf 1695919)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1117004865827602484) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 8412724220483030745172) (lf 2023669) (lf 2023669))) (node (node (lf 5972877333) (lf 105562176487478) (lf 7305793440084505690132) (lf 5972877333)) (node (lf 1573049) (lf 102258474139688) (lf 1573049) (lf 1573049)) (node (lf 9076798002144061472918) (lf 1117004865827602486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 1103500665089097736) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 126450682888203) (lf 828746997589868570) (lf 12819095703)) (node (lf 42336097181701) (lf 1053962166686400552) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070935) (lf 1116994970223247418) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 747672307484590088) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 6494001586253917896712) (lf 548883)) (node (lf 11476983971) (lf 1117004865827602443) (lf 882806686598234144) (lf 11476983971)) (node (lf 56630151028807) (lf 94562832252972) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958062288) (lf 8412670166292385923136) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 614411) (lf 3309935) (lf 6493929530858903093260) (lf 614411)) (node (lf 6862972516324592599178) (lf 85766739132444) (lf 7969822195638356869162) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 9150620983040286703660) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407546245347) (lf 1035953265466703944) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1812111379) (lf 9329049640) (lf 7010456383720266088468) (lf 1812111379)) (node (lf 105564995960976) (lf 8486466129995403804700) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972254741) (lf 119854284357684) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1008923971792142422) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 9329049654) (lf 972859988789952534) (lf 50031738724379)) (node (lf 1564735) (lf 105557948629032) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 1026943867054456886) (lf 6510288969) (lf 6510288969)) (node (lf 3162395) (lf 7231754255613330292744) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3211601) (lf 8191147077034557440008) (lf 1597603)) (node (lf 125905692565637) (lf 1008923973604081750) (lf 6494001601647080685604) (lf 125905692565637)) (node (lf 48933703852103) (lf 8264979109117012951084) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442787) (lf 9150566950839874437184) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552868493) (lf 3219847) (lf 747674506507845644) (lf 112711552868493)) (node (lf 97318390292621) (lf 774704905331245084) (lf 7674737348549831868472) (lf 97318390292621)) (node (lf 7449731147) (lf 1008908577555300404) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 8486466156383682871372) (lf 15906676941) (lf 15906676941))) (node (node (lf 3557007381) (lf 1116987273641295879) (lf 999880487445200916) (lf 3557007381)) (node (lf 30239992635415) (lf 94561624227880) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 1026922976333217846) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577847487) (lf 9150612001129799385178) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043618172539877081226) (lf 963875882433953856) (lf 6789194535126662774806) (lf 8043618172539877081226)) (node (lf 4362592289) (lf 7516782632) (lf 4362592289) (lf 4362592289)) (node (lf 1558297154224209946) (lf 9150449853951027707962) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 7674512142180183867400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 8191237149027105013768) (lf 11074117765)) (node (lf 95668720124038) (lf 1117012563684425818) (lf 8191183121224739258404) (lf 95668720124038)) (node (lf 99740291179273090748661770) (lf 1008900880974020652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 1008918473160097864) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 918820094950866972) (lf 7969759128750899150860) (lf 1187975)) (node (lf 3288719399) (lf 954848888547098652) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 123151745351732) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 1117004865827897420) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838659603) (lf 119856096297012) (lf 6494019607249497178132) (lf 5838659603)) (node (lf 66524279136297) (lf 105557411659816) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 123151745351734) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 1117018059967430756) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 116557561364552) (lf 8191237156723686408214) (lf 1302559)) (node (lf 13624713411) (lf 1053958868151468072) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 8412679170193105797178) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506477) (lf 7969669054559328321544) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2751537157) (lf 3457381) (lf 6051198665889813790732) (lf 2751537157)) (node (lf 10920724715757726105608) (lf 1053968763756265483) (lf 8781478932684030279718) (lf 10920724715757726105608)) (node (lf 8634058124478159274122) (lf 8265105209906579554348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526599) (lf 1026938369496236104) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 9060286504) (lf 6272568606372032331796) (lf 3288473613)) (node (lf 16040452263) (lf 981870486714122268) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1026937269984591924) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 9150593983432754987092) (lf 2023651) (lf 2023651))) (node (node (lf 3825393673) (lf 116557561364534) (lf 7453376399873705295892) (lf 3825393673)) (node (lf 16644571321) (lf 116553870131240) (lf 16644571321) (lf 16644571321)) (node (lf 48934106603593) (lf 1026937269984591926) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 1103475377126588436) (lf 3260685) (lf 3260685))) (node (node (lf 2214830097) (lf 7516782599) (lf 972862187813208090) (lf 2214830097)) (node (lf 97926090784102505085681668) (lf 1035951066443415592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 981890277923422272) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 882780298318970888) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 7674593206973476683784) (lf 1138821)) (node (lf 15235113123) (lf 1008922874092453972) (lf 972881979022753824) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 1008900880973856812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 9150539929242110165056) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 3482023) (lf 7674521151578461880332) (lf 1663115)) (node (lf 8633913991695749628042) (lf 981870486713860124) (lf 7453313364872084783152) (lf 8633913991695749628042)) (node (lf 1062963875027697860) (lf 105557411676212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407411962059) (lf 1053968763756265544) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10134659219) (lf 864785695515344940) (lf 7674539170375017906196) (lf 10134659219)) (node (lf 3959857203) (lf 9150566931048665137180) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 1053965465221333044) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023655) (lf 1026938370301657174) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 102263910105146) (lf 6789140491931134230550) (lf 87421711769747)) (node (lf 11732417495893935505438) (lf 1008911876090232872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136903762043093) (lf 1117015860944044086) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 8190984947447971807240) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 7453313342881852227592) (lf 2483101701)) (node (lf 125355399856260) (lf 1035945571368353878) (lf 8191102056431446442020) (lf 125355399856260)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848542244) (lf 1008911877164236864) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 6346382602072256233604) (lf 85770966892555) (lf 891789696731185164) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 85766739230748) (lf 8191291218610912624696) (lf 130303739125901)) (node (lf 14027448523) (lf 963875879145439284) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 8265123241897275113548) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 9060139060) (lf 6789140490831622602772) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 918828887084204072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 105557948629046) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510730430) (lf 1117012562409291866) (lf 16510730430) (lf 16510730430))) (node (node (lf 15944730714125) (lf 1053947874981527616) (lf 7969786155846221561878) (lf 15944730714125)) (node (lf 12953567416) (lf 981896874993221672) (lf 12953567416) (lf 12953567416)) (node (lf 122610245066907) (lf 981886979388538938) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 5682272789415183171592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 8191246156226359771144) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1035951066443415563) (lf 7969930278730879074340) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 94565516771372) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219142) (lf 112157702848584) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302667) (lf 1008892087766876188) (lf 7305739392490930634764) (lf 1302667)) (node (lf 4228243499) (lf 837755297430192156) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 7516782644) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 963886876006727764) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279781031942) (lf 128651921014836) (lf 7674638249566820237332) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 117653515960360) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 7516782646) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 1103463281693196296) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 119856096297032) (lf 7674755344256643710998) (lf 6375612447)) (node (lf 14161600707) (lf 1008923970718318632) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 8412724206189379584058) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 6051225685288554807304) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899282953) (lf 3408231) (lf 6789068428839538032652) (lf 4899282953)) (node (lf 32438747504683) (lf 1117019160754192486) (lf 7674737338654227218470) (lf 32438747504683)) (node (lf 42336231399437) (lf 963864885774172204) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711999717) (lf 1117010363385823304) (lf 16711999717) (lf 16711999717))) (node (node (lf 5435957257) (lf 116557561364520) (lf 7305586274501646270484) (lf 5435957257)) (node (lf 62126769446959) (lf 85769423749148) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 1117009263874179124) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 1035944470044786772) (lf 1859763) (lf 1859763))) (node (node (lf 5972959253) (lf 119856096297014) (lf 7969930269934786052116) (lf 5972959253)) (node (lf 1414164371814629418) (lf 125351036895272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 981902372551442486) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 134703462531104) (lf 3244303) (lf 3244303))) (node (node (lf 6510092321) (lf 136348502523976) (lf 747687700647411744) (lf 6510092321)) (node (lf 125908377182403) (lf 1035953265466703912) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 1053947873035092032) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 972852292208558088) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 6789140484234552836104) (lf 286725)) (node (lf 2886000675) (lf 981896874993221643) (lf 828753594659684384) (lf 2886000675)) (node (lf 954875284410613892) (lf 1117019159478976552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332287299617) (lf 8043699256020504772672) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9195012228) (lf 3391851) (lf 7674512144379207122956) (lf 9195012228)) (node (lf 90068884478223274941366282) (lf 136348502524016) (lf 6789194546121779052586) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 8412724198492798189612) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2031844) (lf 119854284357704) (lf 2031844) (lf 2031844))) (node (node (lf 11879456909) (lf 123151745089547) (lf 8781325800401094754324) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 7896161312436369653788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 1053959967663112244) (lf 14698602707) (lf 14698602707)) (node (lf 2007253) (lf 8412697199984778100822) (lf 2007253) (lf 2007253))) (node (node (lf 5973155873) (lf 126450682740747) (lf 747680004065984534) (lf 5973155873)) (node (lf 105015911276699) (lf 102259413696552) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 117655261069366) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 5460866824533992112136) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3375437) (lf 7231889363602151653384) (lf 1335431)) (node (lf 55528894275619) (lf 116555749425163) (lf 999906875724562464) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 981879282806997036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772459235) (lf 8634040102376557953088) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 7231817308207136849932) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 85769423487004) (lf 7969930285327948841008) (lf 26941055082509)) (node (lf 1695823) (lf 119852807667764) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 136347495825480) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12013723795) (lf 963864887317676076) (lf 792714901499150356) (lf 12013723795)) (node (lf 1387139475112869924) (lf 9150593952646429409308) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 126451354222644) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130777) (lf 9150639020528540401750) (lf 16712130777) (lf 16712130777))) (node (node (lf 120409073885339) (lf 1008908580441292858) (lf 7305658333195195957270) (lf 120409073885339)) (node (lf 12953575599) (lf 116553870278696) (lf 12953575599) (lf 12953575599)) (node (lf 136354476007638) (lf 126451354222646) (lf 136354476007638) (lf 136354476007638)) (node (lf 3522845) (lf 6124985639985762959368) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 7305766411889671651336) (lf 4630683653)) (node (lf 56627600613411) (lf 1008926172627337306) (lf 7305703376888051138596) (lf 56627600613411)) (node (lf 12101460473106039078920) (lf 8633941012189639344172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369789637) (lf 9150620994035402981440) (lf 15369789637) (lf 15369789637))) (node (node (lf 647185) (lf 85764591550471) (lf 6789149493632830849036) (lf 647185)) (node (lf 792728653582860428) (lf 1008892084880834588) (lf 7969885260326791331908) (lf 792728653582860428)) (node (lf 14966972619) (lf 1053947873035026484) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 1008918474234003532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 4832264203) (lf 6789149498030877360148) (lf 954848892909928580)) (node (lf 31339772813353) (lf 1026915279751708712) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110882003) (lf 1053947873035026486) (lf 122610110882003) (lf 122610110882003)) (node (lf 991329) (lf 1035951067114553440) (lf 991329) (lf 991329))) (node (node (lf 1279039888305586188) (lf 1116998268757737483) (lf 7969822184643240591382) (lf 1279039888305586188)) (node (lf 4765294659) (lf 112157702848552) (lf 4765294659) (lf 4765294659)) (node (lf 122060489179290) (lf 102262098165818) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162411) (lf 6493929528659879837704) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3342687) (lf 8191291192222633558024) (lf 319495)) (node (lf 26940786663433) (lf 1117015861950873696) (lf 7010591501604692099110) (lf 26940786663433)) (node (lf 120410416439491) (lf 9150503889449974857772) (lf 120410416439491) (lf 120410416439491)) (node (lf 15504007335) (lf 1026937269984591944) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695879) (lf 3489988619) (lf 7969885229540465754124) (lf 1695879)) (node (lf 11879702695) (lf 8412580074508629049372) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 1035940071326974004) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 8634058127770183745620) (lf 811059) (lf 811059))) (node (node (lf 2214780949) (lf 136347495333899) (lf 7969822183543728963604) (lf 2214780949)) (node (lf 66524816023593) (lf 128649974415400) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191327264458147414166) (lf 1035940071326974006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 1103489669972656136) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 125351037042699) (lf 8191327228716233981974) (lf 10671579287)) (node (lf 1613893) (lf 1008926169741606952) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 9150611983537613340730) (lf 15101321423) (lf 15101321423)) (node (lf 3473717) (lf 7969687068957837836296) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 7969732104954111623176) (lf 286731)) (node (lf 11476967587) (lf 1053954470104891403) (lf 891809487940616224) (lf 11476967587)) (node (lf 1026937276964839556) (lf 94561624293420) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709958062288) (lf 7896161332227578953792) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 106507) (lf 3539307) (lf 6051207673089068548108) (lf 106507)) (node (lf 129205167038635) (lf 85765531172892) (lf 7305739408983605051434) (lf 129205167038635)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630363545429098538) (lf 1053965465221333064) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14027202705) (lf 7516520455) (lf 6272586620770541846548) (lf 14027202705)) (node (lf 864788446912544912) (lf 954848890426392604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 1026940568519524404) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8412724221582542372950) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028833030733832) (lf 128652189450294) (lf 882787994900365334) (lf 10330573028833030733832)) (node (lf 104466155389082) (lf 1008908577555300392) (lf 104466155389082) (lf 104466155389082)) (node (lf 5973385289) (lf 1053962166686400566) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 6272523563778688778248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3490125) (lf 7305703361494888349704) (lf 1597579)) (node (lf 55528894341157) (lf 981902375839809622) (lf 972888576092618784) (lf 55528894341157)) (node (lf 44535120453701) (lf 94565516623916) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 8412697187890150195264) (lf 15504007363) (lf 15504007363))) (node (node (lf 86321394720901) (lf 3449251) (lf 7969687071156861091852) (lf 86321394720901)) (node (lf 1351104630041640972) (lf 7895981168451274506268) (lf 8191237175415384080440) (lf 1351104630041640972)) (node (lf 7449747535) (lf 7516635188) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 9150539935839179931724) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 1053936877918584843) (lf 891794094777696276) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 9150638988642703196188) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098995421161226388) (lf 136347495825460) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 1008926170815397978) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 105562176553024) (lf 6789167513528898502678) (lf 8043492070650799079562)) (node (lf 864796144299262110) (lf 125351037042728) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 50033349713947) (lf 136347495825462) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 7231790284410349322248) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 7453367386077380771848) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1053962166686400523) (lf 7231952429390097743908) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 954857684640268332) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369543845) (lf 954875276826345544) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 85771235541020) (lf 7305676342096147333132) (lf 647215)) (node (lf 1062946280693858444) (lf 85769423585308) (lf 8191327254005001420868) (lf 1062946280693858444)) (node (lf 16040845519) (lf 116553870278708) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 1035940071998275660) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558702747780) (lf 116557561364532) (lf 7674593213570546450452) (lf 116558702747780)) (node (lf 4362543159) (lf 1116987273641295912) (lf 4362543159) (lf 4362543159)) (node (lf 135804653084887) (lf 116553870278710) (lf 135804653084887) (lf 135804653084887)) (node (lf 794689) (lf 1117015860944175200) (lf 794689) (lf 794689))) (node (node (lf 10537353356) (lf 112159514787912) (lf 7453367393773962166294) (lf 10537353356)) (node (lf 6644359235) (lf 1008922871206674472) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034775) (lf 9150503897146556252218) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 7305586267904576503816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3375461) (lf 5534689831825006821388) (lf 1368199)) (node (lf 31338833158153) (lf 1117018060974129252) (lf 7674674288259443916838) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 954857686519414828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781959) (lf 1117009263874179144) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842271574581133446) (lf 9328574504) (lf 675621310113693716) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 918820090991411228) (lf 12819226795) (lf 12819226795)) (node (lf 123159329751184) (lf 963886874261880884) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007267) (lf 8486511196778003169364) (lf 2007267) (lf 2007267))) (node (node (lf 2214780937) (lf 9060286518) (lf 7453367392674450538516) (lf 2214780937)) (node (lf 16644571321) (lf 105557411676200) (lf 16644571321) (lf 16644571321)) (node (lf 9076798001593970114710) (lf 963886874261880886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 1103503963624030216) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 128651921014856) (lf 882790193923620890) (lf 14966579351)) (node (lf 55531042054213) (lf 119854284357672) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099679) (lf 918839882200711232) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 792708304429383688) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 6789149491433807593480) (lf 548899)) (node (lf 12013854883) (lf 963886877818667092) (lf 891813885987192864) (lf 12013854883)) (node (lf 56630687899719) (lf 954857684640104492) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101264080) (lf 8486457142587358347328) (lf 15101264080) (lf 15101264080))) (node (node (lf 1155211) (lf 3342703) (lf 6789077436038792790028) (lf 1155211)) (node (lf 8633859947400709554314) (lf 918820090991149084) (lf 7969876238833885413418) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 1053936878321745964) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407546245323) (lf 1053967664244621384) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1812127763) (lf 136348502523944) (lf 7231817312605183361044) (lf 1812127763)) (node (lf 105564995944592) (lf 963856089681149980) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531272257522516036) (lf 1117012562409111604) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040055) (lf 9150593984532266614870) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 136348502523958) (lf 6125057705276382412822) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 954868679756480552) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120967257) (lf 1035951066443415606) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 7453115184498247565320) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7010591485112017682440) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 1026938369496236039) (lf 6789149506826970382372) (lf 94569074278532)) (node (lf 44535120453641) (lf 8412553061706957799468) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 8412724209487914467392) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293049477) (lf 3416479) (lf 792710503452639244) (lf 95118293049477)) (node (lf 130304007577771) (lf 9150359765465805717532) (lf 7674755362948341383224) (lf 130304007577771)) (node (lf 6375989319) (lf 1116994970222805044) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 8634040108973627719756) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704491029) (lf 1116987274648551468) (lf 6125057704176870785044) (lf 5704491029)) (node (lf 34638307581975) (lf 837764092583575592) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1053944574500094006) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577716415) (lf 9150621008329054142554) (lf 16577716415) (lf 16577716415))) (node (node (lf 1286173) (lf 1008911878707740736) (lf 7231916392896497319958) (lf 1286173)) (node (lf 35737953509409) (lf 136347495497768) (lf 35737953509409) (lf 35737953509409)) (node (lf 1558295504352788506) (lf 918836583665827898) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 7969660047360073564168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 7453376393276635529224) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1026943869403299936) (lf 7674728330355460833316) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 1026915279751938092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 56631493189671) (lf 1026932871938015304) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 954848892238331932) (lf 6789194529629104635916) (lf 1302673)) (node (lf 4228259887) (lf 963856087936057372) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 125351037042740) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 8265105231896812109908) (lf 7584210993) (lf 7584210993))) (node (node (lf 3691241495) (lf 123154362794036) (lf 6789167512429386874900) (lf 3691241495)) (node (lf 8120639543) (lf 4832264232) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 125351037042742) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 9150639029324633423974) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 117653516124167) (lf 7674737329858134196246) (lf 2214846491)) (node (lf 14161584323) (lf 116555749425192) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 8486466146488078221370) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 8191029983444245594120) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4899020805) (lf 3506533) (lf 6124985642184786214924) (lf 4899020805)) (node (lf 10920724719606218145800) (lf 126452897808486) (lf 7305793449980110340134) (lf 10920724719606218145800)) (node (lf 1679437) (lf 8412679162496524402732) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 1035945568885194824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 4832165899) (lf 6493929535256949604372) (lf 5435957261)) (node (lf 16040583343) (lf 1008892084880998428) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1035944469373550644) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8486529211176512684116) (lf 2023635) (lf 2023635))) (node (node (lf 5972877321) (lf 117656804573238) (lf 7674737328758622568468) (lf 5972877321)) (node (lf 16644571321) (lf 117653515976744) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882133) (lf 1053958868151468086) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 1103483073708097556) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 9060614216) (lf 6789149501329412243482) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 1053965465221333032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 1008911876090298432) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 891787497707929608) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7969741112153366380552) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1026937269984591883) (lf 891820483057057824) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 94565516607532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 8043744292016778559552) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 3359091) (lf 7969669056758351577100) (lf 1155085)) (node (lf 1417261) (lf 1008892084880736284) (lf 8781478938181588418608) (lf 1417261)) (node (lf 936861435992506508) (lf 4832280628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 126451354222664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403094675) (lf 94567060275244) (lf 7969687075554907602964) (lf 10403094675)) (node (lf 3959873587) (lf 8412724189696705167388) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 123152819290164) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023639) (lf 9150611998930776129622) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 918836583665713163) (lf 7969732112650693017622) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 1026926274868150312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930391) (lf 1053967664244621366) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375389) (lf 5534689829625983565832) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 7674674271766769500168) (lf 4630585349)) (node (lf 1026915284114751620) (lf 117656804786262) (lf 6789167521225479897124) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 7896071249239915102252) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603336999258325028) (lf 9150593972437638709312) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7526974222789667537028) (lf 9060286475) (lf 936825693675978764) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 918820090991247388) (lf 8781623057767711047736) (lf 97318390243469)) (node (lf 14027448519) (lf 981890277923356724) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929895) (lf 981896876469731404) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980840616371454885892) (lf 9328574516) (lf 7231862348601457147924) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 954857684640038952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 954868679756480566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510599358) (lf 8634103170363527299168) (lf 16510599358) (lf 16510599358))) (node (node (lf 18143888187405) (lf 105562176880704) (lf 7231952421693516349462) (lf 18143888187405)) (node (lf 12953567408) (lf 1008918473160097832) (lf 12953567408) (lf 12953567408)) (node (lf 122610245001371) (lf 1008908577555415098) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375401) (lf 675614713043927048) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7674755336560062316552) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 1053965465221333003) (lf 6789167522324991524902) (lf 26940786663461)) (node (lf 129206509478091) (lf 1116987273641525292) (lf 129206509478091) (lf 129206509478091)) (node (lf 13208400242012121219110) (lf 1117004865827602504) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433739) (lf 85769423388683) (lf 7453313345080875483148) (lf 1433739)) (node (lf 4228243495) (lf 7822257242551085383708) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 136347495497780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 9150548947436481200212) (lf 974947) (lf 974947))) (node (node (lf 86871553228934) (lf 128649974415371) (lf 7969786154746709934100) (lf 86871553228934)) (node (lf 3825639465) (lf 119852807651368) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 136347495497782) (lf 122609976533143) (lf 122609976533143)) (node (lf 3482023) (lf 1103464381204840456) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 123151745351687) (lf 7969903249436533407766) (lf 4228112411)) (node (lf 15235342531) (lf 1026938369496236072) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 8486511182484352008250) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 6789095448238279049224) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 7010429357724455305228) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 128651921064042) (lf 7969885243834116915238) (lf 58827831877675)) (node (lf 44535388872717) (lf 9150548925446248644652) (lf 44535388872717) (lf 44535388872717)) (node (lf 16644882660) (lf 1008926169741606984) (lf 16644882660) (lf 16644882660))) (node (node (lf 3288604689) (lf 117656804573224) (lf 7453160227091591118868) (lf 3288604689)) (node (lf 35737416605737) (lf 1116978477548503068) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 981902372551442484) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 9150621005030519259220) (lf 1728691) (lf 1728691))) (node (node (lf 3825377289) (lf 123154362794038) (lf 8191291198819703324692) (lf 3825377289)) (node (lf 1414164371814629402) (lf 126450682740776) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288983) (lf 1008923970718318646) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 1103489671851704356) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 136347495497739) (lf 792723697592205344) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 1053967664244621352) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018337) (lf 105560633049152) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 999873890375434248) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 7231862342004387381256) (lf 548869)) (node (lf 3422871587) (lf 1008918473160097803) (lf 891803990382395424) (lf 3422871587)) (node (lf 1026932878448541828) (lf 128650377510952) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510223393) (lf 8265060184905422045248) (lf 6510223393) (lf 6510223393))) (node (node (lf 9664798854) (lf 3441003) (lf 7969660049559096819724) (lf 9664798854)) (node (lf 90068884532267569981440010) (lf 136347495825419) (lf 7453277332776530870314) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 8486511174787770613804) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 1117012562409111624) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 123154631229480) (lf 693635708623208468) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 8412670146501176623132) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134467) (lf 117655261069364) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 8486484176279750525014) (lf 2023543) (lf 2023543))) (node (node (lf 5973155849) (lf 128649974431751) (lf 792716001010778134) (lf 5973155849)) (node (lf 105015911211163) (lf 918836583665713192) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 1008926169741606966) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 5682227753418909384712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3391821) (lf 7453250292487068925960) (lf 1597575)) (node (lf 29140078370853) (lf 1117009264881107028) (lf 936857579513495584) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 1008900880973873196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369789635) (lf 963875880890449984) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 7305604284502109274124) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 1116978477548240924) (lf 7305793459875714990136) (lf 1351106279510458404)) (node (lf 5436465227) (lf 123151745204276) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 8043735291414593568844) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 828743699054985236) (lf 14161207443)) (node (lf 1387139475112869908) (lf 9150611967044938924060) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098997070630109380) (lf 1117019159478976564) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130745) (lf 1117010363386036310) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073901723) (lf 1035930175722176523) (lf 7674593214670058078230) (lf 120409073901723)) (node (lf 12953575583) (lf 117653516124200) (lf 12953575583) (lf 12953575583)) (node (lf 136354476007636) (lf 1117019159478976566) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178785) (lf 6493920521460625080328) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 7674701293364533772296) (lf 4630814725)) (node (lf 30239724216359) (lf 1026940570868416602) (lf 7453277329477995986980) (lf 30239724216359)) (node (lf 1663051) (lf 864785693971841068) (lf 1663051) (lf 1663051)) (node (lf 15369789605) (lf 1053947873438023744) (lf 15369789605) (lf 15369789605))) (node (node (lf 385035) (lf 85764591550475) (lf 7453232280287582666764) (lf 385035)) (node (lf 1062946280693907620) (lf 1026906483658752028) (lf 7674755369545411149892) (lf 1062946280693907620)) (node (lf 16040714443) (lf 105560632983604) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 9150593979034708475980) (lf 16040943847) (lf 16040943847))) (node (node (lf 116558702747794) (lf 9328721972) (lf 7231871355800711905300) (lf 116558702747794)) (node (lf 3825655861) (lf 1035922479140667432) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 105560632983606) (lf 119311441748167) (lf 119311441748167)) (node (lf 991297) (lf 9150621011627589025888) (lf 991297) (lf 991297))) (node (node (lf 86322065875085) (lf 112155286896647) (lf 8781478923887937257494) (lf 86322065875085)) (node (lf 5033730115) (lf 1117004865827602472) (lf 5033730115) (lf 5033730115)) (node (lf 120410617757850) (lf 1116994970222919738) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 6789077433839769534472) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3408225) (lf 8781587002582412951560) (lf 581639)) (node (lf 31338833174537) (lf 1117015860944044043) (lf 7231952430489609371686) (lf 31338833174537)) (node (lf 129207314800843) (lf 7896161321232462676012) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577847527) (lf 1035944469373550664) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433759) (lf 9328558120) (lf 7969930265536739541004) (lf 1433759)) (node (lf 12819243183) (lf 8486367050803601473564) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 1053954470104891444) (lf 123159329751244) (lf 123159329751244)) (node (lf 679987) (lf 981901274516242516) (lf 679987) (lf 679987))) (node (node (lf 1543675913) (lf 136348770959412) (lf 8191183112428646236180) (lf 1543675913)) (node (lf 8120705081) (lf 7516618792) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061571222) (lf 1053954470104891446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 1103490769484300296) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 125353654517832) (lf 738675003700281370) (lf 12819095707)) (node (lf 46734412161093) (lf 1026940568519524392) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 9150620990736868098106) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 8191047997842755108872) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 8191093033839028895752) (lf 548875)) (node (lf 12013838499) (lf 112157702848523) (lf 936845484885409824) (lf 12013838499)) (node (lf 1630279) (lf 837764092583641132) (lf 1630279) (lf 1630279)) (node (lf 15101313240) (lf 8043735284817523802176) (lf 15101313240) (lf 15101313240))) (node (node (lf 221195) (lf 3260783) (lf 6124994649384040972300) (lf 221195)) (node (lf 102816082649251) (lf 837755296490520604) (lf 7453313361573549899818) (lf 102816082649251)) (node (lf 112713566560397) (lf 1026915280557473836) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545428901930) (lf 123152819290184) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 936845489248239752) (lf 9060614184) (lf 6493947549655459119124) (lf 936845489248239752)) (node (lf 105564995961004) (lf 9150539909450900865052) (lf 105564995961004) (lf 105564995961004)) (node (lf 8043744303020015894674) (lf 1035947767908483124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 8486511197877514797142) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 9060614198) (lf 891795194289324054) (lf 1269787)) (node (lf 102816283967642) (lf 102262098051112) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901717) (lf 119854284357686) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 6493884492663606050824) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3539277) (lf 7674638242969750470664) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1008923973335646294) (lf 972891874627551264) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 1116987273641377836) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 8634058116775067467840) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 3539321) (lf 8781343810401557757964) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 8264916049926136627228) (lf 8781532985775163473976) (lf 1351106279510409228)) (node (lf 5302214727) (lf 136347495350324) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 8265105227498765598796) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 94567060602924) (lf 936830091722489876) (lf 1220629)) (node (lf 31339772698647) (lf 1116978477548830748) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070629994644) (lf 102259413696566) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1999084) (lf 9150593986731289870426) (lf 1999084) (lf 1999084))) (node (node (lf 8043618172539944263818) (lf 918839882200645643) (lf 7674611229068567592982) (lf 8043618172539944263818)) (node (lf 1581121) (lf 126450682888232) (lf 1581121) (lf 1581121)) (node (lf 1558297154224275530) (lf 864793387868880954) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 7305577260705321746440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 7674728314962298044424) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 119854284357643) (lf 7305739405685070168100) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 963864884029227052) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307497435301) (lf 963882476215304264) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 837755301926486044) (lf 7453250294686092181516) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1116978477548339228) (lf 7969930297422576746566) (lf 1433647)) (node (lf 8781650092566125297862) (lf 117653516124212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 9150621000632472748108) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 117656804573236) (lf 7969741118750436147220) (lf 1237015)) (node (lf 66524816023607) (lf 3624304680) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610110881943) (lf 117653516124214) (lf 122610110881943) (lf 122610110881943)) (node (lf 1729448235124916288) (lf 9150621013826612281444) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 86321998758028) (lf 116557292929096) (lf 7674728322658879438870) (lf 86321998758028)) (node (lf 6644392003) (lf 1026937269984591912) (lf 6644392003) (lf 6644392003)) (node (lf 105784551419033653416149022) (lf 954865383100809274) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 7453160220494521352200) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3391845) (lf 5682263784414951669772) (lf 1630343)) (node (lf 31339370061833) (lf 1117018059967332363) (lf 7969822193439333613606) (lf 31339370061833)) (node (lf 8634058124478226456714) (lf 9150539918246993887276) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16577781927) (lf 981902372551442504) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 102263909990440) (lf 6051207677487115059220) (lf 1187857)) (node (lf 16040452267) (lf 954848888547246108) (lf 16040452267) (lf 16040452267)) (node (lf 123159329734800) (lf 981901273039798324) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007251) (lf 8634085149367948017748) (lf 2007251) (lf 2007251))) (node (node (lf 3825475607) (lf 9328721974) (lf 7674728321559367811092) (lf 3825475607)) (node (lf 16644571321) (lf 4832280616) (lf 16644571321) (lf 16644571321)) (node (lf 1777753) (lf 981901273039798326) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 1103463281961631756) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 128649974579211) (lf 891797393312579610) (lf 14966841503)) (node (lf 55531042086981) (lf 1117012562409111592) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 954868679756546112) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 828737101985218568) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1008922873824018516) (lf 936849882931986464) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 963864884029063212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 8634031095177303195712) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 3408241) (lf 7231799293808627335180) (lf 1269899)) (node (lf 8633913991695816810634) (lf 954848888546983964) (lf 7231952435987167510576) (lf 8633913991695816810634)) (node (lf 130306155323533) (lf 9150638997438796218412) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245291) (lf 125351842578504) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3422740499) (lf 136347495235595) (lf 7305604288900155785236) (lf 3422740499)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 1026943867054456884) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 8486529212276024311894) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 136347495350283) (lf 6272631657866327261206) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 963875879145439272) (lf 34638576148527) (lf 34638576148527)) (node (lf 8120901705) (lf 1053965465221333046) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 7674476113383164837896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3342673) (lf 7231952413996934955016) (lf 1089541)) (node (lf 125355869642914) (lf 1026938369496236043) (lf 7305658340891777351716) (lf 125355869642914)) (node (lf 48933166964745) (lf 9150422824656682041388) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 8486511185782886891584) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3383707) (lf 828739301008474124) (lf 112710479093893)) (node (lf 95119232770189) (lf 85765531271196) (lf 7969903268128231079992) (lf 95119232770189)) (node (lf 7449731143) (lf 105557948629044) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 963882477960216652) (lf 15906480301) (lf 15906480301))) (node (node (lf 3556941829) (lf 1116987273641295883) (lf 6272631656766815633428) (lf 3556941829)) (node (lf 65425170161703) (lf 864785690750451752) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 102262098051126) (lf 47834326425623) (lf 47834326425623)) (node (lf 16040845503) (lf 1053962167089184858) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236565) (lf 1008911878976176192) (lf 7305703369191469744150) (lf 18143888236565)) (node (lf 106115691389105) (lf 954875276826345512) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287405265141786) (lf 954865381221662778) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 8191020976244990836744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 7674737322161552801800) (lf 11074183301)) (node (lf 126455045701766) (lf 1026943867054456843) (lf 7969876235535350530084) (lf 126455045701766)) (node (lf 99740291233317385788735498) (lf 1035922479140896812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029808136231) (lf 1035940071326974024) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 963856091493089308) (lf 7969786150348663422988) (lf 1433745)) (node (lf 7449485359) (lf 1008892084880850972) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 126450682888244) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 8412679184486756958292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838725143) (lf 123154631229492) (lf 6789194534027151147028) (lf 5838725143)) (node (lf 35737953542185) (lf 112155286732840) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976631495) (lf 126450682888246) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 1117019159479058534) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 117656804573256) (lf 7969885235038023893014) (lf 2214846487)) (node (lf 15235326147) (lf 1117009263874179112) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 9150548933142830039098) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178801) (lf 8781325793804024987656) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2751602697) (lf 3539301) (lf 6272559594774731063308) (lf 2751602697)) (node (lf 10920724719606218129416) (lf 126451354222603) (lf 7674728331454972461094) (lf 10920724719606218129416)) (node (lf 44535388921925) (lf 8486466138791496826924) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 1053959967663112264) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 112155286634507) (lf 6789077440436839301140) (lf 2214731785)) (node (lf 1450033) (lf 1026906483658915868) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1053958868151468084) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1026937270790029396) (lf 2023603) (lf 2023603))) (node (node (lf 2214764553) (lf 117657073008694) (lf 7969885233938512265236) (lf 2214764553)) (node (lf 1531963) (lf 119852807667752) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 116555749425206) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 1103489670777962516) (lf 3162383) (lf 3162383))) (node (node (lf 6509830173) (lf 7516782603) (lf 7231952423892539605018) (lf 6509830173)) (node (lf 117111747289283) (lf 123152819290152) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265145767599913156766) (lf 1026926274868215872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473723) (lf 909801896485847048) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8191102041038283653128) (lf 1335429)) (node (lf 1351717) (lf 1026937272601968724) (lf 909834881834975264) (lf 1351717)) (node (lf 127008023044291) (lf 1116987273641361452) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024067) (lf 8265105220901695832128) (lf 6913024067) (lf 6913024067))) (node (node (lf 42333143965709) (lf 3424627) (lf 6051225687487578062860) (lf 42333143965709)) (node (lf 26941055131685) (lf 1026906483658653724) (lf 7453367408067613327408) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 112155286749236) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407411765419) (lf 1117019159478976584) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 94562832187403) (lf 8191048004439824875540) (lf 12013707411)) (node (lf 12550824099) (lf 8486511165991677591580) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 1117015860944044084) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 8634112172065223917654) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194837147) (lf 963872583899070522) (lf 6494001593950499291158) (lf 120407194837147)) (node (lf 106115691405487) (lf 105560632983592) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930389) (lf 125351842578486) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440925) (lf 5682263782215928414216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 7969822176946659196936) (lf 1409392645)) (node (lf 125355869642884) (lf 1117010364392734806) (lf 7969759141945038684196) (lf 125355869642884)) (node (lf 48933703852041) (lf 8043645201829859950636) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603336999258325028) (lf 1026926275673751616) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 117656804573195) (lf 972854491231813644) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 954848888547082268) (lf 7674755366246876266558) (lf 130304007577765)) (node (lf 14966989007) (lf 1008911876090232884) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 9150566957436944203852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670547) (lf 102263909990452) (lf 7674584206371291693076) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 963864884028997672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 963875879145439286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15973728446) (lf 1026943867859796064) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279039888305635348) (lf 105560632983563) (lf 7305739397988488773654) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 1026932871938015272) (lf 106115624272048) (lf 106115624272048)) (node (lf 120410684874907) (lf 1026922976333332538) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408169) (lf 6051207670890045292552) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3244383) (lf 7969903241739952013320) (lf 1105927)) (node (lf 31338833174565) (lf 123154362925152) (lf 6789194543922755797030) (lf 31338833174565)) (node (lf 120410282221763) (lf 7896125292435443646508) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400242012120989734) (lf 963886874261880904) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 7674674273965792755724) (lf 1695883)) (node (lf 7449468967) (lf 837755300114546716) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 954875276826345524) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 8265123246295321624660) (lf 974931) (lf 974931))) (node (node (lf 963857191810515078) (lf 128652189450292) (lf 7231952420594004721684) (lf 963857191810515078)) (node (lf 66524279119913) (lf 123151745187880) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068439) (lf 954875276826345526) (lf 135804653068439) (lf 135804653068439)) (node (lf 3514795) (lf 134699301470216) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 123154362794056) (lf 8191264178321450680342) (lf 6375596059)) (node (lf 14161633475) (lf 1035945568885194792) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 1008908578629353530) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 7305604282303086018568) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79174032212100) (lf 3457383) (lf 7231790286609372577804) (lf 79174032212100)) (node (lf 58827831894059) (lf 128650377510923) (lf 7674755353052736733222) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 8265123224305089069100) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16644882660) (lf 1026940568519524424) (lf 16644882660) (lf 16644882660))) (node (node (lf 5436088337) (lf 117657073008680) (lf 7674521155976508391444) (lf 5436088337)) (node (lf 62125695672361) (lf 7822338307344378200092) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 1008923970718318644) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 1053958868554301524) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972860937) (lf 123151745204235) (lf 8191327227616722354196) (lf 5972860937)) (node (lf 1414162721943142426) (lf 128649974431784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882121) (lf 1026938369496236086) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1103483074916057126) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 136348770959432) (lf 828752495148040224) (lf 1335331)) (node (lf 117111747289221) (lf 125351842578472) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338129) (lf 1116998268757803072) (lf 6510338129) (lf 6510338129)) (node (lf 3309887) (lf 6125057697579801018376) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 7305649318299359805448) (lf 548871)) (node (lf 6644097059) (lf 1026932871938015243) (lf 972868784883023904) (lf 6644097059)) (node (lf 1026937276495052932) (lf 1117021358502264872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738332016672) (lf 918839884616663104) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 9664798852) (lf 3457387) (lf 8191020978444014092300) (lf 9664798852)) (node (lf 129204361732267) (lf 774704900767809564) (lf 7674638261661448142890) (lf 129204361732267)) (node (lf 130306155323595) (lf 8634085127377715462188) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076604459) (lf 1026943867054456904) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 125353386082344) (lf 6051225691885624573972) (lf 11879456905)) (node (lf 106114751783085) (lf 8486457122796149047324) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1117010363385823284) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 981902374027870294) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573028833030750228) (lf 128651921014838) (lf 828744798566613014) (lf 10330573028833030750228)) (node (lf 104466155454634) (lf 954865381221548072) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510288981) (lf 1026940568519524406) (lf 6510288981) (lf 6510288981)) (node (lf 3375385) (lf 630578716770140168) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3440973) (lf 8191120055436793167880) (lf 1204363)) (node (lf 55528357437477) (lf 1117009263874179083) (lf 972886377069330464) (lf 55528357437477)) (node (lf 1035945575865442438) (lf 1026915279751790636) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369789603) (lf 9150548936441364922432) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 7453178237092054122508) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 774704901304713244) (lf 7453367412465659838520) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 125351036895284) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 8265096220299510841420) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013756563) (lf 1008900880973791243) (lf 855765297221861396) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 1035913683719208988) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098997070630109332) (lf 128650377510964) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16711884985) (lf 8412724223781565628506) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073868947) (lf 102262098051083) (lf 7969741119849947774998) (lf 120409073868947)) (node (lf 12819325103) (lf 119852807815208) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 128650377510966) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 6789068426640514777096) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 7969849198544423469064) (lf 9463472261)) (node (lf 56628003282983) (lf 1026940568519524363) (lf 7674638258362913259556) (lf 56628003282983)) (node (lf 50033081294923) (lf 9150449846254446313516) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 9150639008433912496192) (lf 15906676933) (lf 15906676933))) (node (node (lf 647179) (lf 85771235426332) (lf 6789167508031340363788) (lf 647179)) (node (lf 1062946280693907596) (lf 1035913683047710748) (lf 7969903274725300846660) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1116998268757737524) (lf 14966972615) (lf 14966972615)) (node (lf 16040943823) (lf 1026932872743518284) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558232961156) (lf 112155286732811) (lf 7305658332095684329492) (lf 116558232961156)) (node (lf 66524279136309) (lf 1053936877918584872) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 1116998268757737526) (lf 119311441748119) (lf 119311441748119)) (node (lf 925793) (lf 1053965465624068192) (lf 925793) (lf 925793))) (node (node (lf 86321998758028) (lf 112159246352456) (lf 7969849206241004863510) (lf 86321998758028)) (node (lf 5033746499) (lf 963886874261880872) (lf 5033746499) (lf 5033746499)) (node (lf 999919527894007962) (lf 8265060181606887161914) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 7010438362724686807048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3440993) (lf 8191327221019652587528) (lf 1122439)) (node (lf 31339370061861) (lf 1053967664244621323) (lf 7305739406784581795878) (lf 31339370061861)) (node (lf 129207314768067) (lf 8265096202707324796972) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911047) (lf 1053958868151468104) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695903) (lf 3624206343) (lf 8191291194421656813580) (lf 1695903)) (node (lf 16040468655) (lf 864776897878818844) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199888) (lf 112157702848564) (lf 114912791199888) (lf 114912791199888)) (node (lf 1666396739890462770) (lf 9150566961834990714964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825393685) (lf 102263909990454) (lf 8781478922788425629716) (lf 3825393685)) (node (lf 8120639529) (lf 136347495333928) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 112157702848566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 1103496267042521096) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 126452897726536) (lf 747682203089240090) (lf 14966579355)) (node (lf 55530505183301) (lf 1035947767908483112) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 9150639005135377612858) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522869) (lf 738665108095631368) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 6272640657369000624136) (lf 286739)) (node (lf 15235063971) (lf 112159515082828) (lf 972874282441244704) (lf 15235063971)) (node (lf 47834058006599) (lf 864785690750517292) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101313232) (lf 8265096213702441074752) (lf 15101313232) (lf 15101313232))) (node (node (lf 352267) (lf 3285391) (lf 6272568601973985820684) (lf 352267)) (node (lf 129205167022243) (lf 864776894657396764) (lf 7674674290458467172394) (lf 129205167022243)) (node (lf 130305886871693) (lf 9150611975841031946284) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630361895557480490) (lf 1117015860944044104) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 7516520459) (lf 6789095454835348815892) (lf 1204243)) (node (lf 97318457409680) (lf 8412679153700431380508) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 1053962166686400564) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 8634085150467459645526) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029859676187) (lf 7516635147) (lf 936831191234117654) (lf 50029859676187)) (node (lf 855786745484361882) (lf 1116994970222805032) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769417) (lf 1117012562409111606) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 6789032397843495747592) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3178833) (lf 7969786148149640167432) (lf 1597587)) (node (lf 125905692565667) (lf 1008923970718318603) (lf 999917870841004064) (lf 125905692565667)) (node (lf 40136939708425) (lf 837764093523214380) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 981890279399964736) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479126669) (lf 3187075) (lf 738667307118886924) (lf 112710479126669)) (node (lf 97318390292645) (lf 8412490002516081475612) (lf 7453376419664914595896) (lf 97318390292645)) (node (lf 6375989323) (lf 102259413696564) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 8412679180088710447180) (lf 15906726061) (lf 15906726061))) (node (node (lf 3556941843) (lf 94565516541963) (lf 972858889278324756) (lf 3556941843)) (node (lf 34638307680295) (lf 94561490010152) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1008908577555300406) (lf 1761367) (lf 1761367)) (node (lf 16577847519) (lf 1026940569324912730) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043618171440365453450) (lf 954868683179196480) (lf 7969759134248457289750) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 128649974579240) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224275482) (lf 864793390553235514) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 7453151213295266594824) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7969876220142187741192) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1117012562409111563) (lf 7674674287159932289060) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 981879282807144492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9003074083391570215076) (lf 981896874993221704) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 85771235688476) (lf 7674611223571009454092) (lf 1187979)) (node (lf 3288719403) (lf 85766739247132) (lf 7969930299621600002122) (lf 3288719403)) (node (lf 1712209) (lf 119852807815220) (lf 1712209) (lf 1712209)) (node (lf 1076488969238724782) (lf 9150639015030982262860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3691175955) (lf 117657073008692) (lf 8191102047635353419796) (lf 3691175955)) (node (lf 3825655849) (lf 102258474123304) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 119852807815222) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 9150639028225121796196) (lf 3187075) (lf 3187075))) (node (node (lf 10537304204) (lf 116553870278667) (lf 7969876227838769135638) (lf 10537304204)) (node (lf 13356277955) (lf 1035944469373550632) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 9150539925943575281722) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 7674521149379438624776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3424613) (lf 666609712812425228) (lf 1122313)) (node (lf 10920724719606218145828) (lf 1117018061242564708) (lf 8191183122324250886182) (lf 10920724719606218145828)) (node (lf 8634058123378647646346) (lf 8043744281021662281772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15503777959) (lf 1008923970718318664) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731789) (lf 105562176487464) (lf 6124994653782087483412) (lf 2214731789)) (node (lf 12819226791) (lf 963856087936204828) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1008922871206674484) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1008922872280514644) (lf 2007219) (lf 2007219))) (node (node (lf 5972959255) (lf 112159246352438) (lf 7969876226739257507860) (lf 5972959255)) (node (lf 2031801) (lf 112155286749224) (lf 2031801) (lf 2031801)) (node (lf 53332287348821) (lf 1008922871206674486) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 1103475376589717516) (lf 3244301) (lf 3244301))) (node (node (lf 2214846493) (lf 128652189450312) (lf 936833390257373210) (lf 2214846493)) (node (lf 55531042021381) (lf 1026943867054456872) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070879) (lf 963875879145504832) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 855758700152094728) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 7305658325498614562824) (lf 1106053)) (node (lf 12013887651) (lf 1008922871206674443) (lf 1071957873766367264) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 981879282806980652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 954868681635692608) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 3457393) (lf 7453160222693544607756) (lf 1400971)) (node (lf 8633913990596238000266) (lf 963856087935942684) (lf 7305739412282139934768) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 1116987273641852972) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900137643) (lf 1117018059967332424) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5570224147) (lf 94561490010123) (lf 7453178241490100633620) (lf 5570224147)) (node (lf 3691421747) (lf 981870488190664732) (lf 3691421747) (lf 3691421747)) (node (lf 12544182333624451366932) (lf 1035951066443415604) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 8634103164865969160278) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 136348770959414) (lf 6493992586751244533782) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 981890277923356712) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622509781) (lf 123152819290166) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 7969624018563054534664) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3375445) (lf 7305739390291907379208) (lf 872488965)) (node (lf 1026915284114751620) (lf 1035945568885194763) (lf 7969741127546529169444) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 864785691287486508) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848542276) (lf 8634085138372831739968) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112711552966797) (lf 3178881) (lf 882782497342226444) (lf 112711552966797)) (node (lf 130303739125925) (lf 837755296490618908) (lf 7969930289725995352120) (lf 130303739125925)) (node (lf 7449862223) (lf 954868679756480564) (lf 7449862223) (lf 7449862223)) (node (lf 1067481769849749676) (lf 9150548943038434689100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704687637) (lf 1116987274916986924) (lf 6493992585651732906004) (lf 5704687637)) (node (lf 65424633159703) (lf 94562832187432) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1116994970222805046) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730462) (lf 9150639022727563657306) (lf 16510730462) (lf 16510730462))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 7674638250666331865110) (lf 18143888236557)) (node (lf 106115624272048) (lf 963882476215304232) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245066955) (lf 963872580610621498) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 8781316786604770230280) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7969885227341442498568) (lf 13221666949)) (node (lf 126455515504774) (lf 1035951068658057312) (lf 7969885242734605287460) (lf 126455515504774)) (node (lf 113813212455107) (lf 1053936877918814252) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427854647335) (lf 1053954470104891464) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 981870490002604060) (lf 7231952416195958210572) (lf 1695889)) (node (lf 3154468903) (lf 85769423601692) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 128649974579252) (lf 62128917192777) (lf 62128917192777)) (node (lf 7583965233) (lf 8486466160781729382484) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838921751) (lf 125351036878859) (lf 7231916391796985692180) (lf 5838921751)) (node (lf 4362543157) (lf 116553870114856) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 128649974579254) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 1117021358502314090) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 117657073008712) (lf 8191246163922941165590) (lf 4228128799)) (node (lf 13624729795) (lf 981902372551442472) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 9150566947541339553850) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211569) (lf 693629111553441800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4899086345) (lf 3359079) (lf 6493920523659648335884) (lf 4899086345)) (node (lf 1400875) (lf 1117019159478976523) (lf 7969876236634862157862) (lf 1400875)) (node (lf 44535388921869) (lf 8634040091381441675308) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 117655261069384) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 116557292929064) (lf 7231799298206673846292) (lf 3288473609)) (node (lf 26941189365801) (lf 1053928081825792028) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586627) (lf 116555749425204) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 9150611997831264501844) (lf 1859795) (lf 1859795))) (node (node (lf 3825475605) (lf 119855827861558) (lf 8191246162823429537812) (lf 3825475605)) (node (lf 34638576050203) (lf 123151745204264) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 1117009263874179126) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 1103489670912180246) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777233) (lf 9329049672) (lf 7674674281662374150170) (lf 53328528777233)) (node (lf 125907840311491) (lf 1117015860944044072) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1035933474257174592) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 936823494652723208) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 6494019600652427411464) (lf 1597573)) (node (lf 29140078338083) (lf 1035944469373550603) (lf 936856480001851424) (lf 29140078338083)) (node (lf 127008023109831) (lf 94562832269356) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913024035) (lf 8412679173491640680512) (lf 6913024035) (lf 6913024035))) (node (node (lf 42333143932933) (lf 3473779) (lf 6125012663782550487052) (lf 42333143932933)) (node (lf 26941055131661) (lf 1035913683047612444) (lf 7969876242132420296752) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 116553870131252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 129207851638955) (lf 128650377510984) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 738671705165398036) (lf 14161191059)) (node (lf 12550824083) (lf 8634085118581622439964) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 125351842578484) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 1035945569556414550) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 963872584167505978) (lf 6789149499130388987926) (lf 102814874558611)) (node (lf 106115691405471) (lf 1116998268757737512) (lf 106115691405471) (lf 106115691405471)) (node (lf 123159866687700) (lf 1117018059967332406) (lf 123159866687700) (lf 123159866687700)) (node (lf 3473693) (lf 666607513789169672) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 8191183105831576469512) (lf 2483134469)) (node (lf 1368103) (lf 1117010363385823243) (lf 6789194542823244169252) (lf 1368103)) (node (lf 12101460473106039095364) (lf 8265006130714777223212) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 195719848296484) (lf 9150611986836148224064) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980976582794) (lf 123154362793995) (lf 6789140486433576091660) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 963856087936040988) (lf 7453376426261984362564) (lf 130304007577741)) (node (lf 16040730831) (lf 1026926274868150324) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833839) (lf 8412724216084984234060) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670533) (lf 105562176487476) (lf 7969732111551181389844) (lf 117108525670533)) (node (lf 1515577) (lf 981879282806915112) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 981890277923356726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135255903944894) (lf 9150612004428334268512) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1279039888305635340) (lf 105562445316160) (lf 7453313350578433622038) (lf 1279039888305635340)) (node (lf 12953518256) (lf 1035940071326973992) (lf 12953518256) (lf 12953518256)) (node (lf 122060489244874) (lf 1035930175722291258) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457321) (lf 6124994647185017716744) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3277151) (lf 8191264170624869285896) (lf 73735)) (node (lf 22542605918217) (lf 123152819290123) (lf 7305703377987562766374) (lf 22542605918217)) (node (lf 129206375243971) (lf 8265060173910305767468) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911075) (lf 981901273039798344) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302663) (lf 94560953106443) (lf 7453340366678639755276) (lf 1302663)) (node (lf 7449600047) (lf 9150422815860589019164) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 963882476215304244) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 8412697198885266473044) (lf 974899) (lf 974899))) (node (node (lf 117657878806662) (lf 7516618763) (lf 7305739396888977145876) (lf 117657878806662)) (node (lf 8120639541) (lf 125351036878888) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1008918473160097846) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 1103473177297993736) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 123151745351691) (lf 7969930271034297679894) (lf 4228112407)) (node (lf 15235375299) (lf 1053959967663112232) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 9150593969139103825978) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 7453178234893030866952) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79174032212100) (lf 3539303) (lf 7305577262904345001996) (lf 79174032212100)) (node (lf 58827831861283) (lf 1117021358502264843) (lf 7969903258232626429990) (lf 58827831861283)) (node (lf 1495239061920104460) (lf 981879284283686956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1884388) (lf 1035947767908483144) (lf 1884388) (lf 1884388))) (node (node (lf 5436219409) (lf 119856096297000) (lf 7969669061156398088212) (lf 5436219409)) (node (lf 62126769446957) (lf 8265060165114212745244) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 1026938369496236084) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 9150639019429028773972) (lf 2040053) (lf 2040053))) (node (node (lf 3825475593) (lf 123154631229494) (lf 7969687076654419230742) (lf 3825475593)) (node (lf 11584834533905444192282) (lf 7516635176) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973401673) (lf 1035945568885194806) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 1103500669115629636) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 954875276826345483) (lf 972867685371379744) (lf 2617548835)) (node (lf 125908377182341) (lf 1117018059967332392) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332689952801) (lf 7822338327135587500096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c1494295812e0a52973c09725cd0a5e04b82968a4f1c0c293442380da108a0adc06902b505860348160810b019c04240bb812602ea05cc093017102fe04980be82bf01a40af415d80d20572327c7010c9d14b6381852c8a531c0c29445258e061492295c7030a551ca637f87288b0b02542c241ab812a06aa0d4c095035106be04a81ae884b01b4212442780da109a210c06d08414c361eb930ca81704249c9425980d60962a04c2f327491f0e3e18282a6f701a49bd4193811a04440da8192a80f18bc01954058d5a1cb2a01c7e30f9f22643e754018d621cb29c7c6b505891f169c787c4a7ff1ad424c53fd804200bc2114795811a1e529d9c3af073110a603684288f2b065c14293b30f291ff643087fca7f71bcc39d48218ffe20823c8c8af0f214fce04580f1054600fc05153a380d64fca9bed3a305094ba604b92e88ef70a8c07887d4819b1dec0664047808e019c9be52fb80964bea9fcc10b097a03aa9ecc01527b21dba9fbc7b7014d021e0268086a7eb1b5426d53f38cd2094a9f8c8090ec54fbe02f80910eb24f6a9f6c3c727a54fae08593e8903b22c440e53e9812e0b84075446d813211b23bac05f019a1dd4457876300f6000c9b945fd8bfa173a9f3c10327c911c604c8470a7cb01ac17180eaa7c710e426c53e181ae03a418753df81ae0c429edc4a500be0f1c9ed53dd80be4f6e21984168ef303343bc876700f51dfe3bf80cca7b322943a953d78a4616929eac0d301ca0c3a9e9c68708a94bd62ff92f4a7a31dd40665373a6e609329e7c05502814f361d78304a79717fc26f47fb911e1fea9e4c0d301ca0c429bfc015019a4dfc3a847c990c21f229e3c0e909d54f1603481eb0a9a0572402c8a510094f0e10582c690271ffc40953c1876a0c429dfd361274d1ede3db80cca77b082c11947778eee03329c0c377019a4e040c952f5819a137c97a8774a7771c7c1b753b98232225a140c37705014ede27a85cb0b5d4ed604782808fe322cc3f853b3911e1f1a98bc067262d4ec641a87ff0ee54e6e049810305764e6a3abc75710692c260988137161109461718250a75f1f8c3dfc8990f7d01f606980df00f94eb62cd836e90a322cc428477d8efa033241cc8b310714eae18c8324a7530c641bd5317820e01f23e1c7c3262e0c0a9d3c31906454e9625f80ea8f5f04043d7489780d2225a9cec31927394e8e066937f0f894e860259322a73f019c08480848f6722943d94767914a1d9a041c0670092020a3c1c061019a1e0c0ac539d86464d6c1bd47ef916a1fba3b6c8b10ed94de6373937910d54e6e02880b8a73322c43e2539580c64e529c5c0cd014a1ede3ba88af0ed51ebe049804701711d664098757819a1d643bf474f8f5e1edc3a787570ec620449c553978ef203329c5d38b00f52036452880ca72b080c126539380964be29c8c0a306061db49c7c8b10fad01f6024807ca71b026425c80ea8f071e0c45287788fb71d5c3ed538b800a105a9c4c2ef270f01ac1285385911e1e523c9c8b10f2520264578808a70703349c0c79326ff22c43bb41ad812a06b29bec10100f94dee08c815a8f0b1e1444787b4a6f322d444d423d812e08f2985c09926154dde3ab87b6910722cc441537585ca040c18753738f6e03343ab877c847b0bac14a4235846a007411e41b1812a04840d847d5860603343ea88af0ee94dc603582ef0412094244bc1e902b51d6e3ad8896a6df007c0188232a6db013403f536b820e0c3a3f6c09503611d7e3af87eca6b74d6c3f753698e06166439453678426085437e5365815e12829b1c19103794d8645487df91661f7a9afc70d082614ea9aed30f00651fa645a87e8a6b722d43ee535989e614529abc1570675227644e86e6a6ab1e7441dc8ab10754d4e3898738a6a30b9c1dd478d824e1bf23aec75d0f19213e03c857f1fa11d863b0884f0b594d3e3938612a69b215c43487f6a69720dc9a4c8b5109d4d1e0c8837ca68b20dc421c8b510854d0e0988324a6830e241c5831d05254cfe192933d8f3a1f8645587e0a67713d42d75339805a00bc319533784320bb41495335815e072a999c7110af6055c29e53318dd61cb2997c2eb05214cb6174829289db1ac41fd849889cb139406b84eca65715c4994c4f10a254c9e00d802f08054c961d083888257156c2aa812aa647019c0415321823a05022b4c3d70ad14c7e04c84c107ae11c298ec11902814c6e33086fca63305040168238a62f22bc3ea531588464c4e330866b0df94c4606e80e300654c3e106820f0df94c3603684c108414c2e2618470991b323435a86ad0c7a18646494c8d8d6a3232984c4cb01d54c1e08f850ca60b1bc437b8564a6071c6c789485b915e216a980c11902854bfe37f87130e514bf625e84eaa5f7019c0838080a5f3019c04052f789b2202497ac8af105d4bce38987190cf515a604c84c108d1158e2b486f30ac54bb604c83d125d94bc625d92ef80da0f3c211407f80ce042403f52ed890a12e423452eb8dda1cb2974c2ed05294b9e1088290a5cb112c346486d916621b2971c6ed25c31ad439652df889616ca2c2c129035515e62bc8eef0ae63c422bcc5790b0a3b6296ec4ff0a0200ca96dc31b07260de212cc21105d2096296cc5cb25af13d42d652d585fe0a921a4c249069209ba969c4d309ae3b12968c413087d) (ReplayFast.packedGroup 6 0x1184a4954eb907221b431b86e10a2553a627e852aa9cf068c0e654e587f614aaa71c4fb0a51538627d8526a9bf22043e554dd87f6193aa6dd35b27555366145838ca98f20ec3f94a778c461a8253ac4610b7d29c6440882294b3068c2e04a49811a0244a5d84f3146f214c41d8514943f200c4184a09827e14aa4f4c6270c4a00ca4dbc4fd0b7d260e37985be9183230453a94c714b21d244c189b6918329d44608855110e20a4048808b0d72287c5388a3713d2282251bca750d5a29da50fc091011e1a324d2c2a90f9e1fd2460ca75298e2964048808b011e287c52485d9146e28244d285c30b7e1bb4379873b0e6e1ae44608a710d1a222441589e988fe134c4f448c183ca0bcca638a5911820224048808b011e1b1c075872d0d2a4334a69c1050c1d269653a94c714b21764a6989a50e6e1a4c53bc741284e29daa6bc139038153563e982aaa9a729d4a6a84c529a528dea638a590bb229d451b94d5934a1cda51bd4c714b2176451b85bf08c2116453a94d38d9e0bcc4d2873a946f531c52c85d90de61cec39b82f3146e534636792f1897e183a51bc6ed2809287ea638a59011a0244a5d85b10b66287c2e484ef09ea28dc38d85970ac2182c9788524a99f1fbc3cd54cd85161a8aa65c28b070d532618c837ca98f1d1c53a54c584160a4aa60c09101165302a61c091011e52f2a60c4d508fd52fe39983889307260c4d2c7130e8229da4c1c08d0122023c39b87390b9217642ef83910742292451b8983134a13d418d837f269a16d2a5ec6190d1d52ee27985b2a973018c408880d26ee4e5c005824ca96f006c11954b5a66a03ac04981caa9670f3c210439b86ee0e6aa58c46d08e20f4425054af80aa08e2a56c76d10154fc620b93f100f552ae3808238a95318a4350529f885e10d494f54a785ce12fc36754a5812a178c2ec80eb004206aa2f3c5e72947140c2df54a183c604840d4549f8d6a127aa4ec5b90b09526e38d8738a933041c043549783c6056aa4ac64b0809524e28185d50b7d52461e7855b2885523e079804108f6029aa22c6ab288952360d481ad025216faa45c30f01d2139aa44c1070109501e085830e8ce718c4a0346718ce219cc37e54878ff60e62a42c7030e59520e04981cca90303940ad547f8bbe182aa3ec55102bd0f6e1ed83d90df951ee248872ca703023c16c9380a6fb023c16c837726f951e61e98402a8ef12ec211547585ce1ce2a39c4c7085151c6254881aa8df0b94187546d804e056aa35c02d028151a638d85df0e75519e0f5815aa8cb1ab435354638d8e1cdaa30c01b25f1517e00c92f8a8bb07a417283b507550c2e173830aa8b70b9c18754598cce108aa2bc10b09cd51562d38196a8a70e7c075545185ca07b49fc530983da4c22a27c60309b151361e18414a89704640ae540983d201a4a04544982ba00bc210544787a6101a984c2f32611511631186a6a887131c21054418c8a1bf2a1fc31906f150f623d80a486e31c9c1b8543b880e1ac424e5439880a00c411c543789761082a1ac64b28671c9c34154318ca21a02a17c64d0e5950b60188404a8571ac424c54298e4e1682a13c6ff0e59509629785f4a82b50541d554238a9a0582a10d30f0475507e3b3807aa83b1324977541b8dfe0db2a0cc7550fb9505e1d5871b282b0bcc39b54138786105aa08c71b0e6d503e26480eaa81b20bc26c53f78d5a3012425c84b113d4fbe392836ea7db041424980bc8f871abc16343d5811e0a7410087c287a70f541e986fca7c7077440d53dd87560bcc9e9c71b0bbe1cda9e8c7e90fb94f36160872ca797012497c539185a2096c9b9c0f1007e0a8c45a53198c921cb298ac551084d22de39386808f870b3c3e148b581164e423bdc08b0ef522ce04593f69163018c9b948af80da4c52455c4ad27dd1d3e032874e8503023c14048a581f24f8a451c4a92795228616993cc913b02449e9489981224fb2449c0552631020603680809123129c9ee488f80aa08ca03dc05f00f5092e031824a814f022c0534283811e0a0a0cac08d0329065e0468196882f019420b40a38116028a228c09108a1105603284148837019420d441980ca1062127c063049d0936031824c82b301840ac444f8122113a229c09108a5029604580a48153022c0544285811e0a1222ac09108a921ee455889c90df22ac43d48479156211a3c5c8ab0f1521a6455886e904b22cc4124753914a1d4a3c0c8a50f01206e45793d0900322bc40d47f990021fe23f3c8010fcd1f4e40087d28f8320043e047a390021e8a3c7c8010f1d215e4348856909721a4425483f90d220fa415c8691055206643488188f4321a43d048879132221a43ec89910f920a644c8828902f226440b4871913221c23aac8b50ea9220645a888090ef22d443b47ff8ffe224a431c7ff10c520d63ff8834900f1ffc403486190c2224242fc88f10bd1eae44787aa8ea322c43a848039162200a3d6c8b10f591d3645b874c8dcf228c373489f91421b9a44dc89f0dcd1d5644d86e6802b1d5400a47538ea600523a8c7510029064e0e9819284a301ac12853698e2e4da299bc097266d4cb604b932ca65f025c997532180aa4c82234c09908d1030604980c0817b024c05e446b813211aa237c09908dd0956035825484a701ac129425780d6095a14cc09705310a4604b82908527)) (q (ReplayFast.packedGroup 6 0x569e1f595a58c3218da36ec6dd0dbe5632ad1c5030b7e53d42b555a187ce18daacfc1cb0392013c05e559d88c2127aacdc47d2b3320ac4394a718c3229c434455958c3221ac4408688aadb1aec30d8688aad7014c06054f1a02649942179266a8db1864a2fc63928b353c443a543b906e210c29e53438132024c01580192876126a893c1332b2d448e31486c50d51443e1c88738a20b089c31f5099825a145284ad105213211d484a510588ee11e48e64a438a5e167a515c33b01b6033c18783be9433167497f4a138b3655aa4cfc099012e5114049802b00321ab44cf489f913e268e41f85129343449488781b720f1267e203849e92ff1ae439c49798c7225d643887e292e30c5c9a1496d862e0c924b3c59729c1252e88f81b720e124f6223844926fd23fe2c6872091f3033ca2f48eb87220eea472c2272ae90cee19d836e91b3026404a85d90b850ceeac3833a91af112c34448d58d72234e30c827b0d15233622585ac9197161c9ac48c784f61a3219dc029004e0c84a3688d30676231c46581311275232e00c80cf25f2232a464c5991191232e4768095026224f447289510322232c0ab816902ca253c2cc8fe2919702547dc80791289231e00c80cf25f2037401588cb118e235c46488d502ae213c46748c98dfe236219dc8d3004e00640a080290642033c97c86ff067e51b406e802b012e025447588cb119a2324463831b064a1f743f488d70676235446cc4fb0e2e22bc2b3433b86360cea46bc8ed11ae037406c85990b3a233c46a85f511b201e40ab85cb1fa523b604c80952b0923ae47588d3004e00640a080db00524e1c06792f928da024c04a88f911da23fc2ce94e1133e055ca2c48ff934607d452148f991d6234c01380190282036c0149387019e4be4a368093012a51640ab88f912964414521819111fa53e447f494b83ea05bc0b58a310b323eca47cc8eb11a6009c00c814129ee28aa475c8d3004e00640a080cf25f20cfca368093012a259c49d88eb28b20c6419287e50eba1e8447c894b03ea05ac4bf859d1f65252e0c5807912d923e62b6816f29de06f40c8897891a7009c00c8141019e4be419f946d0126025446988f912ce232c49d897106320c943f2883f28b2566cacb8975013213cc4bc94932b2a25fa469c8d3026604c44a548d3919204dc46948f99342009c00c814101b600a49c3946d11f2234a19dc71102ae567c19d48f991f2033c00c92f901260254a2c8a4302ae05bc0b581f514263ecc2cd8a189343009c00c814101b600a49c380cf25f20cfca368097012a268446688c9118e0c6c19287dd0fca1fa441f8a4322463e6c0ab816f11aa1454279956d11ad448e18d816b0302567c19d86dd0a29290e8908f9f21d60ccc1319127076a448a4d0c0270032050406792f9067e51b4521893d11da0c5c19287e50eba20fcacc809901260254a2c8157133e524c4d084f32b3714540b781731f3d56664d1858703ea062c03c89989487009c00c8141019e4be4a368093012a56645159459148606447ce816b2209290e47f8a4313b207d403c8f9ea8b343a483581b721d528aea36833f01b600a49c38a2b01ba00ac2cd93d30bbe51642b14a2b8636025c04a959d064a1f74acd959f02ae0ccc51581912211567e878837721d1567604a8951129e06440ab90e8ab370c6c3f487ef06f6064451593578e224d5aaccc099012a55b42e185c50b9213bc2ec802700320504aca95931461565e27885750a2956562c381f50e4e44baac9c71102ae15d4099853d268a1452ac8c61904f6112c347558f89e6161c09b958d8a2a562e19295898fce2102ac3c093012a072aac2c4fd0b89560e27a92dea8db0364a3655818b921ceaabfc65f0df955f60498019012e00a439694ab059155ee13d837d0d1655e644387f4aaef089ca8055758c3218e2ab9c0db019e0c3aab8c7430e822982ab7c5df0c1955b604c80950a061712ab5c7170e5142a60dd81b5215155a60dc90bcaacf014c05e5565979a2ed41f38ba2aac71b6c370853aaac3085c10c86fcaabf1bf410c838caabb034c274555b821613a2aacc6550831555ea7e8470aaab0244257881aaaa717ec3019062aaa3013caa5554f8bf21742aa6d54d0bf2180c911554da59617fc910554b82060ac405e554983ca0e140d4554789161cb2aa2c5c125d9550e2648426aa830b84187552780d2549aa9fc50314b154f630c863ca88f0164a23553baa3603ac04a838caa7311dc23a907caa6f1d14a9ac7491ead54ce3a48f38aa631d04717552f90762212a96c7491a8554ae842817320d554a635486ad08d1549e0368562aa4b132439b551d8e2e5472a91c5a9089d548621e8439239d547e02a8146aa3b166c2ef8564aa37025c17580eaaa331ab43515517824e1fb29dac3090d6a02c416347c5859e0c0c3e293b485070b3c100829d05050c1636a8304aa2b1544a89c1e32a2304840ae550f8a9254362638426a9eb1304a7a550b83ca0e1417583aaaa130e149975507857e0c4e08180bc861b0c4c06a830caa0b02dc0e75503877e514430955018c2e18e2a7fc4f10ade1452a7ec5030b81052e08d81a8828b052c00d8144a9f713f429254f98b3253baa7bc59d29dd53d61eb842294e318dc4348884881729c424044018802007c20554f3820a02f2a78c7e7064553be27e8526a9db) (q (ReplayFast.packedGroup 6 0x9049f8c743122547b62df81aaa1734fc48f681b921714fc60dd81b5214946360b5921aa30f191c396516980da01a48c6816522553f5e27d94e49f0f11843504f858d6a02dc250498189ae09044c04a73878e113a529c71b2c31285650a8f9f1f0606dc7ce4a15942a3e1c0dc8fd6942b06ec0da8f8493bb08ac31f49c78c8e10124c0c743150525ee48390368a2f1c44278943b0a2d000e009800327e124e63f08322921b185c31b4907886610e495248f7abfa1cb2470c06d11c223a6219843922d12386036806711773eb42158faa865b01a403391868483238439395f300da01a4120832d117610cc21c88e902f605c487c8523239123a60368069237a4a940b2852322bd22ee19688e10482166439395f30dfe27744b589d502ae22ec53989e113021cb447489c709aa27ca474c94100d2582c35a91990456246a45dc06b00d2467c0bf9182865b23841208599065a27744b588bb13a90cb647082410b321c9caf9832d09ae28ec4c688bb82ae238439395f300d2019c7e2834f12190cb64bd8a2d2c622402120c8e10e4e57cc0348067004a005c49c8a732bf2101c120897b13ba28541968a52848323842cf852f004a005caf98a73080e1c9c12088f100d2019c47488f7120e0cb61f59035065a3f22120ca730cfe1944120896b09ae2632120c025002e101c036806900ce01741a782411f8a40d481b814f094e0f0c2158419117627344f0880b07de1d42b18c06900ce055c1a78fc4abf357cc49c8a7311c21c9c0128017080e57e4b0ac9dd0e8e27cab09c153029e4dfaafcc06d086610e4afb92a494e729ccb18493991c21c9caf986ff00d601a449c852f2bf2584cb0a81712342588e4d5872cac2b01ac0348021002e467c0b281472285584e0358069087225acb09919f02d6480ab09c03b087203e4036806b00d205c41a791a300f6129c1e1876310121052afcc06b00ce01a48098fbf02da3fa24d5c025002e191c203498192d60d3c47849398b3e2382477c6b30e59238647796152be62384539961291c323bc4709615002e008c11c961304be588a477c8ef11e123ee09b851a91c323bcb0a806725fe1c4c47089ab1ff1238603480671fa2008400b893911f62384b0c814711ee04dc7d9493980d6019c80d80691fa2005c01195f90472402c12d902f076a411c199893904522602477c0672c2a57cc37f80d100da01ac012801700464bfc477962f20ae406c215904f2c6229cc11c84052016096c81783b526a658ce39686b528b558c6486890091df58bc06880671ff20384477963113660c4452e8301205d58c626b81f9137558be0368069086658b68ea816b244d243647884d71219585e035806902e606048c15615ac2e1c9497f525f82de3f9a539c6792bf2585426b898d049229ca8c9c533232548d691a826924bd58ae38b9618ac535064191562784525162afcc6792bf1589612d825f205d5166a2c9500ac4701a40339621a336402c0b591feac3f098c0be9136ac3b3f0c0b48fa4ac2701ac03480672036481e8d3816b240d57ceaf987132c26585eb0b96192c37586c516859113a9586e2bd857f13b95866036806909f6159ab0bd6170b16161c4ee5617942a16444e6561592f6092452b5613abe6038c06880672c2613ac8305613abe657ac034960fa3be05ac91651878f0a461cb0796119f4e05b47cd560f80d2019c0bb960d82c63f128c3c0690f0a019c7dd8f9f02ce3fb23c2c78502fe05ac0ba90f48f0b1e14892817121d51e160b2817b230d0566127878502b144c60b2816b226123be48081f911dd582e00b80230d6257f2b04c1a30391581e3ef8324935727740fc89aaac0b05ac0ba90fcabe71c9caf9560387420eeab00c13727561f9441f9596abff56249d555fd8d6a08da47dc8fb02ae23a2afdc26304be48faafcc96b0492279aaf9c0e301a213acaf955f7abee0d141a788e0abef23a41ad8938abe701a403395f3238240ec0b59214abe701a403395f32beb3f3c0b68ff6abe705fc0b8918eabe3098c94b55ef902e2122af6c70d10964d7aaf5c0e301a213aa9a2c4f12bd64d1499955eb826e53faaf4d2f92bcf00749c355e585a222c23a7c74f0499578e37b86fb04355786093811d0391577e2a8815cabbb0f0c2168414abb707fcaecc2dd0499575e2928146a83f1364a0f8832abab013499155d3803e0094015803125ba14a2ae8c4c90845573e17482b3061d573624695cb87a211a2ae4c11103720652ae3c5b90fd957169b39386ab8716a40cb55c187be1bf2adfc11d003a05029d9c1c50295411639a93b32089179e22c85e6ab7b0d841ab8b66ab770ffc02a864eab73072cadbc1cf02361fb2adac4c50d320f7c23555af8b2e55ba4c8d2e50e0f221c42a46df91021f7236dc7070e121c2c36f86db0e861d043a295af11161fe46cb8d8328d2177c1c889911a8a0e846c68d3529fa06341bd49919a8a51a49e982f307220e941d08da31322263469a86cb0d8a0de41bd80eb1b4e09ec0c6819118562b5cad9c0ad039556be6cb8d8328d24f4c2ef86b905e656bc6a283a51b4626444c686cb0d8a03ac6d386890896359cad8c4e30c1d56be9e986b91b46363436294931b4e111434455ad8fce22b43904b05ab5a04c409b8b04ab5b2b140998cf0ab571c6439b55a987d6146c41e884110e21f9c31e86e3064d) (ReplayFast.packedGroup 6 0x10b47b14045929a11cc07080d100da01a4033805d004625cc82b8fd11ff2402c82781d5008a1cb445f86b50d5a125482e830f05263e5c256902f122603bc46888b292e701b4034806712e63f2c0b78ff292e701a4033842d1f9205bc7f8496f84b657924a6c0170046582ca55872c927b3ef492f900a922701ac03382d1059e403a480c57728f5234614f82a31ffd22f63628738914f50ecb15867a8aef009400b87030e02101a198c0e301a21cb4125c49109cd037e063811500ce0cc406f8609207e3fec0338f6b0e4e15dc12590308aef01a40338fd303aa03ec07180d109ce019c7b5857720a21cb4239806700d64074168806d20b2038402e8023117e1ad4356849520be0a4c7cc84ad204e010419bc29f1165037e198811500ce0cdc06f9063085615dc82840df822a0cc419b80df0856019c45e88a70aee40d245ec06b00ce15dc80a48a7917a14ec0688067002e229c39386830d621acc32480bd200a00fc7c848bd80d2019c29d88a71f923fc40ea80fd0e4e129c033805d117a408c04782d710361dac468868301c603440338025002e1ac43598649017a11ac8028f9120960a8423b80a6917b038401188bd052623463558682917b1acc34148a78a4626aa29dc021002e1cb4381814681bf0cc40338f670e5a0cc4033903b0e4e14e406385d901bd0fa682d84791f29037e1988067022a031c45c8523209a165c7fb80691f9e038c012846920b6037c29d806701c60094234905b012201a47e781d500d64064068805d002e0f9c1f484791f2a0714a8380bd1fc240b416086b302260b4407d9009148a07fc49e453b9402055c4b740df81c2037c0688067002e529405d8fe11f2a06dc23c88d0866f0cdc45e833100ce01b481b872700d23f2c2b689010e121c8445388430a7613d40ab89769203055c4c943378662019c03690370e4e031c08a8021002e0cdc51e8597028d0cde198806700da40dc39380c720b201ac80b80691f9615b4480833706661c8482188a90fbe177c4a6836d27560e844ce49018bbe25ca45ec33100ce01b406385d920b10cc606388bd066122fe07180d1090e139a45ec42f087201b403486570c12475c0b592288caf01b403491d302d64892198c1150662031a2bbc5231171152e27385398d621a0a198c025002e0cc42918535880e100c1e5c70128010cc60368069066210cc8c691c886630cc41e4d1cd02d6487a198c60923a205ac911411784be493a063c0c70482298c3a08a5c822b045403680671f5a01a487c816b2255045608a80c7022e57ac2178f75086645b4012801700460cc489e864b046e4b84202433180d6452c12f8900822f045421a8433022d081607180d109cd045e03481172262440208bc069022e5814896411780d2182487f816b225d04560338115022e09042cd8fb3085a08147d54117822a019c7da80c700ce045c2168fab040a1654531420580ce3d644b39622822f14bc0338f591f66150c2a5811712ce18247d8962311c1045e0338a632bd63ec42538205066250c445f811714ad0cc603380fd1f3d081603480671f3607547cf411780ce3e9c1e5806b1f4601a47cd8f5900ba0cc41e48fb7062a55fa08ac0671f6a0454120961b0b463eca08ac06700d63e8c0348f9b1f4e038c02e8f9f03aa05bc7d986091f622384253842b01fa1c9c08a84130a6a14e408b83cb040a022c048808d1f063ebc7ce85bb2b990f2e033806b1f46038406882db05a23ea49e08fa4840b07543be93770409045e0338fb31f4e1c9c0358fa303fe081c08b8fa110d6229c325863b0e4229aa102c157049d045e10382050ea90456033806b1f4601a47cd805d117a28f419883cb05b60ccc9cb8783101a004408a81170836195c32988668797019c2bb8fb687934e5c406841b00220f2c1e48783066e219a198c65505ba4e5c406841b00220f2c1e48783066e0cc4433c7210eaa229a2bbc7351f51031e03385f7130215dc06395eb1f61031e2fb85771302031c033806d0bee57ac82a478b8fc61efc13840c7818e15dc4c080e301a2019c00b802309d63d9c80493190471031e2bb8981018e164430388670f16062a47bc6f70de2159a063c0e301a215dc27580c69173008400b8146818f260403380c70b224182063c0671302418c7b3824127ae41341e180451172031c816824b8e5a038406886830d660c3a063c06900ce3f3c0ea806b203207fc12d80fb018e092a45cc067011602347ca8fe103ea071445c424b85a201743be93772c26092a063c06b00ce406416880691f9e075406f805d0042031c25a8411095a4194126905b0f621ed43a887fb02263f842dd87ed06ea41122bbc981048201a447b857727ae244c2178a252bd605ac8e64a2584824f5c07180d109d6487a489c0e301a201b448984eb2449244e07180d100da01a4275816b23a515de3a18577086a10bc47b89810482038c068806b004613ac94092c90b1e496412f89128b1f192ca574577848257f42c785830aee28945298a3cabfb260407180d100da13ac966543b8e3a58629f8c7df065523de4c080e301a201b447b84eb22e523de4c08025002e008c2178f752bd645b49f88405287623dc89e543b80d6452c12f943aa7e301ac8a582410c9644f412f93f09eeb009400b87030e02101c7ba55f9a37605ac90855f3a562539621792a8a877)))) (q (q (ReplayFast.packedGroup 6 0xaac3e687cb0fc221a49a488810c7218fca6186e10dc60fac2d983290e821d1c09689170d5a29fc5108a4b29ee296a48bca0313fe2814a7b8a10912b0e844cd440b912a257c48b89430122022c35986af0d6a255c4ad894707ce102ca614f678a4a1bcc3944917922e0bf44714f6590d218e236bc6d708fd22564af88e3112a256c35786ab0d5a3dac48b8957128e1f3411388691eea18fa44acf6711161f4c44a8f65118122567b38883112a022c04786bb0db20aa448b86b5128e134c4a14f659ece22144348f65122e1acc35a8957128e186431b8f7587ce250a7b2c74112c6238c045808f054e089c7b24f678e823d9c4b14f6b8116023c35786ab122e255c11382a69ed30e8439c4f67812255b4a6188c11ecb19e44ab4f6385c6095a7b0c22704e254047afc86d0f793d76016801b04713d6e08c801b005e53842034f5984120952557c3db28ed29ae234944494c754a4351474f898a0bb434e86ce8007000c3a74a578e36140c2f4856094a717a4a7e4a4580aa052232bc6572ad247c251ec3ed07d62e82094c1292b8d28b60249300944b192c1058236943f13f42e04a018dfa0f4c4d5c62d006526761e7943693270f1423a844e92e7199cae8494d84224cb2071d23504c6038a468c121112d1696356862f08be1a822bbc5770b4a2a9c1148aae8b4b08941138ac48aef2a1c54e822b15110cde02980b8866310dc23d804101e6129c1e183312bba202c406880310660fc42c384d8866310dc23d804101e615d42bd83f1143e1362125c0852646035c00f8420818f1954aec401780d2092c19b80c7002e0cc421a853b82ea46421e4c5c90c190cc603480671eb63f44218842d1f9e0cc47e4432d82f23eea125c337018e005c1e4832d085e14ec034872d049605d48c5453b80d215dc7bb432d879201a40338337065a031c7ad853b0e59152e2d48fcc8a77092c29d43c9866e0cb406383c90e4e25dc0638337129a0f2603488d1085e10cc8e64337802e05944b98337002e0cb403381630e4e16942a586091ff63d741e4454b802e25cc0b1854a8b4b1c9c2d1812d0e4e169427d852a930313cc289496f83fe25ba4bbc6470d0525ce19b832d0aee1cb43239432929b15dc39649018b4e17d2470c5bb03551dbe04580912189195e0dd81b521550cde00b8165002e05a4033801702c63fe2196c017025a0cb2102c59d0d05031e00b8205025a45a40634205802e05d406340e384be490a068c1bb01de0292063c01700ce01b40348fcb02c63fca022c6f70a55005e071801701a213ac102833700da019c0229037206a10ac81d4045866e081432b80c70e4e01142e4806d00d2005c2d185a50a3e1c6c2b5454b80da019c02ecff11fee10ac7f94017840a031c022805d0e4e005c1e4c72d0b92152a02ec05d040a019c7f6405d879217dc1028337008a01b403381d911c23d8481b9035096610ac81d876f00ba24047c7405d8ee6038c068806700ba008404580ef00821dfc16d82d709ce40cc8108473014a06cc0db95491fb51dbe033806d206e01a47e2853709661dba480c72d01c6034424a84e691c3031c02285c911c21c9c2a548e1840a005c39648d180d2019c7e488bf88563f3a32bc06711c23ec200bc0670042005c38181471eb1152e2a5860e8a7701a40338f5b1f9210ac7e787270a750f261028337018e01b40358067202e404c80a842b20321c9c033806b1ebe14ea102c06d00d601a410283c9234605ac902453b8a961cb21e4c2050792195c03680690a7605ac87c465780da3de439643c98cae0f2401d8439040a0cdc02280e301c20344036806900ba008caf991bd117e078427392af242611cc35a86ad092a12bc07a829321b24a2c16b88b3053e0c3c94b4657818e0f2421c82050e4e195c2a5c0e301a2152a29cc2a3014d0f2619b820500da2402102c33700d210bcafc842f066e01a410290f702d644a2102c0c7040a1c9c29c853a840b0814219842f066e01a41e44337818e0cdc393836e917305ac83747578eae13723b7c8630ba114c642087e706550cde19688b9018e148c892806921ea019c0b58fa6822b3e9c8af843322c1037e36d8720818f01142e4860d2bd61724a9380c701be586c2e4952700d2019c7fc90611fa217fc29b8a2c81bf01a421984352c1d031eaf585c92a4e01b4063961b2c5e4b32063c5c92a4e01b403480671fe6415caa98fcb0a6228b2022c0c701be011446881150c2610bc21a876f01c60384068891309cd045602288d1022a037c19b48a7840622c23ebc22b0656163e4ba863e866f10bc21a876f066e163a3b7c5771efd0cde21a842f01c60384068806b00d20174011872d0496473c93b929f117e03dc168922109ce4b1c0ea84730d6a1ab424a84ad0526438419b92928b1f10d4217843300d601a402e8025002e008c9408f812592477c951872d0b1e03dc13186471356496420288a7007211cc35a849721ca0a8c3eb876e91a3031c06f88d10c25248e16b939491a3011406f806900da2344b16424b81c6034412548d1808a10ec03688d11203240490d4913a5c20c3a480c06d00d205ac8e44337806e0cda468c0d101c62404273404581be031c02286128faf05544914045808a08123d6c7ad0fad011606f890111a201123b7c2d103fe0a8c45980a708221dbc3d9824c91a301b40338f691eca) (ReplayFast.packedGroup 6 0xc241654f6ba9924d6c9d34e379dfa1d2470a4c8d996e29f63a48cf68cb3104c32c4a7790f622143474a6787d64caa52fca5f0e921d2c68d4a5f997a1d1c6624a5b884219da52aca550e961d247a34a559c6e1d1c7224a4d882645d2525c34112d9291e1a3896c944708c43274a21965a04e47804a1b8fc20c9250bc87b1109283666187491a4d282e3f892da940f0d1c6a14a05a2c244942ff9164940714c428d49ff8e7a1cec38c874e93f71d1c3a58cc493db0dbc1dc49e38e261cea4e4c7471df9269e89791790bfe45f24c9c0f9283d263e02c9494929b076c9c0494383b64df245ac0f1116924be3588c8c860b03fc18248ab8952553a1cdc2d9073514e607c88aa807f00fc29c492584ca57ea48bc1dd2b850d961b295bc91b712d4aac48c181e650f2451c4f12b250a0616c8280914303f4451489d81f6228244cc4b111392256256889890ab084c12a482d894a264a413c1e711c1034601e80d090470484a4b476f8d5629da094c1e702511b5e2cc962a8d2f079ca4e46058d364cda300c2e925cd102e34b848f057224944e480bc837f06fc36b86ab14d2102c44a808b0122023c357892f04560aac41387d0837f1b5c205808d0122022c047882314fa21540df90cd214e20b44a6892f0ede245c3fa8927134e0e1486f873b0e36263ca898333212d06fe42a840b0dae208c44a84730116023c4a1892f122e1e7c3fa8927134e06fc46d88c112be4c7c236846f219612e41e890cf219210ac4fa41bf811a022c0df81c1027204b451189df0972183c52f86010c0a439a4efc46d08d613f41e8852a91830234045894d139e03a426284c105260a54018821908de068c2e0909f215a429437988c0939f11b4235803107ba296414b49c9803a007c14980e908d526f639b873d0de60e142e0499b8caa000a42ac40b0dae208c53e899b105a215408281030c1e24bc52f89170fea249c3a589a72c0626f242aca7d105a2254239808d0122559c05f80bd009e24bc48b87f510aa249c4d389ad149a16cca5d84ef0a56288a4d6c1a30b85266e20586d7104629f444a8473011a023c4d680d708da11ac00f882d124a266c06049ad912a11cc046808f128602fc05e801d003e11bc23580e90526266e4af892f134e245c18c87f506f9257e0d185c10df60e324a1ca7d105b20b444a4927811a023ca64492581aa035c149803108d5208e36b8a7d08161b5c411491d89960bb407548c18caa19dc4604823912a17244168473011a024449786b7122e21542d888231499245e045808f0f9e0aac112890e90470244047891d150a245c41188810d1e186c33c88c09243131c2a494b2922f0244045847f122e13444fa491d8e86245e2ec8a5e905b024404586b314d2530c4448827905612041f389f48daf102c490882d0dae023404885c9104e16c4525874712bd209e36b88950122022c42a8829298211fc48e84cf104e184a47ac385077520b649085c9011a024441685b110aa20a448b482d8d561abc490840b0dae022c0478917105a1f4c3a3891d0bb223d44958924922f102c44a86ab0116024424086d72982247423f84cf09a6249c3098943122e1d0451349278122022c44a847f099e1b5ca60891d124e184a4afc5d91239209e36b8895124e209c510494387da250a490c40b0dae24843a3891c92b71bd41c3492188162484306492b84560aaa490c6d7112a249c490892b12861aac413c9ed0ada02440458826928715b4048808b13c6209e26983e5104e11fa495c56d112a024404583ed0902209e413883b11f5248644a80910116023c51086af0d56248450d822b05561f44415847f1253133c30749278dae2254048808b0b3a249c35589290d5e250c26983e708fe209c434892a92871d044fd492b8c7e08ac4ad49298e8229b2493c74114fd247644a80910116023c52d86af0d56249c52a822b05561f343e587d10fc24d24415848107c60f9c1f68a1712521494295891d025a29941af832a9253023404884ef09fa16cc520491f8346287a47ac92b14a91b5e44a86d7011a0244045808f11ea530c346956d0d1e1ae446086e12b56247c3a386d114aa11fc2ec8823148e4d242d9491f8d6619e44ad490384124e1a47ac8950122022c444882b08fe134c3a086d711ea27ec048808b111220ac23f84d3099e1204a60888510d224743098a550c32251c481491d93be245e2ce89e307da273a47ac6b312391b5e048808b011e23d4346888b11121f4c41586d7055123d6045808f11ea1b4c15448f58122022c3e8882b0da211fa44ac08d0122022c04789170d561acc3588a0b141a247c47a868d2ada1a3c35c88c10dc61c6439c86d305521f2c3f7837d0e9222544d648f58116023c44587d305520bf447a4917922e022c0478a070d6a1ab44948a6914ce250c15482fd1211250e0468091011e1f2c9a488810d1a55b434787470d7223043708a552b5616cc495c5d9148d245e045808f122e24ac50686ad14fa24bca61822b29aa222a495c6b51419245e48b892b0d5e250a48bc9170116023c11582ab0f962204a6189c90d5a27b2495c91f0d5a24aa4adc7411269255e09b9596928f08a431c4917922e251c35786ad123d251e48b892b12871ad450594c30c3222144348639045223d2495c92b2986186444288690c7208a446f4917811a0244045808f0456)) (q (ReplayFast.packedGroup 6 0xc7418f803292ff0254a4143e192fe0f8427e88ed123e068c2f685ef0bd214ac2e2944b079611ac90280312c161bd4b2a8e3b0cf213943a587471a8a37ec7128e071c82104c268815723a52dae1a2835b16d50f861f0963723bb38ec8c6c3a113d90f868ee91e10e260904af696432b1614ac09f813d01ba130c2639311231a0f82af6d1e123ba1c4c2e4897f09de593c1d086792cae15b43a5874714aa35146fd8e252bda39028f0d1dd1c760e848f0963187160e2404b86f52ca947860cd85f527c20eea8eec97f2ca61494295813d0796477438985992c9247828eed1dd1c76488e9119648a3bb477438d9630a3bb594c295813d0336056c1e5897f1c761d0c3a389ff1e723d5c7688dab1e4a172c0ab844b23b94a2e9458d46aca725fc379850109f659241e591e182be13943a587471c5e35146fd8e251c0e055c2e584d123c158c6b248e3aa2d345a424f5571893e0414275497f92fe13f4476891f034617b42f4852b0b8a04b422283cb08d600c4b0583150dea595450b83250fc61f7452a88870fd2594cb2d8e3b0722598433c87492ada38d24bfc97f067e285c949c3a1077146fe1708292942f4a4cb2d497faae2285c8df85250a5604b41e585c92c620e84b2f8f2d1e923d2c6cc8ec508960c5c19287e30fba221c9a4956d0b5a3d14370871912fe1a22b18ca17237e1494295812d027a4f141e58a551c76596c2cc8317064a1f743f4965d2c624d4ab2ec4e5072207b4b3085f509865972b2fd3530b3258c6265958b8bea561c981c1e72c6146fe50b84ff0a0213ec1e5964f08de07b41d085f502ba12f48df8a54942f55c4b2f85250a5604b409e83cb142e596c949958a942f0e84b2489e312b61cf4382871926063cb47a48d991d8a09dc35c8a171e89562e52a8e3b2cb6278c9e08599062e0e440af84e5064a1f743f496612b165972b30d3571e21597e37984ff0a0213ecb248a55079611bc0af84e5237f596cb2e8e39068246fab2ec7491c5238146f98e1d0896134c0ab91d8a37f140427d815f1d863cac788844b02ae0da48df565b9b2e1d246a0529386824a4ab2cc3451b29595e1b48728aae31c7c71d95710742595c0d1932526820e2c37a9650acaf1c7c71d87410db63d1c1e58ec32cae17241d08f2b0896593c295812d06be365c18b83250fc61f7444393490b5a16c4370818d0d1e09dc1c5564f89f6593ab2bc3a1123e59244ad873d1e561c6c38c8d9704ee1ae47888f43142f0c5c97284f50c36285ab2ac3a12ca74d041c5965185da1ce2b27c6fb0de60e240f3964d8bea132c39c564b81d217d2302c3870c0a1bf2b24c3a10e75591e1fd964587a211aab21c701063a189c37e564189aa1344741563f89a231628c6c6f70c4e18948c6852aac7b0894191563b831a4b7ab1cc4ef0a4958de27d85990a4958d62648420ac6303940f69340ac5f00cc18e8a00ac5b1f7c422484790a6211c999506589f64192a94c84710a527fe4ff9528948f04c452355ed8c360c5caf6562b81424cfa98cc22b263141962cc9064ac47320471893811b1d586e3718328ac3300bc00f8140ac2701e40c5560f87fa1282b05c38d07120bac14956058e1656b419155fd82ae08ac8cc4b3f84562cfaafdc6f9070d4cfe18b8131068a4cfc0e055f389fa1494a7783d12bd7015c20255e5825a25b2aecc71d0df957364bc832aab8f03ec4b755c380b2015429555c1845608945e649bd845626f4aba55bd89e6268e1f595a7134621caac9c4f11e11562e262846c966b08ac1148b34aad30fb41f58e56aacf04dc28a555986860c8aaa9c059080d53ae1f694eaaa9f0fb49bed37d107a144aaa4c01f25f1273e0168292937b25d49ca495f92be273c26289bcaa5f056c2b554bd84ee52f2a94c3a112b553562c595a8a957562c28d54a592de41ca94fd29f10e552761f695a4a92f0fb431b41a5834a0ea49fd85c0a92b1f8ca1ec8712a0150ee18b870f0ea9273600b89cca8630c5c191541f8b7a1bf2973c0af25cd4f5eac58956a7831c4c39b5395862e0d0419153018c324c029c0c317068208ac191537d90e256929a5d5992b494cde1ee95c0a65b0d0c501531984522d02980c8710c714b9e0a381cca5b71bcc2e052af92ea0ca2503c359140d4a8e08280baa53f20fc28d529386862e62945c343173d497e35c83910e7948d60c694fca45308a4a8052238dea4c9290fc4b908d5486e1f69328a40b0f5c260846a92b7256c39d51f1a6aa53fa8ebc71b0df9474638a8676a067035406b90329a634eac19283171a61463609e8032a2d311c425c84a0a2cf07d45714a0987fa28228b2c11b028144c69a6837ca1cf1d2c5c850e5a1ca1d1c3a08ef0a1cb3bbc3a18f00a1bf039c0ad4e3b9c761d243a2874b1e9538ee71d87430e8238e271dce490e8e38ea86ccd290e8a330a867c02f003e051a866c01f0471432eac48512a19300b43f650c5825a0c92856c19b039542ae1ef8470a14f1c742b050a58b36419638b8560a0c74d6ca1f505b907e21ca828c4c505da40ca822c7190ced410e176873ca0670a640188470a0631bdc3788560a05b22a43ef8839064a408e372851493ff0e844ff500faa5e14527fdc7271fd93f8630c89469f53459c36a91609f33055c4274f9580660c7c7c0c5070df93dfe27994bb2696144a7bcc7e110a53dde374872c9eeb) (q (ReplayFast.packedGroup 6 0x186438981a312c238940e4856f0e2213c40969597106e210c3aa9333062a1724b3a900eac5b0c94b16853cadfb1bfc1f096a2adf701e413a56f9819a217c2e64edd9a12361473d8edd04560d14a6ac13729a95bde6778cd12deb13ccb7956c98dfe1c5c27d85992c6e1b5cac38a090a4e0fd4b648e41104615942b385f1115d26f67078cef137a35bab79c3eb0b164df2b78d3012b2d4c460169310addf365c7958d1b1e225066115831709ea1c44a0c9394addb18646a08e291c3a32f427a87112dd708ac18b96e98eaa21acaba56e793c65adc2fa56e58e225b8e18b9418adc302d40e756df87d6227a28bc1570a2d5b7618b834514b92cfe1148b3eadb70c5c388887aadb306340e450658e2e13ec2cc96370a4e015c202813d079e4194a338566adaf1664a7056d590964cca980d3011079557e18a8388a01f07241c6955f025a09dc277900f2da55b2638b86ff09f658dc36b813f2d92557a5b5c35716d55b4e30c868aada308ac15596d12ae9557eaaf960aada31f4c43a56cf88ba3902b66c6ff0e2613ecb1b8a0907ea58bc33f56cb94125b261fa8e40ad8f0c5c1a296c5845651b27afcf5f04e95b0e1a78c9aacfb0facb3e56c19c7a37ecade8e2ead7f0bb49a956bd8fbe1e22b5dc61b0e1e1aecb5cc2490cb55ade9a984cb13c54b9eb5a891f2c160e341c4801d004600b41759561075203ac27e92e6ad6b17b422c85c2ad6700740168146aa5354a429e56b1898617d2b57d4bb2d5b1c1c34456ab8a325aa682d95a4ad4f0c5c1a2958ead4b1bfcb51c6b70e5959f6b3e9646ab0b068cac256a1889611f2b4ec345297b08aca184a038b060fac09b834514054ede439881908853dfe22583ed13023dfc41e818d110e52f41c64e078e26595a501c22b1405211e27a88469293582c1c6802d1291211e2e58847276d25461ed8428929300c42869560927326042a1d05b0c7d0f864a4854307960f8438989391dda3a9c6b78e072c6259240c681a319de172476e8317089616c442983450fc22542703c54312720f8470787491ddd24e638985430796381cb1883a12c9206340d193530b92132c49c8ce11d72357c7bcc137068a0c5c27985af1ef20c9249cd3532d3a13cc2d78853107619e436782e7076e0cfc49c83e50b162602b4ecd851a1239ec1a2858b2d3924e67458c51175235446689643044a0c5c49c569f862e13ccac6569d9b0a342473d9695862e04dc1f294aaa59f134c23e4e078a86381c95e83cb259e5a5493e569b9c3a1d247885695acb6297c18b83e50e26595c50b856d130221043f38a5d826e0c924d9ca5d0e9226cab48c1c903965a360278146a59f3b0c3a48e04a57b38a43a48f2a9c0f0f840d18a531c0d49f66f987491d19381e389859f2cad150e4a4874707960f8438087131c0e5a34b1883a12c92068c0cf819b26a6599c981815b09ca39a47728ea91dfa35d4268844b0b224af48ec92cf0666150c93e82f12b895a36703874b0e8e0f8470b5663826e52aa703d66312921c4c3a383cb1c0e58c41d093032c92066c9a985f10b0e19e4367968d05ce0e1c1db8315067e5a44693958f1e695a463a396912d2a563c75d56958e8e563c63f8e8317d604dc1f282251405381e3a587471c0d598e3a587470796068cb188a531a8a389452f96950b924d12703ce451c0e38bcb318dfaad3316442bd8e5cad2f162c2ba8e6ead2b068c4af85c2ad27162c66856919a22339cb318cd8ad1f1ae42e493c0ad1b03a4176949b0bea1cf2b45c12502bd5a2626b968780f24182b42c7190e715a0e1c89352ad030c0461b52d9aa524b62b3fd3490b5d58fe26a963eacfb214c41d8980aab30c5c1129558acf71724b3cc39113c559de27a85cb266559d635c93c0ace7005c4f553d7826e4f5a4a4c949034638ecb18c3a12c6159c6261846aacdf0f949954949929259bcb30d6611a3959be4a4965d8e865972911c6b90e6d25264a492232cd33cb43a38f38a4471d0c3a08f2a92930f841e5966912921d1c71d8f5721ca3b44279844b24463bc6429883b143704dc465494987c23bc476289491e92366422583171c76488c4298345026e286a49cc93910a559a63a187411e8e0f2cb3484f31c763b0c225922310a61f846cb8c89062e0d1c191822517e959b638d9648a44716b491185b2acd70894603566987c243924a8c9510645598e279844b0b060f94268851308fa20a441e564789e616bab21c4f325bd4a2e00e8031080525862f4953e86c70d4c5a683631931254e17e82a492a32f2c1128c6692933cb42798ef09283005c4a049459c820e1a070c0e12905247e04a80292c1523b61af835725150f8647683fb2cc613941fc891f08de0ffc1f0964709f6166436b87172c86520c4a9896112ba25244a289512caa164422592ceac8f598c476891f2cd1254e4aa89532905247e27e891f034617142619646acab135426b8cc891db598c38983e12cd623b40d19654acd7598cb1b966987c2297c981c713074259249a984cb0bea0364981566788da599626184c527815956b2a8a5eacc70f84b2fd65f0e8659863a38d2aacbf3474b2ec7411a35488e0c69222aca7186c35d868a81c30384149564f87120e2c04b8e40a447172491155ed812a025c1c5558b82ae476a1f0c3e1230f1c048c354839c8200cc988c19f2c15478606b85f49c83) (ReplayFast.packedGroup 6 0x5a946b48f7f1d6d35a686c8a83004a5a941f08d691eff0e84a344d6987c2432c6b484f31efe268c72d50d9804a2a0cb5283e121964c4477f8eab1dce112c86c84cf1cd60f9c9a5847ca1b33aac77f90cb1dce112c30786130a9217749e2846d080239ac1f392bf243a472c962843302c6412c041916aa1971754a9f50aba7621372541ca830049426664b822b1a5526fe4df8980a01f30f4ade8c369d6f54d47234d699902344c6c78e8504564c0c18b83eb13792a0e1f085df28d233044b4891f20860e843079659138327043a48a829983166c3064a7b936636a2399c7110e6528de51b85ae936713c43888157136614f40c68845039220e484c49b9903a20c2399c6192dd5145e27a89b2804b25a44af83e12622247c012963107420eec1c382e10526007401180310a1a4df428b954b0adf051c0e74517831a596430785c90bc603ac23880af2cb6073c1f1812d0a2e5a6c2d788531076260476d89b31aed145e7738f090a2e363a012c0250dd21cb435b87190e261c144af889b2d361ccc2b78e470c32311c6a38e430456403a399c71312be226c3998749198d1cce39989698752066c1c447338e261c647aa8a83192e5a6c48f83e10e6606344b485c90b5e214c60488692aed25a6821863c8e671c4c54183e1123e0e241d387330c7b59643074025804a5a9431e969b137229ec4b48c951c8e3b3c6d483ed21964e024b4c6191efe38246318eb712d235a253dcedb18da3bfc70c861912d235da4dcc0252d4a18f44dc892c94770fac72d49b999d23dfc86c463d92be3cdc7738c811e123af430c84f107da144c41e88710c7a089c5f649b587d644124d8c3e7220924660ab889f8e4e46ea012c02512325a6c4a4889f0adf1d242b7498d8c3225a22b7cf57192e3c942b78dab0c325b924b4c7112dc64e0244fc9192d36252470c8e471c4e18646a38711062e227c1f58dfc9293331c49fc7491a5524b670c87491e0124664af889baa6638c2316cd8f2dca588a012c95f07c24c4448f86ff12920094b3e86fd074e5abc44d893f0c5a24643a4892d147629ec4da898c923324644dc8969136a26c2316c19b0dfe257c48f83e12cfe18b4319801d080e59d249fc4f3127e1d2469389a319b124fe49f8cc5198613cc37f86fd0c2a0f84b3e83a7033606344af891f2cfe18b48558cc091375abc37f8c8d1136506663587491871226e1f0891f2622257c4a480250dfa1854115889b135f1d246ba94191db1226e1f0891f2622257c4a480250dfa1854b3e83a7033626bc69d8e0b2cfe1c4418b84f50c5a226ca1e8e12ad5f257ca4196af1c5a5b041158c3d0e9231fa716ce2d0e923cd2b60d6c10e923c1c82d8d8cad8334fc82d8e1aad5f257cb5796b58e923442b57c95f1975520e70687491dc94df637f87132cf9410e1d39043070d42ae35d937d2d5e0f8c222965a8c5b0f840cd96590c5a520c05a860f0bc642ac0e780572cb55a6e27984f51db559fe1e983df2cb559f63028738aceb596cb328470804b066c379850d004a0f4c1ee965b2ca30e9cb288386acb7596424d80af0c1e178c075565989c61384075495f87c2247c0d185d90712582c0d289ad074e008c4af93352d6a03aab23c6fb2d951c1e38392deaa7b1d1c7a849bd937a0c8a957c22b255e54f2b1cc36f076d56361ad8bf693571c7437e862b8c5626aa433c70b10cd54a61f19638a8bf00c411b52238b92488a981ce3106aa2fb21b2c8ed06ca331a93ec2fd04e9403e18b93792a013de6252937e8adf34ac9c08daa87c315bc1f086829c1f20043b544cd8d9613326cec5f10e6d219e18b834710cd295618b83472c51280e19f962893671c444d9456f87c215bc52a8e0f0ade29541f08717140658c4b248961031a17246ce8d911dd234547bc8f269b3b1d1c77a8d9d1a3e5a9c7974a038ade0f848078a029dbb562428c4a038ade295438b8a0324fa321c7768d191b2a5964b18964912c208ac76e84f3062e0c8c0c685c9257b59fc3ee527d8ade280c52a861912c249f438b96312c9206342e496f7257a13cc2d7885310d23d9411595a718a14af663396c71add49f676e8c7c9367055c4d94a038ade0f84501900f94aa383e2cc86d729c258c409e80952d9a5a9261fc3ed07d63962501c56f2c62295438b96490b9206344b08747187e280c7078ef12c8d383e77e8c6b2d8e35d2501cee51b1a31fc5018e82987f33dc6888cd90b0e59f2530c317068a4f5a52ac56f2c62068c981456f87c215bc52a8e330e923cf252fc1370b16563252ac3e10ade1d1c3a58e3c8adf15bcb7e49bd92ea54f24ddc22b272a1f8c43889dc936b08ac82d49b3aa5216ba2b7c56f14aa596c52f89b50e92322411593950fc621c4a9e89b32d923bbc1f5927c9367297c2b789b50e9232241158a610dfe596c52a86190e2626ccb4d96ef20b6403c77749b58ade295461f89b512c25b244de89bb257926d652f856f187e08ac4da86ff2cb61c4c4d98a551c3a416c707900f2dd94b9e3898729067e517a82dc3170c3213c438896e8937f416ca9e49bb89e65bcc6f9456f8dfe0f8439686b70ade1d2c3a386ff137629544df87130c323514b648a5f1c4a0c5c388900f1c5e172c27a96d4a01f068c27e92e70b8a2824b6747618ec221aa2b7c7470e96385c2c3856f14aa0f84b60456f8e8e1d2c37f8d4514aa))))) (q (q (q (ReplayFast.packedGroup 6 0x20e4428860f0b9217646c589810b5a0f8c1f283eb088a3594a158d9aad97179430756c9a6c64cf49d556518e720bb4b28838b024e06aab63c5d90e795b063a48da6ad5f5abc6d456b588b216fab57c7411b4d4d5627981330a2a4d549b156a587725a6e1d283a301d55a661d193510e7159fe2ec860eacfb12fc39b4f75815a3dd2b3ac05300ae071ab39c6a30c0219dab2dc0930132127ab2bc09501321712b23d4f528ee1262b14c17502c63f0ab11c4f30a31583627e85010fd958160e781cb0236547aafec057028d56f65ad844b16a956a613d82a4ab271754a7e554b8f0a3fb4b068fa6aa7f1b7c345553b86e648faa9ac3fb094151fe2ea860ca5130fe4941c4ff0a553e0638e8f80a1ab025404b838ca18f4a0c91d82a3218d43268648290a1a30264a3f50c1a1824a2486a82a124914306860829d05464342860d0c1053e48f21b2c1a106c954ce1708294a96f09ec1bc48c180822302a58c34f06b632b2a41c1e50fd94a8601694b6a4ff49fc82e8263254151fe1e88032a8a714ec8978fb3287b05ac87f541997960924775453ba81e14ec7e8540f82c605947fc53ed87ba11a29c0c1e902b94df61778252a697131c211531183320722981d6710b894b46b4d95931dcd4b160ce85c09ecf14dc73749259ece400c4929232a57f089413752bb844a4e9a95ac1250df94abe02993eca523039c21151bb8aa6151c37e4f67a3763d9a478c01711e148761788252a39306842e251bb84d2096c809516baa3e071a86cd2dd006604f4293505b816e1272821c4d325a1403e2c396989ecf497449290289e132dac5a6834b16a1391608e811f0df938de18c83171a5d38b609185669c171c9c95449438406250a6b4c0eb015a56e21b2c50b0b810d8e1b183649983339c2688cd8991b135cb208e4e98df160c9644c438e3e38ea1b1c35f06c5308e380872c94f71c044e04a55873a514a4e0c6af0e5926fe0568309058d24de52c89ad004b14242354023804a008c2b683e10c26138c1d083bb231a516c9a948ed9886162c2ba8e7888af1274a5884572615008e012802307c223b4ad785810b2a1d146f748ed8ada0f8447685df28d2549c1d483a714aa24ce01389be91db1d043a28dfb1c4a15c470b4733890e1cb2011c0250ada0f844768733126624dc4e080232c8e1bec29249c18ada55bc61148ed804a1ccc2b68c6f07c2323427184e1138229ec47685df28d225a4821953a94f715b46378a7a991b0f842b6947f14f531be01186fb062a149c29289c1025a0f8cb238a81255e2592399c0250ada381a011c7330045310e76d857f1cd5308e636857518f529ee49685751e4a1d247134a5d862e08ac506c58f064503868e68fc908664722012c0250e06038439686b7141a0f84381872d0c26124429286fb0742008a506c3e10b3a4632504c56728ce1582070c0e113f31c7c341491f8e82349a48dc1a30b890a36648822b1a49081611582291695038610283e1004a1c0c39686b71236008c37d89f90a49008e1f0891f12d20e1c011828d05da1ce4379852514120fd407040238046295248dc3e1004a1c0c39686b7040a56bc1d487330df60c7418f83810a4a282411d815d2a8e1244305873512360db41b29291141a4aec34392b492371bd4b2b473387520e9c1f087030e5a247c52a95af0c2612444e085251ece13bc19f8941002e59cc4b589d50e66246a52ad6590c2528ee1e78424941b32546948da92bfa3c8a503c6190d1108161f082050049280e22583e7209527e6248861290cf005c4fc4025804a219c4afc71f2319008e011829290cf0094501895f0df600941f08a070e8a1d046a28cc51506219c2798e2e940f24e40124a038e8a330c6218d430456281c18b960490cf1864433498d91521c824afc95f004a26343a286db198a385c7178e45188a08ac279861914aa35124c6c741004924e63a087451c2d18b61f68a3a804b009449c86ef2d460f843168f7f07c218b4476c31f0dea1bec2ef93d328d20e9c1d48383266a26fc0ad856b1382503a316c6f5062a1bec31688ed131a0f845419631074259241dc85c9067e280c7918a7b1e6d280e0c6861914065a6c2d788531076559a501cc811e12363c11584f10e2258a24c6c3e1062a1bec76d8c6d1dfe35dc11586190e222a0c1d08ee707725a6c50148ed99f234a46838cad0c3213c4388875510d6569c66d462d862a1bec1f08a831d6e25244c686190c5a5a6c4768a5d11da1f743aa81370db918b678484f10c59263676d8c6d1dfe35dc70c8ee709ea263249cd42712721ada4dfc019028e25fa49cc3e11272268e2ef8cc09273268c49c49af826e56a249cc3e10df62a0c49c83a1135d24e671b8a0d1c5a24e46498749188524e611589391d3e369c72283eb270256244c049398e9237e41f5893893470f8418f89a32d220e0c4d7c3b907764d4c173830f09c64d3a4d1c9af0c320f8418a86fb1506308c27989a3201e1d2463c8c5918de30aa4d1c9a3045626fc1f58c8d0e9239dc1ab93d6991b37bc82d8d38934713cc30c89a31a0a33646558c6f8e225b7a4d1c749134632d2611c619191a31bc6118c4f09e21c449bc95a6991b323411596c0991b5ad465d49af9ad226ba32cc6bb0cb126bea0c94830c3232344d78e0b1a7613d43994d6987c21bec541c5d914b100961f080251506) (ReplayFast.packedGroup 6 0x2bc23bdc09b039e1c0cba18967133a03bcaea8485075a17dc381877b03a607ec3d2885b1fc63eb48808a1f22ee4bb48b884af0fa94406304818122e943c630489c721e143ee4e394529fc757547f195cf0c1243c421a943ca1e33ecc874c16f1f353f8e4e395ce9f5f16a47d749c792ce18240f585270a0205724c7c21127451f562d485ce8ef72674077808b075a17dc7ce911500be10d488d8609223a076425981fb0f4a206cb92970922164442242c1b3036e06ecb9a90fb1fc6259c4ce9745090a5cec88d843522291216ba297351fc6259cb9981b703761c0c28e8609090a5c240b590e8890b06eca89848503b207548804485aa2626740d981bb090a05ac88084b321f11216a8980ef02d6079402f83ad138e16fc24284b907a259148b2898f21e643b4134877b0faa0b54878869d2205271e0d5872d003600bc24889c6ae8b3f8caea81b3036e06ec3818f9d2e8725dcb9d57418b4e06aa7f1cfe32e6552be02b84050d6e00c4a5782c2ae7f5584997573d81aa139ab9dc60d0d2e149ab99d73b2b9f5ccc306510d8cc61bf2885c2d305b60b6488691092216042cae7872cae771c0cb9a9457897a45941dd51ed880a00bc0a051658e5a1244a2b4fe38a4618340db95d522ca4ee47f1516583da06cc1d0814aa1f743ec2918057036657548b28057036e06cc0a081191fc747b47f15737878e12b420b51ed830205bc7dc4fe39fc605ac8bf50fb8e061cb4b9a97370a4e1824aea896721f65cecb9f8491037606dc0d997252e7a1abcb9c964523d95cfe248801b005e1014359973d8e8239640508c58ae771244b9c815d003600bc4e3573981a6039c2735737abaa06ec0db81b30a3a183434b8f9d0302446a88bc12502b943ee4b381bb036e06ccaea90fb0b3a183429397290d2e5c9287dd735092206ec0db81b31cb6028462d86af1d42591487d860d0a4e53bc34b8e850896445a87dc4910d5e59147508e5b12ce39e428e86091ab6055c2df8e850896445ca8990faac8b12e4b2257358c265cce38189778b3a25dc3965731846a3e82b97c01b2e455cb618d837aae57079c0d4572983d60582b08c1772c21587eb0f96291f495c9e5df80a116895c96874816b1f3958463c296108f8b080414e87c4ae4700bc2025721806200bc19083d2ae3f058c0b690788fab023c167829d0fa95c769b68612900f201c3b94b1d8d5e509a572cb1d03f22b92b8dcad51536092458e42e984220ba49c35481ad82095c0929480ae3301240a3546182c2057c0699460ae2f13041eb8428a97352e420b800d002622c2b8ac4fb0ac9513e218944eae270f44b38559d8d565672b88c4b70d855c3e2ec85c0ae1b04640af570b85e2095ab84c1e902c1581e09b9606ae0f04e44b6423b80b208eab82c8230ad55c0e2f49701898611a2b7fc6fb0dea1592b7ec6ad284d5bde96e8524addf141c2b350d180b24342a51c5e929455bb69a685aeadd72eb45d786bb17615ba61c486ef0716025c39686ad0d6a4d029fac0ff27e95b962ac85552ac11de602f8778ad834d9c12a55dd894e14ccaee56af895a0f1c20a41118222074c0ca4219852a0a4410c86a08a230f0c216851107e1587e0ba816b21e5567631186a2ab0320e440a555f82d6466aa96d3ab2b1253faa6ec3912b01533607b807aa97f08a44de549f8c52362aa15c1a30df60e2293fc6f50de6068ca5f8a58a20b1a74235506982ae04dc87f505186321d526d0d0130caa40da6cdcd8b051657ea6c5c6af29990c1616a83048737076c1cd4d73816e527a6b2c69d20a1350e35894dc807f03c401f4d338d5a5672614c25f2c3d262e184830701d5261ead693aa8fff5abc3ff860f2d82350c3ff8d6520d215b46ab859d1ae6166c6c084f1285621144c589870b9217642f285e326be362c0758da116fa49fc699952d067e19e46cd83bf07d60c244c08c29107a21c4882552dac0232a293fc4f125260e8419f8ca912ae04dcaaf50698ffe184a6d3c3a107760c24b184d658ffe184c6b286cd1b4226242ef8d810bb2362c27a85c90ffe15b42ce8d571ae650ac422935e9acb03a406a898b130e4d4cb4d96c11a851ffe6d387ff2a592626389873705e6278a3ffd6af0e261ffc6b28d57131236042bf84e309c2262c4c3969b0e72278c2f2860901d61b346d0842716fa0214209807920ad26263ff8d651b4e138c270898b130e41a4a3447ffadca1ffca3485df27a60bcc6d386cf0e8236a42cd86670ac6429428388968fff1ffc6d38d812dca11cc2678d5709ce15fc3a080d501a603b408581091b521b3c0b089890b3a35cc1f2966f107a205c221807916f926266d38d570e8236a42bf87190ca211cc4c496e90e7617646c5846d0cd219e46cd8b7d07ce01e4427927f205e406c2218155088e25bc40a886d0c7d5ba639a860c8fff1ffcb575069ad3654b23ffd3d3278217940b086091b025b942398d570afe1ffc3288d811aae139c21384130212489c82b898582d647523ffd3c10c124f4c2f2816108e65b942ec846d1b16262c4c3935328a236044c489851aae139c5be80ed021201e44279069205e41740aa82d5088e1dfc3ff86c2adcb178c25f93c12d5d5b8e38c86cd0e715b7e27a81910b5d529ea53873cadab04e49d556cf80ae100aaafc83710824d243f385af27560c940c6955f1a655b3623a922ca857)) (q (ReplayFast.packedGroup 6 0x5cce32a84b5101a1ecc20b8013018d1ea607f82dd04c610cc3d457258d8211cc342846aadb707a40b0815b0a9a006c8428431086a420c03f8f82aaff19541e184b50835536ea6d93a88ccb1994abf49a1815a073a2a7c54f209e10cc964454f885610bc83042b7856e26822a2c54f0a8a1bf2b5cc5550ab24d9a875c17302fa0604875508ba1160a8414e9090a117422c14f9196ad5b38645748139198d57e62af86fc955357e45548137154d57e609881331825462eafc817f02e2462ab22c4a70c0610c426f5629803e108a0a4c04f0291584602b814889b74ec426d4fbb871a07941c34b07a85e1bf2563cb07026e2b1a547cfbb03f207d45474fbb973207cc54d4b9b824e06a25a8cb51166a2e6a3c2c7852a9658447cf81671f75235e30d88d6ac3f13ecaec55cf8d62573a32bc4f302661452326c6570c99573e1fd965aab930c64ac7555f803200a411c554588965ab42d654af92060b0aa2bc2a1053e44da9a6d34d0b65514601b88b4a3cb13d4a1d50b98126025c85c82c69297252c88350afa15e47940dc911ea80707cc098911ea173024c00c809700521acc11c82c2a1634aeca0195a89f1b06e48584491a17212427c5cf8b28a23e2414e8f8ca8a30a7c1509000a03f036c06c8a2b07553ffe27d85970acd3e2e7c58fff0546407aa1ec78b064d50be018802f064150b627a844b2db62214344404587f601146a1541f88b2175c2df48f591ea0b1aa08c09701325112511c6b307fe288a9f9c10301754de6313822f1a854c7638088eea61317a4a0851eb8e861d046cb51e98e8233128e1c45b0d4145de38086ff0d0545c65ae8d15044e30628b2d319190608945f7511d8906566431f511b8dc60c8a88ac229273921fe3af887ea227262c1dd5111a6f218da887ce1922171d0470b510380260932880ce690e8239aa87dc191199d43c63a38e8e961b2c3409b8acca16f04dc69245118086144285ac319214709ec1be50a18d5e18a4351509f8e1e5ae282fd3af257d196e18b870f04920d0cb1e865b20b321dc3ee50538d8a1a8a81ec65f0cce1bf47168a08a05f08a41a1831728d9409e7ea8676a04b15249864fe587220de27f1c6b9221d3f7e00e942c9fbb013c0604fd9809e00cc09e80c09fab0bbcae24fd387f614927e0c6c527811eb638d85f30e750c0e26584c3295108b6124831b067103de07b82cf040200e414e826906061eb41164fb98bfe07ea7dac05f01ee0b3c0664faf8e3a3e762a395c498674f04a289352981b30cc606822916653e6e27d94e10a4a015c98e476189e618641f6863708961d82653c9670b2e309e02b8524919b13d44664c0ba83e0e324cdc0570281209e357828b07160e1c37c8127104e1a9a15bc99b056e06e48f44afb8236047c2e0499b83760ada4bbc1bb036a427a3d4c4b513351e9e36784cb0e751e0617682988ef712ec2134753ad361cea384c709037206d485b4709a14606ec8f54491892241fa242c48520e51936842911b036e44ba2a5d113036e44a2248d12b036e4452242d109036e448215bd0b5036a428213cc02f02b908ee5ff8b6704562d2a0c1c225044e348209dc74117f903be0778ca7044a309a077c229044e302a01ec3ad0bee1c0c07795d5090a00f429185210276060c396823b09ba09e41da851d27e64e442a5877104d21eac0fd81d51f7e191c33f82ef2b8a1c541b74279807a148c381860d28ae184a11dc64d04760eec15e8234847719340c1861300ae0ed411d86af056e124404d94ae84771934248942d0475060e13c818302de05b481e418384f23f140c18fd08a3b14740c0816b2371147628e8fc289bb13740c0955e8a9703bc9f993730ee203243d581fa8a3b05bc81744dda01605bc7de4279830205fc0b591c2832700ac20241779c8a050209dc03d0a46183408c946682235584148403dabaa1dec0bc803d0c2643ec306403d8ef6575424281630e12259c38181110c122484b94817701de026c1d685f71f9e3f2caa584a7007a075c0e98fc71f720ed404a810d2c5204ec7e6847701a21dcc41a84d909ba005c36a93091fa904eeaa384c30b76572a01ec03d01de07ec3d387930eda029423984771f9a130cae585a70b7657247dc41118a3a1dec0bb80ef2baa121404d81cf007a17dc1d681630e12259c04587030c1e267409d8fd31f96552c0ec8065096607ec3d387a50f261db442d881b014604447dc819304f23f042238fc705be0b4c7ea961f097e4592223c1e5070a523213cc2d9053e3f1c1da961e8327076497685a70b9d04467e9818d022255142a5413b92ce183c4ce851d0ef603bcaea8485007a17dc1d687090116544caa2813b03a607ec3d387a50f261db40888193014a028c223875300ca09e440d4753a0b216a48294447888e417c259905284f30a6c1ba82cd04f21d4c81385a920491d4e14881fd805a057a09dc0ef2baa259ca89877b0e1200f4242808b075a17dc381850f1fca3f747ef81d900ca0f1c0fd87a90f4e1e043b680a3053625dc3a9813b03fa087c7ec942f047525de087815e8e1305d43bd435d8afa1c241ae872126c258f23bdc7030ef625dc30949c78986572a3bdd5d5090a026c0e7877b1f36271c306859d15f61d0457c49c782d618244e3818121fd3e6e87889670c1a3ed428e899d15de3eb429b8f9b2a263e7450f95451f5e) (q (ReplayFast.packedGroup 6 0x156c2a89087210a22aca3b9082a74b000c0b0510d8246048425b84b50962421c83f908102565c5a3e3c0030f8e1c740b047c7a112048483681db07220b5c8398063011a049409180c9021e00bc0168f6d0dfa18a47d7907504060ddc3e382850d0e420488680cd270a065c2d3930b0e7d44360918121005e12dc25584b5210e420c83f812b286d1f1e04680c9021e1f1c9cc93850eee065c25a84b10b4e41fc98f90809f5f0e2414c4e4188aa25be1ba9748859b3db400181610e3a4432064c0c9059a0b5e016938681930b34017801b0042009c001907305ba0b4484490771f5e5d0c8378f83278a390406486cf274a032e7b68664819341cc16d907b05ba42240648735210d032683982d720ea0b74844869d21021a1416d907b278a0e1483683751f5e0084837896f2106032c064810f0bfe16a448b87991042218c22a84530b9a0f1ca9c852f296641fa9e2d07305a241dc0018027059a3ebc16d907b004203ac16b9075005a4cbc18483aaa74b0494ba64fafa0e60b7484484c52102132c843802112de420c16b907505b641ec06580c9059a043c01686c705320dd41c2906d0b52245c3cc88630b9e17fc837496f85ba422400184bf27d5151639b86f10d41085642f85d28427131434c9556842325bc7b696b9210e084c10a8545210a0844018801d0846422483a80d709824204354868725ea17e421e93d31d1525be01884248d3f076434f48b9a0e619a412c48b784c653323c1c54d2e511de629785a70b991dd632888b6875f0b9c9d241eb8a5e05820efc3b520de05fc83c40c5a0de03ec9e294a5274241c2001d52b018a0ebc841800320fe039c21c907d25de199c3c19088818b0ebc84180c5094a42042549087000641fc0ef90252109077e1d79083018a12a484381eb20d607460b7906e818b0ebc84191030ef21dd47c180c5075e420c88181df20e607440699393291241c44b79076818b0ebc8419103000641fc0ef907301ce024404680c5210241b41eb81e303ca41ac83d80090a5e10823bad06f0eea023483681e32e991dd60ef90731172000c83f87832112199c1d7908322061de40ef907303a21dd41329079116e3eba881c0fd20dd1de632887791f06000c83f80e701a6552421147798ca2000c83f83af2106077c839806303a2039c881842329ea0f041e7908120fa0244a9c803b1f5e4e5c3bc880504ca0fcc83c86352865440e0ef907311730b6c45c400383be41ccaf4906b03d241ec16d81d103c641b404683af210641bc07e8063262a3e0c21984a7272e203488197530006105c12f8265078641c483c943520f95d4eaf4906b03d207ac32889e30d015d4601d907c8ba317fc2e8563388565132af4d06f02d654aa1d7c3af2a574c547c143af875e22e6af4907a875f22e4835906f01ea078c836808d03d6421c0ef907305b6018c0e880e701a63db43c18faf02fe422483c84eb0e4e17dca95907f096603343d587fb10be58cc83b83af03f60e640c885ceac675ce40699632abd307a4a2ad74d20dd4a0eab082989f3b0a64238837528a919d607d906e83bf077caf48f8283bf4a0c0728f6d0f063ebc844825703be19d47ce5283a62a4a0aba7c66f04a54a0e94190890f063e0a941d28301a6007497c906f1f065d360b5906aae9741d4838907705860a7459955e981a60394af453a383ce1cea98ac0d301094a0e07293a2a207421483780d3030202147c147838f063ebe842818120dd1e0e83780e51eda05ac835878320e6095c7d781de8f07039c3c1816b20d605fc83c87272a5641fc07a81d100be07a483d82df03c641b404680cd10be1df443093970f6620340f59087262a5c4434291030a5e4a0a881c8db083601e48815283a10e41b40e880e70b4616842fb8a1f0b9e16a4840847107a24a0aa95c551296610842d083d987b214aa98ac6510caa4c5483f4783896e1e0c84381eb2a551e0e25a84b7096241fc843902521010cce29b8418849f03e43bc41fd899210a20efc1fd270d056625283c508a1002e1bb81968013077c030833300124e5c3c187b3001e093a004c0090016056297ad2f91f054ad609192b4a06722e47c1469f89524bd22acc06d070a04a426381ed2a363db4ba59081261a16ec81985590fda1a7c3c6574b870a131c0f6951b01da0bac0308091094a1dfc410816f210a24842a4907d2a7210841e2845100625d263428298ae8f05bc842574380ce041c075573b83ae0b4c40d5511811e0b649cb53eb85a20b5c83b93eb20e91f56ba187d4a78b07440ea81d320d641b42a695108fab03f403284a50122522483b898f0faa20cc9cb81d703b207540e9907b210e41ac83681212e7659149e29084ae771b5439a9088a84b07ac0ae47d5894a2034b57852f01fa0194048898f284a421c0ec85ff0a6e0334835885f2a261f548365425901a5abc297942503aa074cb9d5425931e019404884a501fa1ddc40e881b105e2034a1280fd094a4214a279745abaa54e2a12c4a501224e8483894a520fe5d142fb95d5010a41f406980d7085620b4b5785a728495296a8786510cde5292ba2c4a5105e575483e9539085613624c7c2cd059e0b4416a907520e6263c84457438856575483e573ba0d6544c836407b81f201eab9ac3c5010e41f2453c08f114d502e12d826320e23e0c3d4940b21051ea63d493a11f05) (ReplayFast.packedGroup 6 0x484836808d01924e5c00580e9005e000c0ee907f2e6610d4a11908483bb156c210402181d20bac83a8203018e008483f412b8242077c83640219eda156c0ee400ba0de002c83f832f211200bc01084b70956421c84180c38ab650da010c12120da074c10a812b21020cbc84481f7004e008400180c301d603b416b907300c60234064810f005e00b4066877d270a218445386c320ea1a147ce4215801641fc061802f0ca2108a005c12b21020cbc84481f7004e008400180c301d603b4005907b05ae41cc031812120da023409280c9005e195425a906f03a61df419a886111561a14361412b865e42240fb80270042000c06180eb01da002c83d82d720e6018c090906d011a0324087802d096204ac83f865520de074c066877d066a229c9c28861210e41d448b896f0d8504ae0618125024600bc7b6812b03bb4c4c214412b865e422425880270042000c06180eb01da0b5c8398063024241b40468123019214bc095908703ba16a410a80cc866b5b6ca5c432f83ee009c0108003018603ac076800b20f60b5c8398063024241b4046812502460324087802f005a3db439887350dfa421c0ee832f210212bc2d480cd0efe4e1442f8821122e174c1ba852f066a0a6483a88a70ca21b3a19ac6850c5211540fe83c720fd07de0618125024600bc7b681f7115e41fa0fbc0270042000c06180eb01da002c83d82d720e6018c090906d011a0324087802f03ee422432a940b096a41dcba1810b1f0641bc841826503a641e4066877d0a7251749c2886121020dd40cb85a70d861a1423841f7805e048409181250186009c010800301d63db416b90730cca207c076800b20f6018c836808d01921cc437e8735210e07743bf882103ee4204197c699115507de1e385a908aa1a1436740c3801641ec16b907300c60484836808d0246032401380d709460cbc06181f7066a41fc22990892812132c262855f2105114ea05907729123e0c1329079071a517219ac1f705ae41cc19780c320ea080c25180d7001641ec031812120da0234064810f098e13042649087210242240ee85a90d0e1dfc3ca882106ea2264b9a8f8304ca098c83c945d20ed07de16b9073065e030c83a812120da049419a907f098e130426490870b8e420484481dd0b521a1c0fb8be8866b114c84182d720e60cbc06190750946018c090906d011a032419a9089099613142afd087210207742d480cd10be17f219ac2030946048483680c90036031c32a87b9114e204c0ee8335210e0f1c261908088a70cbc06190750946035c005907b05ae41cc090906d0192009c25d9409097a41fc84490870caa0774453432f865e3e0c1cdc0f520dd0cbe83780fb291241da061c12120da030c0efc1d320dd030e25180d7001641ec16b907300c60484836808d0192006c066877d272e1dfc9c29377101a20840619089065e130425c907f2106195419a80130786031c83e940b20ee526418881df1f050cd606b889125e90cbe090906d011a032425182d720e6018c06693850efe20840619089272e203406b810f003600b484081f705320dd448b9087098e12f483f90830caa4f6c97a41f7a1024224251808d0192018c3bf8821272e20343be88610d0a1dbc0fb85a9210e131c25e907f210619541e386c1082e134c22841f7894600bc00d845508a60f14239840520f9030e251810f005a132426584c520fe421c84085a9122e0f1c720400b85ae41cc031812120da023409180c9021e00b41c881db01861f1c33893850016128c26484cb098a1dfc83f9087210220842d48917078e0ddc0fb84548017030c09281231eda1994338938501861f1c090906d03b60e4416b9073024a048c087802f005a207c2af832f210222547d7930b20ea169c005432f805e030c2af87c7024241b406481db05ae41cc0318123024a207c33887fb270a0e44087802d1eda22347d790750e5e0ddc4a6839b0dfa065c1cc8335065e18542d5887b0f3a0ec40e1488d80c63db4342872f0dfa1a6c446455f81861f1c090906d011a03240ed82d720e6018c0178123024a207c3bf88210ce24e141c8810f005a3db484388db210216a448b837720ea3ebc34d86850dfa11541e3907f0abe07f246dd06d112a22ae2e08470912b018c342869d111b250c83a481f9eda207c84384b3095e41fc840821383fa084cafc481f9eda1ed483f8895095a42023dac55b03f919c606187c7024241b40ed82d720e6018c0468125024603240178f6d019a223484387b5094e129483f90810ab619c4b8b47b5805e048c09280c3024241b40ed808d01920b5c83980630f8e033401380210006128c075888d210e1ed41c8802d1eda420c9fc810920ee3e0c131881f20fe12b484088950ca2248c83a869d1f5d225636786990e5e1bf240fcf6d103d22367b684b320fe207e33895d08f8f0084013800301da440c07584bf2105030e090906d03b60e4416b9073024603240878021004e00b400190890f8e03b488180eb210612ec25e84b920fe421c84086550b52030c446881f2e2222540fbc6851f5e41d2061d103210612f484384b9210216a4061938510be06542e781f720dd1f1e844812120da076c16b907300c6023406487c7221a03349cb885f101a4e9429788ab20fe1954abf88db083641f400988b12baa01e47c148ab8a5e048483681db005e)))) (q (q (ReplayFast.packedGroup 6 0x17f60ab85fc9173095c1778386916f316445b87e310e2304445c887f045255d462b874911e630da147c28f043523ce1d088db8d8a4d4a45ccc59116e1f8c43e8c1f18aa19fcb5d8c570d56509a45bcc11183e0d0caf248ab80ae148c9938146914f0c64194489da92a0caa44cd203233e05ac80948958c8e19fa383c44b0e0e1a22446c4fb29c2149402b8405005e0f3c504487f8cf2314a061c6ab018521eea4d86a30722105a430c5e91043140c53a480780820fc440380a4903f586c31c4813845621b43ef911b0c7120462a69512900730fc73483e71d511fee0b5816f1f2d1b9e30b870d0dcd1f6e18c8a0c8fb319a4b8547d58e32178c3e3c6cb0e6d06be0d481af03ce16fa3dcd04d08ee412a3ced09523951e5e3cb879d17791ed602b90cf080d1ece04d908b232a0a8c8d447b181360a7c86347a987b610823ced5650f2e0f945d54797947a55923cacac7026604c467947938e321cea3bcd4150e751dd6b8693b90f5a056a3b2c4b908d112be25795228eaf039caae472f8396013c0e446c384f6594a360c3ed2d551a1e116887f213d19d6345957906f119c608d81aa8c77013c95145fd82620d140c396bd12d9174e1ed84248b4b08a4ae6455f991a590475d45598bb64b12264c6ad1f0d130637492e0894700c4148829705da1692208c22908220caa22ac45509463fac12f9200894709a412d8fe888ab47ec7f3826323f1114e70592c888530e84b5b441b87da52fa20bc27706f110464ba863a876708a4a3643af8d6a0b2a1cdc133026e2b0a1bbc377026604dc5654377961604c467b4371965a04c4695433580c2019487c416782ce43f48e0817b1f9d059e0b38fb102e245820b3c16702ca40ea197c1e72d610c160f387ec85af153c21c9056859b1ad4273428582164bf211bc319045642d413d892b03720ca210ac4fb1fa5084e09c95ff0a350846359864e84070c5c9eb41f78d5e0a2c35341eb88c251920efc1050171077635a905a83a30514aa5419783ca071a095c0fd28e1002608182b12a81000e001906b001240ca03dc03b087201ea064c6672a85031e02c864b0471031697084e6801710cc03d400980124224005907f12e6007c991400b80124224a449077131e4e7c841910320de000c83581d500c2129c0b790852e3e57549d0907d20e210ac0059397101a1dd4065400b811e23cc83a825b11710026a44907720de000c83580092e8e41fc9cf9083019241cca0580c680134e7c84184ab0d72522483b898f220641bc001906b03aa002c83980c5011e02440469075210241b498694f50a5e1944004907b0ab256aa062d39f210612aca449077000641ac095908703a20314842412ba73e420c88184ab000641ac030948920ee263c83781d50efe218c36a85ff0eae11cc0959081261a1de42b4412ba73e5d14841400ba73e420c337821104a9000e005800302b5032e253842b2825032683787d52102129ca4480852baa4c8c065907701aa035c83e801d003e204440682d50daa10ac129886110664fd43289724818f41fc83780c920e61ea432a90712bb61ecc3ec80c6819303243ec880d0197129c04295d52646035483e801d08560f0c1298651082d032683780c7860a0eb41d9837120f1030e311864e81030f3c4b9407f8216244a03ac1d92aa9008608583ae80271a743c0400b8036002c9918f8280175154064810f005e3db40908123024a41b4046800b0256004c84482e705e60bb4178907720f641d4839867506ee018c03a802120fe1ed484382132102245c25793828043000c0b0800b00264224178907305da41d410180c900360354173907700fe018c090906d05e641ec1bb867502460e3c095808d024a043c0168f6d2e9600840cb8797270a1f24066828109660a6c84382370aba5102010c01b00160354009908905e241cc173907700fe0bb483a80210406032412692f91f06018c33a812b024241b404685a701021d943bb84ad094e10448409083116e4bb4ba840818b4e002c009908905ce0bcc091812105da0e3c836907b20ea0ddc00d80d520ee0bc4839807f2e96080c06492f91f0603a4017802d2732200c140828505361a1411b84710c6a192c840907d078e112c217803b07e501fe13192f48043002c009908905e241cc031812120da0bcc83d82ed20ea0ddc10182e720ee19d409580e9011a0324087802f0f621ecc9cc8793272e0a140cb84ad0d0a008203ac0132112049409180ca802704ac005812120da0234092812301923db4009907705c601fc03a94891f060204989907e810341cc03184b507361dda03ac07f0f62002c009907705c641cc031812120da0b8483a820302560234064910d0eee020483f80c7291201d47c14081801603a49fe407f824241b4005801320ee0b9483d82e120ea0ddc1719073040604ac07480c9021e00bc9cc8793050a065c34286870043169c23890808027004c8398123024a00b416682548027002c06a801b0026098ca058f83010241fa009c6750042421c25b812b00c60484836808d01924e5c406877d26ee000c03f907f0caa031c00981eb083501fe00580e9024a048c0178f6d115d00860178021095612d484180c320fd008603186750256002c090906d011a049409180c9005e006c3be87db26ee008483d81dd1f0641bc44e86d500fe420a0eec12b00c6) (q (ReplayFast.packedGroup 6 0x97c8ce55398b4e11a2a95c0bd038d549e3599484a237055c8c849eb90da1f7c88d894680db01b44f543af816e0ebaa91c6b3284d462e8c5903484c309848005503a3163f24a66c16d1fe152fe2ef952680db01b403590458c521b1482254b984d2406a11bc86b10ea1fbc3e987e7046d52b627e8584a94b1d0c74654a18e821d0c5fa54998e8e37a2a4ad23f0e4e49228b8c23f067944b63c190bbae12278a693c7031c8a148469350afa7a20cf284ed16522e1252e84e894a836b06d40dc81b7225906d600181b52175427685781bb036a4272a38c7d32b5151760e383e10fd9515e14e90be9bfb515c6fd87411bf9515e3a287491d4551562db84c327d950d61c387eca7cf17fc9f34e3f9c7e1d247a854238e863cf225ac4b508314ec617d8301192d029e252847709b24ec40535415a5ba14aa8ecc16322b5425e37e90958a161424019479da12a1e7484b847b23b1504e6048b4b05fe2e7a26fc4ab0daa137aa07c61b0d765512522ca452c22193aa05c1f7098a362a9fac0d301aa17641d5873ca7d70a2c3e15105898a4412824d049295a523a48ec09712394f8e04693e2a7cf129407e807528192e6e0f2838317354f16085945b097e03129dfcd511b26104c6bd53b781a6039c27553afa77e1c82982c3a1070d43268649304a74b0d14b0053838bb256aa9b1d45700054d768e0816324294d3e04782cf272d4d0608584eaa5eb319c3a38c6a93bf4ebc13a4571ac32277a21fc5712656560421f52ed8c2e5682960c7a90ced4a8e7e986f71a850ec60c893ab0fba1f943f787a127520ec49b1521783ea161c9aa5201a4025a4c67752018b22161c66551fba7561f943d081f526c547a633c8d14a3971d2468d51c58b22584a8d4c56d026e420a8cac3cf2695445e36294a8832700640c9511587c6030a886c61b213d440e0c891149f5b10ec2168faca1fb024c1614027804e0502864d34b11ed423e11487daa1175bb4b96508989f61492843c66125dd42163a48de8a10757fc9ac4cc7a3d2331a586cb0d026604c467c508186320eca83fcf4b0b0e3c0283ec727224941ce83c9072a0f70b6c16c925aa0f356d42df5077ab12229a83ad589065141ce28185e914a61c6c39d91d703ca2e6a838c5030bd24c24529871b136e52842b595a30d8a4812837c123270106be0d785c4a0db1d1c7684eb989ae134c75c506babda4d0251ec6291479330ea028cc28eeb04643ba433389660cca82dc0fd2c894156381961e9f6b023c7da504b89564fd2011c635004529ce2568a7282b311d40ac4be982162fa2824c4a72c653e7604993e6994f13ec65341b183c606c27c1c3a72ca134a638a8a5a92df05a4a0748ed92de23b20d2c5ef03490f661e783d8865f16ec1974d2780aa4d7268cc141028a015ca7d4d0f870a034c06a94832192046c4d04d038b764c2a67ac2ed0d3a531216bc2d70a9f153c21a8431085a413216bc2d719ea10ec21b905499eb4b0421e904885af0b5c961497b92f64ac266bc59d0c1518ae09f813d0c550bbe177825687271664446434b86960e4c8194cc3a5c20f82654c6fb0de659242dc9324923f247c68c87471a4d08b6387822c96c756841f393b695931f3c15649b38e4e485248fccd7123e32a24acc785125352241df491f923e340c2ef8928923f14bc7ce8b6312b22b2448f8d2912521724451815719ea1674427895d8106575429649599a4e330c49485d91a1e177c681891f1a521c4c2f185e50b9225644ae969901d63e0c1d083bb1952042c309856d0b3a26ca7c1c9290bc617944ac895d123e34a4389969901d63e0c2ef8f9d0bb21fb408d81cf008e04149a78784a0670c6c9ab4f838e5e072c48f8d29125217244ac895d0bbe17642f285e30e26340c6878f832d3252d4a7986130ada167465489b3936633d2807c59d0a4d3fae2ce91172896149a7ced72912513e1ea8183b89f07262c1dd81cb015a5a6a7b6c6b529093b4e27993590b5e390609696d89c1718846a14ce5ac0a0b2a494c60d0ada349c4ac895d123e34a42ce89e31312166c66b8cf51a0624a43078e0b19ca59641d28cc29c1759bc1f2883d102e110c03c8b6299871d24661478f8f1e213216bc2d7259932362ec93c086b318e44ba88a6869b0d646628d2b069a32aa1accc8d1a8a0d646d54c8d86820d1c7244c3fa42e47140b5904097d312fc2754ac7958e03ac2f78752958f17b4a3145eb8bd64b12561c225044e347a51ec6c529521aa4357860092df16542c0858d1cb9245e80796971cc215fc76947b58a461ed23d9c7b32116423a465d2a1148922de31095d890ff304445b8c1f062e04b41a293ab0fba1f943f4883f10fe30dc1c99357189a245c703887f916e30440968c1f068a4eac3ee87e9062e232c626871102ae4d5c19e839126a62cdc1248c5510fe1b14114946d18ad232e45b8c11025a307c1a293ab0fca20fc48b896f09f6312c46589a318a125be38b88b7182204b460f834527561f9441f891701060dd437f894312de263ea1783da92df2cdc97f8c110dfe25cc9a993c11faa4ee41da934b08aa21fc11484dc9287159c08c8a089247295c984808129f5232e096850f1196433c6278a5712e64c2248bc717025a15b42cc859b1896433c62888cb0a2a313c2778a53261217a441189730ad522de61788b7166d244e12481570679) (ReplayFast.packedGroup 6 0xe6c6678c4f063204dc11583290fc621c43e795011cfe2e9c7f0894712a63a0430a82770caf1ab4829439b87b61a0c4f08af11b7227941cd865725fe15b4279889d1a621b463a38cd08caf4bfc2b68a130da213cc44e86571a6304dc1a290828caf2ae466686572cf6228a44ecc1f193608ac09b90772acd1b46279958707725bf43688d57183e326c30c95da87370f6c34189e115e236e44f2833f046a34c40a28e9115d6393c0c8874719a24c641cd8e87113a441c6f98e889d230cfc4d196fd1d2258046268aef1cea2e9411b8fe09d232ae46088b53123e333409982272de134c619f96fd1a62393c3a38e8799a22ea48178e8a9c9f326cae48d509a63005c515833f09e61c4c4d1969918a61b44b5b89e30776179418794b5015e56da629cc9b2c0235324f2ce7d19a613cc09b89e515ea485c7438c5325fe15b484183451aa5314e19f87272c0255bc73849e598a62794b7e8e9304f634c41dc8e4f1aa534c619f8d3117561f8c11287cf12a5195e0c88657298e5cb272ec7471aa1393e3688e4b8e8e3a1a6dccdbd1b7230bc2798caf1c9e37043568e4f1b8208ac09b8e4b25fe15b4ab3881f907a210443887e7103d392e115833f1c960cac44e8b830c2a1f8c6df82fd0f9e1b1415282770d45393e1158619026e392c97f856d2602559a725c33f0b4a2e0a578c68310760f6a575c74715e527be3a38dba93c3573434183db1b5a20ec4f046c18d5a1b024f0c9e11d2a37ec62c8cd90e963a341158319026e0d5c1ac96c527ae185c74f8e771d36177c7e049e1ab021d241ef8c37196a08ac4ecc319026e0ca41ac87e50c32185c41f8df91bee255c7e085df1bdd0fbe1f7957493973a7c7e08e9a938b37ec459c74b1d1920ee35a942687bf1d1c1ef46d1802e0e8c1d29659002e0e8c1d283910c1e17242f1908b031a52d2360c7cf10e24b5431c82770c2a1a8a226c6b5016e0b221f7d47110e90f6e1ed86d10d82393c4e58db31cb2395c4e28e4b1ca61864afb8deb0cfe2e843a38e51265e2bac09983ef0ada4bfc19f85a519910fbe27981332d560fbc0c8861926b24d5441e8837108207c40f78871110e4d243f787a30c7216cc2d781c1044e11342e488b304fa2782383c01707720e944c583be8d830f6c36886ff10761c1c4ec8e5f1d063a043a387491cf637c433f932f15e204cc36084ef09e239b4a34951d27a619944e8c123112d1c1e41d83db0da2488c38989ef0c321d844e88e690e9237b43a38e610cfe4cbc57681910e0e13bc27a8e5d27a6166c2ef86670ac11c1e38392df0d7221649a987f907225cb46a549ef90760f6c368922313de399c74f956909e61d246fc867f0e8e3a2c748932f15ee04cc28c883d106e21c49a487ef292e16bc37185c92cf20dea997c0170faa1c4c37f94270d6e5a64a31932e9d2327bc37f818d032255ac57b483b87b61b449118e7d1cc63a4c74a84f30d2a37d43a38e871d22566cb2188590ff220ec35c935307225cb46a9483bac8621643fc8853107613cc38386e306f60e44a348e7112ae334aacdc9e50dfe06340c88af52ad7509c99786b69d233a547498e91281e17249e0898929a1488e6e08dbd1b6a36e43b0c3ed08961d84b478a708da355ac88083db0cf61c6474b86d11d063a7c22583ed24451b4674283db1d2e0fb4afc844b2b4a29c4368959aabf31d0475052238ec2488c53854639ad2034c0f38752a65f005c3ea872d2b661cbc0e5969b222f541c1dd4df38e261bfc7e086290252079ca8b86fc87bf1d246f943db87be1bb437986f70df61a0ca31867f1f821b1488b8a3d117a448c43386af265e0f6cb7284c71a5157de3a48e58abb357646e155e9832202840e054638de64fb4a2a94628d2b1d2474a43df8d2a15a4341966508d20f7c33f8fd58dfe1c4c36291d11faa4d4a979c7471cc11a5634a92f2abb708ac09b8358a5e7448c33f4695a5e6576c37f93530d2a1cb2aedd2f30cf622f638c88bcabb31d046e255cd9cd2568e3a48decab133a54ac0c7491be936b66e187491b59559608284e6a5e70bacab2872b0d5e4bcc088556b9cb61d0472c4e858e823a1274bce970e823a52ab2d4270e5a1bac35086c50cf5557614595fb03ed119e00b81a32b0a119cb2754bf87fe56ec29540c1818255ac027852aa85750ac48d4e6b8e3a168a223d3530d2a0e2a0f5c46103d6111c2e1462d9cd618b474b46998bb21bdc37885bf0d3248e2a4fc6730df94f962ce89e68ce7005c33952b58d8a527a91cc5d90e6d27feb2486f313fe16fa7c8c5a10e3653f441195a293e71ab49758a7493cf176430649e18e321e4c39b83910d720de4371868a93ab1b14ad549cd8d6212821fac3f50a4925ae1c281ac9283042c9f248f1a56a0572433c6290d5e1aa430091d08f731ee47c846d7885e49d232cc61b0cb10fc61e183f0872b0c5c193424584d6099491c42419fda40fc2ff903a84071abc351406d863609141ca833880d745047d2825f226d005eafb801680cf02841564017802e019c433874113e501a60ab83172c59019e033801700d227544e6896b04062502034c2410b3652fa033c6d7002e01ac034806713aa01b44f396150b3a25ac0ab88f10492469cb0b8fbe80db005c33c89e111e225ac4a0902f00d9555e355872caaab3efc12d8fbcaa97115428e818102de137412d8fbea33b))) (q (ReplayFast.packedGroup 6 0x1674703451d8a3a483a1efc3df13891cfe974823d0e7d37de3bc81970e7537d6a1787a89a971bdc37d92c08a631c0c39685312c1a0722627c60f01d604140e749d983ca0722298c52b039e072424b80532e461fb2062c6830a620314949833f13b2398c6658ba31a9608a418b9459205e39944798e6693b3031429883a10d06278c9498df50cfe23cc6278df70b920cfc4ec8d591d1a4d1418b8e772b1e17a47414df799a21d1c66c4df5818a14c41d086832bda4a4c389969907761c9c6da4df387425934b244dbd8dea4c126dcc7411ced1a5e3068db50c26178cb9e46058d2e06ac18f86049b6b183430985e51105349e2ec89fe817f040c05f4017802e349a6c5c0172829247600b891c9ad3005cb524d5b802e425a69cc017212918ae00b862a9a63005c7c34ac7802e2b1a4d5c0171355333e00b938c991b005c8684021802e0082629c017222527a600b89e89867005c7ca4753802e1d4a570c017186529c600b8fd894ab005cb7b4945802e25124c5c0171315292e00b969a9487005c52a4a01802e43624fbc0172cb1278600b8d689397005cb1749bb802e28024d6c01727d124de00b951a9167005ca5a4883802e4fe2075c01701d500ce00b8032903f005c96e4695910621e2298d5cd0a6237ec1ef85311bea37f40628cb5116632d457081391bea1bfc34a89a325c237bc61b89570456207a34accb51bea03146f583ed0d2a20f4438890d1bee52746fc92b513ba30da459c6ff0c7a37ac1f689a31bde255c41e884110e21f9c4868df70faa22cc58e8c372d3a34e2459c6ff0c7a37ac6fc87611be2176449b469595c204ccacb851b0a3237bc2b684f328fe37c2298c8b30d2a37f437f87491d2a2be466c8139135a4b844d18c591cee08ac4ab83570a6126b634a874915f237f466c81391d2a200c4d68e770b36284ca3f833f1ab23a0cb8384f31db926b657c8cd9027213c428c88410fce292c6ac46958d2a22ce3a488b28d2b03146fe86ff0d2a18f43a4880319b226b458e8c59137635624d6c6ff0c7a396474f87611d0617644d69665126d26663398d8a8cef176453a463da5c2501401140258bb25c3c01285c28c2b17a4538440da61a19da1cdc50328d215649ee40c58736031420686151cd2266431e92f29333573430ac39b018a103430a863d10762664b7e89e118b23a7c13d89f725fe0ee41d189cb148639da4fbc33f1762336456196011ed639dc0c68a5293c303141cd840d0c2a5bf431e8e4b13b31d1c6d649cb8e26140c2f485e72612294c36786672e0918f646c863c8c2b18544e283df0c2b562430a80c507361c4c2068dfb0bb21cec1c886ff13324b8462c8cd906320d5c11596c5273a3a7c0c6898d88c2170a30ac0c5133256243a48cb513b208a45c8460b84f619d2206c9cb081a4bcc734440d939603144cc839b0c1617a42f78c4f13c24bfc2b68d310b920fb4a758845131a39dc278921b2a9e20f474f8871292e243430a95631d36103436291d113ee3f524c6d4eb108a0fb42e487130dfe1d1c4c68e6f107a13c4438954f292e243474586152ac63a24362840d26a6474481389f7a8aa28f24f0c401067e314c48b859f02c227844fb83ed1ab6473c0ab8e768c17182c062839b191a29c46674dad9d0e35426adc3ed211e1b42667c50327821bfc8394a718a06278c1d293c10e260d9453894a2991b323406289cb199e2662698ce590e8e3942667c9e32782139420089170b3e5c2497f867f0cce333c1f689f793ee3932667d1cf25924b2c961954d1ecd32364e58c4f9c963a52538d42702b61a4c902856a9397182c06287130736176446c8c8d13ce1cec1d289ca93fb52342e149cb8e4e272a4fbc33f2c0233224e5c0170c1e00841df460b818a0e6cac4860b1cd2200c6fd88b31cb217644f3856d0b3639dc278921b107a21c4aa7890d13952796b9c860e8c170e6c30585d907bd263690d862d8e8e39ba305d589018a0e6c1ef89e70ada166cad187491bd637bc1f684f1243620f4438890d1bee3f04aa78df8818b26641cd8e970c5a26347518dfd018a176487840c59d4643c400b8d5b063627f4ad889e515e23a74305861709c25a6c3a980c50e7a1bcc62d86b92e1e29d40c6957b1d4126361cd8741131a1764a52498d9bfa1d043168e9713320e6ca5280171ab20c6c4fb95b113ca2bc474d860b0c2e13843a9969b018a1bcc39e8c592e1e29d435c818d2af63a7a305c5d91f22182a316d1010c5a26348788ea2931b18b43a094a48c5b3a5c1cd89e70ada18b472c8ea30db629c4a75898c94e335641a88bb08c5b0e6c4f38e970e82396c316856d0bb2313cad589d50d723a84538954f088a13bc2df4c4f8bb23e42578c0170e321f543a94999abb236d46de89990736370c6d68af11b6627bc31ec0170bb226244f183a50c792bc64f783ed0bb2268c4f38db70ada13c4994883d10e224346df8fc12a9e37024f2c0170dd21bb42ec941f2b621d4a4f0cb53274a2e9244ed0752acd1e061c893a885d70a643c082eb0e710f6e314967287370f6c34189e1073636d47318ccb1076312c11596fd1cce186413d8f650f9a1fccad4943f05ea23aa1cdc68307b60e6c74a8dc31076316466c8319026e08ac19487dd0fca0d643f7883f0c2a186430b89571d3e3a6c73b86ad0d8a21ea1cdcaf107b61a0c4f08db913ca) (q (ReplayFast.packedGroup 6 0x175c2df941f0c1e118c232921e9b83132c6294dad8d9a1b2c0754d318e82508a669c1190c992276278813911392be635684e695ef14144d54af589aa3952577c9670b2e4224096803c95d713cc76e93aa959f165c8444a778b2e183201ec1bd007a07024f7c22707dd2716a828e86935b561c698860c91b7471c823816b2431103620694a88ae315c4b3848cf83224cfa0c7c27b031d203eab082968e0f17bc4f181e5143d08de30c82370c711b4613d8a768a630c5ca2c418f889613d40c891310b65031656780c5138a1a0c298818f1d2a2be43688e8d03ea3364098834512e21f943d081bd0bfa39dc2cc89230cfe3a0c5d88191205e370c4798e9e8bfb07d42bd85fc8da33a5406289c50d0614c457c8acf0b3a19fc97f8bb1067e3364817870711b63a7a0c7c0c50d06063c4078e4b0e261c0c46789ef0da2166427d9369124619fc19f89ad072240f49a949ad8e8e334473d910317511b463418acf031e203c4678e4b135a0d1436849ad93de0c6c4d6839126a61d1c6688dad0d8a39424d6c74719a239bc4b893d12065233e4e28683159e063c725874725260cfc6688dad062e23cc728480f95d6063e0c780c52b5e27143418acf0b3a4bfc29893e50cfe1f542d7833b0c1a179419f880f119e26b41c896e30c26220c1dd49ad863626b43f59357199a2e948818e6c935b0c6c3ef87f112e243ec1bd45af874257b42d748cf995e36dc5c1831712e240bc3ee8dc10fd21b14b419356901f167497f833f0faa1c4c9f295af0e06233c55c8aef15220c5c3888157045216bc56c908f274e40bc1f187dd15ee14943f486c522e2352a2d7c60d0bca0e844d68612831f1a0c062859d25fe0cfc4e2867f0ca24f94ad78acf075a14c457a8cd31ce239f4306831712e21c440ab84f50b921f749a487e910864b5c2d79357067a1504b9b8191031e0b6ca43880e9aa7262c1df4aeb8a622baa567cd591cba03144e286830a621674ad793e50cfe4bfc6a78b6d1aa62b3c6a68c9b067e08a4306813109ea17242d2832b0c321f746ab934911e616bc0c88d2c9b7b0f8c4ee49ad8776042c44189ad1b7a3e0a729c19125791c1ead78e7707220e846e190330fd61fc4b96818d03221c1c7414e4f8f4e1ce2440c86b11025b4a726c6ad290925fe57d8d188e0f13f4b874531818a1c0c4e2872d0a620e84af6897f2c061c1c21493530cfe19cc17388f31b6a0f825d5c91d0e7125fe4e2853107420314381872d0e0e10a49a985990b3a330cb01867305ce1adc187844701a6068cb734673ac060e84af686730396219e0cd898a8eeb17c407547078a6246344e24673857e580a298c0c50e061cb434185312dfa20ec33992ff067e08d443381cf01061dd43834867846a125c02396370a5a5c34383c87f0e0e1cfc26ec4dd127a47fc0b991808e7f08941138cd28e0f2eac5a98707170519ce34189c5018a14c42cc859d0ce6148c43381cb0e7e0cbc24d82851f251cfe06289c50d06166443381cb2a26063433995870a6220ec381813f0e26147ca10887f027a5bf439689e31cce1cfc1c89483090e1174019936701063f544bf8f65113239347278f8f20420a848014e4f82d6097c8fe4e4da126466415091aa92ff2eac5a98b8316da08ac1a2939c90cf27143418531107602bca19878d877e51bc1dc4707975e0c64b624697897e126a339c5310d061c4c06287030e5a25fc0e781c9016a125c2478d8b0a5600b40948e668a631a0c38980c51c9a04f43398e4f09fa14c47b381ca8a6303144e286830e2619cc29884e51c9a393c29084fd07265c34041867f2b0e04fc381872d2a0e0eec1d287070e6a51542fa80d7098e02f443382c10f3a1e3434b8e5302e605bc7fa8ff108ea3fda729ce5302d6413c830847520b9394e91096cd24551e367298d49199240bc72b46978d2e1e347e48fcf08ea3f323c6c181230a09a48c04697a3be473c23a91da8a631a5c29847078e264f047e086cb0d6e02b43a94673818a27143418e4d2b0e04fc09e871307261c0c396859d0a3e3e540e59433077e0ee41d194830f1a0cbc39a85ed0e0e1adc08886730d511e3638993c10f1a399c18486930d6d3f660868a4a9fab278c3c683b502193e560628e4d0d0604fc4e287030e5a541c7c9c727077d1e765d88747175101a6388834500d10fa63ce83e902e23e1e7c387b98f7211dc23a90d68f734a9c23d90da87d31ee41f4847508f63e4a7c3d0dd256611e49544e4d8d06031472684fd0a0207247b3c1292906278a7b2c35b2d85393638987030a56073c0298e4c8f1b1c4c38193c10ea6599436386cb1cce4ce43c64e679cce1cea74bd01f14953a4e2f286cf0e793a46a4187ed0bca1cea745d587015e125430785e3149627b23e3c71b0be21f1a743c5270a5a13fc740c40500a6073a733c9b729052ece5d88741176514c6381872d0d6e14c409e813f1d0e399c2f28e810fda147c0e594f30c253a06ac386730e5a5a6408886fd285e3a02743c5d924721a4c4db4e81ab0e19cc73385e30bca298ca8b8735222e072a733c60f0e7653cca4181ca8a63561cb4c8e670bb214c2733c73713ca1b1c62745318bca14c234bd5870d2e279c30683bb1ccb178c2f283a313c1398e1b783be9cb357ccac249c5938a0f7a728ce892c4e2ea2727c7030a4e149409f8e4dae4210124e2cdfd018a) (ReplayFast.packedGroup 6 0x14c31741eb8bb21a6433b81eb27f53eeeb05867101ca0a4c7dd4fc79fde06040b78fc69fdf3fbc0b991888ab3156407546a1a9ea5074350425381d2094aa2fc7b302ca3e2a3fdc72d0c12121c2df451d8ff65884151851ca5a7208c3c18a1e98db378c13d8c8e8c5f073c05e80d30fd9128e77f8c6d1b9d117e31784a308bd0bb6356946505da1a8272dd2d31cb539ae38a8e6a8cd319a4351445f88be5192941c2c305961abc9415459a63a1a0aa27c4d71acd3b1e7638ef4a8673ba41f28ebea8473cf41f58eeea7d30f9c1f58ea69ca7165c56783cf1ca54c6e9f09340a5e72dfc93dc74716ed481e4838fcba5e63f2a8b9d34b084644aea118564a25349ec9f44a158c26183408584bd09cd12162428a14998b331434050f7ac42097c9034fb98e3a4c6c4a140e18f4a3ee202ec0e121ee01740b188ba95ef3e0457b8032a1f353d4ae8876e91d323a48b6842f22e543de0b290f721f122ee45d8fb0a1f344a4217912aa1ef05d40b590f7085e43e2a16cfa104b63e8aa11c0e726f54b760178406a17b42f426884d7178542f65fa84d317753a3e8ef95211fa11fee84d87fb2179396e7518e5b09aa3a3a84ac1570f65252e5259094890b252c12f8484a3a74c34aa1876ea03b0ba43ec959c917f407480940e181c2474c45f4fcb80ba4b740b688bf917e3f2a994c5252b9e207a980d301265150863a090d89f2f413c7cb847b20c106160c2926d02e6467a0c2c18502e2469a80ad017085a405293dd27b203210ec93a527b887a10dc80a5277a4f649dc2159280a03b499c219926a9ac3097480e4d5d9aba3582176c2ed0521507e362959c87bb0f74332538984a24e241dd5261a4c2589480582632491498693094b9246d505602b8406a7d34fa480d53f9a49a10cc92753e9a4ee10e494053a58c964e9293cd279203210c480b5279886a10f493c5379a6f2406a988d297252a10bc81446d78dae4c429eec7410e863d1a9e8c22720094e96a2f8406a71b19ac3d45379a4ee10bc93d535588420b5a99ccc970e8e322a997c26d04d609949185329a00e40242159004a6234c4480c506fa0de1e1298cd5952ae94c4680a842b202d4c0e77a87471dd14c0613286d78dae10e421992728daf1b5c93c52f382e2474c07052dda99a03828e9c439085e474a96ac4bd0c1925ee085948a920f25ec48394e520754b2e3589484a583139416b52bdaa1a550c9e0529fae125ca439d528996e2055c5e349ef85fa27ba92fc3eb253e569a636c27b18d948ae2688ed0920f241c2159034a4470b9c367454387d6150c53351b19eae1d1c7a45169a91246c27fdcffb1ff110fe1f28413087d362e02295cf07f61ac4944916900a2362c9bc80b901ae041423884eca44300bc0d4510b89fa442c1e885c48a331b8428c45898b12336252bd4a3240a295a90dcf670df91d5630c86372a521d528d5c3fb29d1442e27e9303143d0d4e1a991ab0e8a163488551ab8e8a0d4c2c0871f0e82440c7125055845250c21a9c35323553316310905483e707cc57343538e8a0d4a622c2fb18f10d4e38583530e4222a43ef921b0e822e7462295591989486e98e89f8a4330bf461d5217808e020c0e751e784aa007499151d182be1e12607c0451a8604fc09e89e8966b2cd45a88227181d46ae3a287411a89317e26b8c5ea30b135c75f47758be61dd28b3c133026e2ae21c7cfaf071d44c60b095132e1a034ca954e978b92497a719c15f26220582573cae703f22c82571cae303e6459c7194e7d8c4239f226fc3a11d2d03fe07f84de8ba312a42e8502181fa44c27dcc0fd1f713d9e37a90208a4314847b34971868a25c24b5c1e512d51a1e387868687271c5c1c94f8381ca3e0a3d8c2f50f6145c607d973a8257076409545d183b21742538c09314e144c6253944e9f7307647dc4945abda251232cc70d0cb12b8e57181f91635352e3798d4aa0431bec810970e8813015c20451178dfa0f4c29096ce9abb0fac6ae5113816a016a883c9f70c1d440ead78e3aa20302bc0e75073805e107483950fb8742393a878c1cf0236072a851c31b2145436e1b789aca1b30d4c86c431385760c4a86cc36716fd435e0af970d0a02149a868c58d1ae938b671686fca12f0e843c94e4b8e82392a84ad4a70775424e08d8d18a11312f4b3e5079862e34d27c6c19f006525de30d942c890b12144bb8f8d23cd1b4630d844b0da10d7e1af8353169941de2f5850306ca54ba83ac02f20e714145045053877607b40f48562a08f015401946d186361b422eac5d514ed40f609c94aa9f9b1bc47e65027872227b2810c5d917361cea302c719074258c469396490e72079c30245e18bc229da80fce91033a17643bc4ff5a8d2177cad88a4a92c3184c95781ce873725841cd4ec787ca3b1a7f8c11928493f56072964a9f9b1bdc2ec907924713f260fe94730e6d36be3a28dae828739140a145938b1a164c7774f9597a615cc5f04f67823e57f276ec0d501d213a22edc5db0c1d3a5612c921d0d45334ea898cd29d0f07cc5724e7d8c4a432273dc61b2a891a9600d80bc8ad713ec2b545eb8a0617aa10cc2190d4939be27e81af835e046c2e24e6d967e2d6a733c70309fa1bf2315c6f70c56149a72ed1c102d640ea729cca71ca5395661385269ca710148444e5183da03aa725c7431641175e72993aa88c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x370439c46cb8bda1b2cad54ab787420e9486d80af156e137a86dd0db039d470e7bb873b0e72079c17388830fda16ec24e486790ce4faa8d8c4611235436e0e5811b2bfa34cc3f650d18bfe4272732d5870c1e56c457884e1129523d6ac3860f2b6213843a9445788ae23d418389f695af39941838ad6a19b00c486650a1937e290a732d5870c1a0eec4f396031cc939069d58e41275141e69e6960491a34ee446881c893cb079c4f2435dab3e0d743f6505584160baa55bc6ad0d92470a4cfcab704f62a9a353c6b5133e1cb437786eb20a90a1e35a8461280a34ccabe86e90dd602c43538287158d41c6400940ca0ab0a2ca65940b276a290a816c63513f140ae01781aaa0471d0c815431d863241e2147c31d051d3a3638184fd1f9a486a743c5a70ad1392e95a90a09b6b1b149e94d9d874222f26cdc5271caa47b42924631a7ba46c2147c631051d34d61fd93289a1f0d0c82a46578c52195a1fac4ff07e916be21485ae8ae3130c2b84c93819e314a34fc0fd0d3d30ae1d68e8695af561c6da4ac99a1e25aa4bfc97f29dd2ac6910921e8f4f1e9c0e549838e3636723d3c1cf0236520a265c6cf0f4e1314265898294af4b6c39b495b8bca314a413c28b104e256a523c31706322da2298c22b0a611566ac384630ab1291638189c090cf0a2caae838b1b36131443349878452306a4afc2290a6123fe9f49432915b50bc99b47ff8e820dda385c22b16891b76a6887368b2b509430640a781e6029a2c4d2d50c2515e60d3910a8ae7038c80b900688ff28541dd435d8d4a56e21a8ce451489037eb9c81a8817f508405f952706a247ac3a080bf06a2257cad78cab185634d46ac8d8306320d745bf40bf86a247ac38088ef06a202fc1af83530e3e46343a087ff06a61c7c65586db1a6a30ac86893af130e037c112812d08fe22a21a8c57306a252822b9c573017e15b41a993bb135915ce38088ef0e8202fc1af83530e161c8445487df06a21c7c5b28c052bca11fe3f881c9031a2d2485a918d17190d462bc83510e8216521a8c5730af223fca93835108fd15e605f83530ae61c7c1b783b9077e0b94a9388ac8ae74c743a0857311fe52742c983508ae715e405f835f06a623fc38f85730dba0d422b9c5890e8215b463585732ade31e22c4c70b0e4222a441c88510e82291a2bcc35f11fe162455883510ada1d0452b8578956311fc2c4c3530e3e16224afc95f06a5291e6498c6118d60d9c63f48ff8e0223bcb2e80bf06a61c7c1b783b9077e0b94456c681061e040c87881cb231a162438c8e908dbb15b486d4589acfe25ec7314367ac8639049ac435f8d56308a05fc0bf06be0d9c05f434782721b748168720817f02fc3a083471aea32ac56b81390db6434439088a90fbe20e48114347817e1d042c48cf72a560ddc1a345898e1602fc3a088ad19ce162466c872107ca22a441c83770a3522b63a08a470e165c1c3f388ad11fd291e5658aa3263a2ac42c683508afb041c16540bfa63a02fa240cac90fc511fe3a1874119110d4638595ad2ab102fe05f83510afa02fc1a987430e82392c36d91eb1d1a3b0c68d8c890142556418b82250fc61f9c1ae87cf105222b478882ab0e4241c413b8f2b148e11fc2404a47888a112ca2293dc8e3b134cb2a8cd08afb528405fd31d28421d04380871f2a9e02fca4495290c421b6c2be836f148e1f9c45687212a8a329c4b3871d02ed291e5239413044a5564195813115ad504e5658ce719b20284a09457d96ca2a8c0988bb116fe2d94ad783470afa2f82aa7c3530e3e398aa52c6b30595408e4b68325204635d22cac59529490d1e18b834726c20c922c4c58919ed4d869b080de88ff10dc23f554d8e3617a48429649064141c683889ff8bd227faaa2c5950b0239daa97c5070e3638b2523cc1b1562291c615552b8b2a163473455298e3e1a02a90d1bf076a0e1aa09c0791f1d4ec69d89412aa3b2e443a48bb0aa37198447b54e5808e4e7c24d421b8dfa086c40f54cd93aa51548915411a8221b229aad3550189478606991e0a98f4e7c30954b98e321a02a45c4bf097a1cf2552caa5178a02845a5502b8e823b0a80bc0e3202e096c81553b1a76239249d8948a91032204aba46c98d921b1c0754f558e321aac3628f54a96b0ba48d354a99ec60eea384c71b294617a4384484b8e22212aa53c3cb0cf90c4e0288312a93b1d0c644549987465b8aa4bc44b0d29522e17e8c46a90f1d2c5fa5473888a5112206c6290d5e1b1435182e908193d563b7930d07b51a56ab686952d75390e7218f549e8b3d143a38f54a8e32e2c3a38b8ca8df54f479f51aba932377a425c84b2ced362e8d58d8a86a352841a891eaa8cb1924a425463874a06a27eccfd9077541b6596874716453b168368ec49d27039407383a51d2518be0e7862f03914fee2d089e6a1431b1485089d52d0a0a1c9fd51d78e8e3892842c50323ad36c68428db0a5af4d2496b518593121b3a83bc4d3230906be0d7846b2ce2039c0a585c098db31b47a74aff89ae134c57f4709a40a41da2a5c7090a96000a721c7491c85507631d8612a7f717941d54a0b94161faa962d46725894ba6974823d0e714e8ea4187ed03ce1cf2962c8970e7546260d681e5274544d664b8749188d17be2f792c4801700e40054fefa6c644d26d7c4cb0c1d19de3a08dae8c5f) (ReplayFast.packedGroup 6 0x3a8c1fcc0c507331c04a0080be872f04c4195434984f60ce683193aa85f7166ca3f42f789f6166438b96370a4e0fe48b9894280db01b466c41538e2610a433c8071874229ec0a7873880db1c4c0368dc305f637ec1d087390d724a4c5d8833f0852356406289f513e219e474d807118b229ec0a7d223077501c6124870f062e5564112865b0fc61f7430e861f0f7e1fa495f8271067a0ce417b807102a6053c1cc87fd00290bee5d8834905f631621a4d52301890c8e53d8e4e845b5214a9386ab07c101b66ac80c50cf23a6c5d88cd90e261c3c1248343063203144fa89f106461f8c3ee887d26921fa4116833d00da0e441cb81570e721cec16286b90b9217a42f9865d213e443474186e11d3e16b4a0896af095a03b43ac4323868a5b741918e6885f7356466c80c52ab2089417d87e30cf21efc1a48e9a86474aeca938c58858b33346a68e77058a31346158b51207239ca162c2c51b7239e2162ce7716a239cc1628e750c36417c31683911b6e30ac35d868717490b1671a8def20be18b41d28391197e39c43598db7062e30ac5a88e73174a08b43f587df0fe20c8ca1f821d04ee56741628309282118b671a8def2d6e42c431689d781a6324a316ce7713ae4ca4316519d826247ea858ce35216237ba82fce351bde32fc73883a120be313453d90b1877639dc71a8def16a20c1c72787410e2639e282fcb511ce630ac73b9039974a400617e824920be55627edc27b2a7e4eaa71cc2fb166938d63a48e76997f18d45a8867e98830bf459a49478452254c3e687e110d258f4371894698572e941a18d4c96a339dc06286790e8239e259ac225216108c68009243086a4922117c231045e00ca573d68b0b812b960e781cb02365c6255bd09d03f227ce59a8b51197e089462049979046071a492cae5185607d471a48f5810a4c8c069801b02b507ce57381f503e638e2130c2611249097612e904490cf1d2c5ce462fa9de149c29685010c5d209e81c903f0b523f6a3d4c4230cd622bc2aa87a88d4f0e84433882688af09ecad494df2da50d661ac84570d5a3ddc47a44579cca0d661ac86ad1d16115a1acc3590d4e0dbc55b46a79eee265c22b80af0bc61794260ca4b0e724d44075445793e60d640e581e72b720f2c0118d9e86b327cc1ac89970d6a02dc0e584c103ce56e435384568983130447a49f38bb227ca8c9c5d91cc907dea6c86f903ed43ae35692eb236137d66fa842093e727cc7324359a90a1ac435686b51b3e008c6168d3721d61c0c0e7812d195a08ac1ac8619280a36a2875c0b7185a026ca4286b10d5a367c6d480231a6e09ecb688caca0b35aec82c896c937322944dc882c818f3f7c06340cb88f64bdc06543ab81aa034c1d5501789364ffc0e480b89f873914a8f48a5894a11d44524fbd87060c82614c3832a2d038e7e180e31852096c80b85331f7d30a680385331f79038e071826904c6464a4b7c17d185205cc877432da8a643ac874896f065943a687590e91f3d42ce859830105fa30e2859cc6b05f6385a848d0b3236a46dc8488331236542ce0b790b2a32f15d42bd8bca9f87486c2999197233a3f0a7e3c74917a5236e7e388daa167483485992090662482a997d54b24c14ca64f193530bca1b2290cd68b0a4d31166228b3d172a0bfc5f04c45988a48647125301810a4c8c06a95e6a5bb19e406252db81d24f7a06dc0db019e0c4296ac2e91ec60b0a915c01b25b948865bb815717b115f6023857d0109174e16b87250ba548761729352a437405c9214c45860231128fcc2ef2e164d4a8f7cb4101422eea8f6c427084a035caa4518587b210928c0c05f00ca40da8a8d15f1f4e10bc8ae4fa99f5245525f4cbe915c14466a8695430e6d3186085936498bf317c26884d31911317e62f8c60a1c712fc9e044b3a4ce12cc93750a9a2c24574215915e9d2b544c0e54e5b88260284871454ba2a23022248d185278106d62a58491085606d48f781b5215244626b0d37d243a4d4a57fd35b114d09b6136930095e72bcc57f8b208c4f1acc313822f0c9d207e37b8a23103d19a613b9652883b165c10a426b8d8a4114a8c89d522461074b81420984123a5212ec6290c0219a20bfc17f04ba09ac7f4426d84ba1b5a122ce5b048a3582133c26704d9070e99e81c28f0306343c0515186b634aa83cd0792505299e5338b5886af0d5c1ad836119750d5e5cb835716b539b63a58b92930f39b44c38b489cdb089c1158b64967f39b459f8227182d44de89b836106b632f289bcb5d06ae2e620b6c16d1fce05c48c0500d80064d8c151915084db44dc1368fa09f4b1d1c1bb426784ce09ac7d24e5b848a4032130ce5b04c1099619f950282ff47e41328fe682db05b40bf8fbc84c34cbc1308ffc9cb7099c12e826b20210f66b0c83d891d306449d448bb91d222ea500c749197923ee2c588fa87eb0fd450083fd027e14b2637c3eb18dd08de115823698df135c637445b9cb63d2c9158ea28433116c10c4b358c6a2cd28f5c1090941470e37792e0a1fb025c87e4407880e5054b704e418fbe1fc47204ab78d5a521455b44638de6118a55bd29314562ada86dc5ed2d692ade35683b926622ada6e0d3d5077929d62f295b889931ad4abe8f7725c21bbc4b4933125c602dca8281cb023613248e183ba8993520c264873514e925a61d089692c92)) (q (ReplayFast.packedGroup 6 0x1d9c402881d0eda001c92e8103020e430c901901308ee03448a184318302226493685512895001e692926b05a60b54167926324e2496c21890c3000e20b446085a70b5206cc4b591f2886304048099271080a3494935808124ca00ec23a807b078a05641f982691101029e2028d2524d603b426c847708ea430c932810324ba0b5405340019a4a49ac93784a9080a000486181010206404c92e843101fe0a7c9389269010222949324431a026017c9018d2524d612a4076882f27c6060444c91f32a2a49b214fc4051a4a49ac07684d908e615a42028d2524d63df407f92710cce56d4842971680033494935926f0952101407680d7011600048cf806103c2206c3bf882f10c61364239847b08ee499493485690b4e173429794b28003000490140a7810249c2003c08124c900060458d2524d649bc254840501aa10c4297866b100204ac02f8001000e404c083925d261a49a423b80a708a20a6c151829f0d0a48cca62925a8cd71014692926b01da20bc26c8477261a49a2218d26f03b2022c692926b09521014076843110365be441785a709b211cc23b87b68863101469289d313b6154430844058cd63494935840524da10c4933843724ca480ca48816f233d1ee68a188e124d119ae692926b080a49b421b92650862499c06b92ef0cd6020439b47b78ad249a2202c4051a4a49ac06b87b701020324333852f0a9232fca7a926f020e04043dc925d2186480c6a6876b10b617423dbc40501ae49c43db8d8b24ca4bbc33587369b171edc9378d2524d612ac07684392026041c080925d2186480c36a847b1a9a17fc85547b79a4a49ac255840501da035c0698921204a15249329269084210e40488475005e404c08381012bbe480c92e90c3233e353416a806103aa1eda202cd2524d622fc933842b2baa4992141c3d1220a11ac202925b0d0a192c14192329a9b00fc9d0923291c306cc0db91f30236238269cd44b233d34960848cd981a63242666c89902ea15347f891428833404c901889902ea450ca25852f0aa210649334ccba896450a65fd01324d622fc21c92ef24c932469019013113205d49bd9142984748e49d14c038dfe330a435c319045655d413d83ef28da21ac17a833f0fde3f941db48619a72472401945e790c2179c2f4849097571c9c48b92608c4f4a2c3134b2981660b2a593c02f2e5e53a42344a79952a04c45ab49d99626104c59349a58e923c92429c9371755146638092e08903390c05ecccd0179070e098897103ea070a1acc2fd2ab2089424040bd9e8a02f433d428d907e146205ecc23051a3ccc1ac8f211b4a349418b8c91017a2ca435586b11ea63b34749818f1bca4a4cb1883a103560eec016831f2a410d663809401017a2ca46d28d25051a3ccc6488ecd01424cfc0c88f7f1bc90a3669280bd165232446d2828d10a6564ca76835890a70a3469280bd192236947908b2912e21f9441f91271df613f40f5970f06b33b340c6962a851b349405e8b29192236947a98d271bca09ec14688531e420d646c58e6f068a25c422287e30fba221c3f4868d20661ae41c896c686b3349c6f28f53192209ec1ac88539b4a349418b80bd1652564c0c6837d0fe61f844b8428d8e020a321accefb1b4a34945308f20851b324405e8b291d9a02846d28d25062e17647b38fcd210a3c841a2933f27ae063450f8efa817b34947a28c9114f202f41e58f4d06b21f8c3ee87cf0fde214c14686ad039e0724998809b015e063449589a504ee2764364951890a732447a98cd91a9a379205ec0bd10a63c847a68da5062e32441a294bd0fba1fa4813935690a702f47a28cbf2add02f67668da5062e3d14648835f1ea636bc77d834518061fcc4298d4d1bca36e409683250fba1fa405e8f210b2e29dc6658612817b36941a2831726ae0e4405e818d034636da6dcc96703925824790818d1b6f560c7994daf9d9a3244601850f1e8a0d7c7a98c910fe6214c6a68de51efe349cb1892d12c763cca601cda50fc255646014d5984ee51cc2d94359980655641ac4d4d863209ec85a8379031a0e4405e428d89920f2c7a6828d025a353422f8e4d1df6501474e941507d608d47bd4d4d9a4a0f2c7a6828d1c9a3bec8758da51e660c5c19487e5107e588c1f58e9c934b34941dc833f07760bd40e79505013632444d28e4d07963bec7a6828d055a1f343f090b7065526966488f5319b2379413d89a5216933661e580231e9902f61dd83b9039204b40e5810301361cbc19f82f5199a324405e83cb1e9a08ac240832a999b4c7433e4ccb897a529c273810b2c0532fe2cd8682996b2cbc9eb8b3a95db2bb455c813319952bb68b3813115d9038e07192609927176437686e90b8248e439d81e505e627dcb3f4c598b765c02626c3c508f212bc70780a4985712f47284bb18a4657f25d2c1570e4e2d444fa94612e1a415c913817522e92d468f68a3b084a1dec017815f1d1d27d639391d493e3517c8068fee8ffb0074a3547598eb21ff47fb84311ff11ff6219843524591d669128ff3087a489a35fc6bf08a103e607a80f9231d1066a268419255a1954932423b804236ba102c7010cf9060e11d865b0306081460e4687a7aa0eea32ec31906362d3232dcbff0306323a316c61f2d862d4a30fc35b068a2db230ec749196912b63a4806c85130a241f0406d80da) (q (ReplayFast.packedGroup 6 0x499493191f30966499c08c805f1efa14bc2a38553001e430c0278005293e55847d7401380de3242008c06f10462262005c00b218601bc0c0926d001a49bc0ec81752286226408c80f519224ee4411970d28fa03948f9852f24ce12cc0db8011176253c2008c00f17624992007d263006e022c02f8001289a202c406876d272e028c169829b061e4972005c6f90dea01bc0c0926d001a49bc0ec81752286226408c80f500be00047be804f192207a40f191f32e1a51f400580bb2642050c6a1852329e20312005c4b324ce14bc046926301ca013c04980010366001410b80330782002c20a880d272e0b4c16f925d24e20ac4185966d0521002e45f94f109265ce2002d267011a496c83d894d2a221df4008800f101a1f241408415053622fc95794f08003480c00080d3000a467c0b1914301062262002c12302b500060009013001649b40c2817d2286034c9bd4001801649b400084051a4a49ac07680d30202430c90186030026499423d8005036606ec0db914323e6238433892690b4e1294838882c800b04048618d2524d6004c932847b000a499c005926d2406041c92e8001080a23043b98835209649c40b780c90ab6467a009c00524ce000406b8f7d079e1ea2002c1012186022c901810724ba002c93680011a4a49ac07680cf1efa004c932804d000a11cc23b926907a25154b8989c718b2169c8f981b703a600fc0ca810f0226527c8cf855d284900fe25380650c061e649c28791106a03343d2905b05f207ea002cd2524d6129c90181012186002c9368001080a034c81088331062203440e876d01a2450c01f8005082a14bc2998d38807f0404861920301a2450c07680d3014a00fc0d981b70b4e19c48f94013a406040486184051a4a49ac076847b008240844198831101a20143b695dd07e21444052919f0a1e450c0d98a2c8017000400592670026430c02980a724ca3494935847b020e497420280a924e2412c418876d1a9902a60328d2524d6129c23d80a92406041c92e808b22e21dac6a640a98e6a498a053d5d500a70034000403f81da034c06880a514e61ee2009c001020200369018ccd2025002e00080d71efa15249c6950c80030004692926b24de17fc90140078c9619fa000d26f0002499c00390c32406002c04580651a4a49ac254840501da035c0ec801302561ddc417800d27321364809847308ee11ec083926924ca497402682828027002c692926b095210140069013020e497416982cf24c6496c02988331062203440e876d002649a41e384772d5e12bc227853723e6169c8cf83850361004e692926b01da035434e80a7007e48cc10594c500260a6c1c284310151029e239847b220a0f449324053880a349493580ed1efa13642398477014e49a2006c06f19b1002e0328d2524d612a420280ed24e2002c92e81072406404c0069269078e11dc26c93e7106620c4029881d0d7d0036938800b24ba041c809920300ca1014692926b01a6003405888a1105e216c2e8889902ea14bc66540b18016497490181d9020e404c692926b0952101407680d70d7a032c93280531066217426c85cf08e601ee2d395ca80a71014069880d096a0ccc297919f02ea332a006d013240607640458d2524d612a420280ed01a604ac9cb882f101a060426c817524da11cc8a1841900ae148c1e884028017022c0328d2524d612a420280ed01a60b5407f882f10364f8c0f091f3233e04840ad40078002499c032926f080a3494935810324ba480c00392690122002c93882d50daa1a7a005d269078e480c081925d0202404c0328d2524d649bc20286b9001a002c932400d895200ec4528475132620cc41893e704d2201440e82cf07e622040ac400ba4d2480c0ec810324ba04048098d2524d6101406b80d50016496c16785390ca21b3ca2280c48017014c93492030206497408090131a4a49ac006800b056a2892005d01304c2002c919400d878e02440328d2524d612a420280d701a603547be8763101245c49ed841524c6194429785370d9e467c398869b11e1001e90181d9020649740328d2524d612a420280ed000e1d8c3b48767101220d49a7807b09b203fc92d83c108e644149384007a4060764081925d00ca349493584a9080a03b47be800709b203fc2399271014e496c167934f001a203403d40a7a20a0f743a7400d8206497403280ed01ae00341e1877724ca4e64029828280f71014692926b0206497407f9271095203b426c847324060764080901301ae034c20a88910a5e14dc328919f0e9e496c7da885f0b9e169c13c8468800f480c08080651a4a49ac254840501da20cc417880d000e04ac9f1800d113247cc20a852f2a25001e081925d01ae3df416982d5059e498c938925b0d3a001c2358731266d001e081925d059e496c16a92710202404c692807b24d50006692926b24de12a4000800724d20f5c05390c30202040c809925d05aa0b3c14f927124b620cc882876700f702c42468cf524ca098403d40a7a4de000400392691a4a49ac25484510ee620d414f925d020e480c053901288a349bc000800724d20f5c06784512026041c92e920305aa0b3c938925b220a1a74239931f007e0344919914315f6082c8234451a406029e0538175228510c60db91f2814f480c03780d30861001e692926b0952034c05388331062) (ReplayFast.packedGroup 6 0x140ca1443f388c642221f8cc9325c10f762ec8d2707ae0f6c2df846b005e06a406985db15e2252a1edc6f30a16518c39d43d78bb25c3c2e18a570dda142497184c5138211aa1e8c3bb2916262a1e3c6c913310f0618b8345064a1f743f488eb26ad0e1e3c98480870b598438187471e4a0e147688dab06f659dc1a2844b108a18c43ef94852862270435590991ea10e163a38f252cc21c0c97093391b5659dc1a288450fbe0f2ca5e8f5086f74b64b3b4333898e5492185d7212bd50c0e38188ef290a1aac178813d05e60c1409f82f92b3e478427d86470a490be64f3860d0c261794a7995b885e70e8423f83e085e314b4317896107c10b8e29695bb001d0b86a4c859d0c1a184c2f289f685ab5c241dd412585aa225c092802f12e6158216ac5632dfe199c55742d395625232143cc07050e247a163c41317490ac61f196a0853f165c3094287868636a2141c6250c9d0a069b793bd14d509e61cf83ba84db1c0445b426b81de2d34598822b16f1099e5218386847f1bbc1c64217ae1a38ca105c4d1289d07f6a1094b128422d9c1a28b8083c7435c84d41e1826604c464f41d99eca2db20e2c1cb0e5e0136082804c836f1cdc1ae81b18de615620cac04715c90616655824916c9044638086c52932275438c811082b3061405f8158830b0f2c0ac4183831a1724acf94d3039505668168d1e829f138c9b24143809e046c0e2814082231aaca0f83db0606180408885551a95029e9f080a682432dac784834f06c23262080d04104c64a6a07fcda1208103665e58d6f19de0d0c18b80ff1dd60364b138ee881b3036463386b31ade2f2c07f94191cc201e4090862704aa040409dd3a10af9048606c851918cd04067538e611dde1394269901881ff439406c8c67107639847778bcb21ca33bc75384e509a619e4774840111fe08a492993a100f2413206ccd6f01b23bbc6778bcb05fa0d0caac822520021f8c77587bf0f9e18a495f8953047e09dc822826b261a448a076c34f000103668728d6f19de3bb47778bcb0686556480087e31dd621c47f086791dd1033e411972915cd02a65ac8227182902961a9830d276208d40c183632a7501962ec923905e61cea02fc0a52cb6017c03292eb21b6509c731965b1eee3184053c30f149651d2052c3cb0e561ad43569193014e330c37986f70df64ba411a80a5019e4f549f0957301b2578c6ad872f2dc20dbc054810b1ad1036617180d8819f398c052c0a70a1613f449980cf29321b2c0529387003a03b41dd856f015e292a076c0a5019e1b2ca4c80a709fa1ad4356872b2326330c49993d501b325047ce88b30152073a052c0cf0d96526405384fd0d6a1ab43959193198624cc05283cb046a1bcc97485090a061bec37b95e31a52356c90b911301b24f5401080a9116503665d58260819f029c27e86b50d5a1cac8c98cc312660f2c11a86f325d21bec37b91f92bc6356c05a872f0de616e42de87370d2e1242052c6b507961ab4053872b2326330c11a86f325d2140c37d86f7019e02540c6819d0b7216f439d873707221ae407f80a501b21d4c6d684bf23f2126caf180b51ab5036605781cf093604b408583bf067e0362067c0a709fa142cb4840cb96ba1d1c5b240b1948e0c92054d3b30b7a126a053c3cb0d6a1ab48c9872b0152029c99a818d015e073c096965701aa032c11a80b1019e0a542f780ed0b7e4f044f184450d720e4407f8101168e2d0c5998a072af24ea2080d47127521fcc3fa87e1110e229c11588c717f503fe5af891f165e2d3c30c865d0c1503b60e7812d031a17a42dd95130936220c1df83bb067e0e4406c8b59169a425459740d9948e0c943ee87e90fde0dec5b493571711033ea508b4b180e2e3c0c18b6717022bfc85140cb84ae1c64ae240b18d5a1cac05486b5014e035414a9335015e595c2f790db23260f2c065810b2e86126c22e85bb01624f044f183b512e6031413689068163126c22286ad0d6a0f2c05883b50cfa56ac35c80ce81a34664801816b23f9033e0678183205a34c2067c0cf1a6234846368d9f068648ea067d3190c6102c63c980b08197029c05786ad23260f2c1df9217021a121ca5180d10d05029eb2b85ef21b61ab48c98a4b01d65b8c05380cb13124d4c2f382f1244635a402f80cf01a303443938525122d03463939260819f4f2c02392f929ca073400f8d02819b07f4a1789508197436c2f79657149603acb7194a681631cf49119638814f029c05240a99506330a052c3cb014a40b409d40a7a1b617bcb2b80eb14965b8c356814f26a5029635686b50e560f2c5a58c0717fe2d9c31e886b171d019622683af0d6a35cc7c28f7525c60b842f78cce80bf0f2c11a80b70d6a35cc14392e323863ddc22c85ef12d2262c82a82c680a7099c89c915504d23e9a026c495059a53ca01fc5a708e10016253847b0856001201dc4bb115d004e3218e448023126c9ff87ae80030004901400f828a050408f8524801b04645d8400b8b2641fa002c0f309b60292000c00520260004042400580de05d40c08899228649b408c947d001601bc0c0926d001a49bc0ba91431132046407a9267002247cc0098005028a143c2918a1f24ca53c401d83c30282586402790c3036e3134403847b24d211cc3b2926a800b07a40d980e501b249bc0ec811901ea2ec40af806f29e2)))) (q (q (ReplayFast.packedGroup 6 0x393406c427d84f646b20edd65d1a3a076c8e58cbd1832346c5ae82fd123e09f4949833f19a201e433c8d15213a3d7c472427d83b6597468e8c191a362d7448f81a513de47a20edc1db1832346c5ae891f1a2e186c13e81a50d862214437909f194909f6b2e8d1d239632f44aa871321f60e8406a80a70775076e5ae8d1b123e597468e8c190d721aec68b87190cf21ce468a89ef034a0e8450041118d8a1c647b4811083735aec68b409f8e5a50ac0d194e708160e2a04ec44b03225b24a6d93ab03ae1f8c3ee87e5110e4d243f787a125be16c4a6481c10dc213dc27c827d04fe027c04e8689096e4dfa078c22b0c320c6413d93a71ed626f43f187dd00861f3c44387ef125656a4345868f287e03c40dc847905be12c40ed938a817b4ce43a38d992cc238ec1a19001017a47748d58c410c62275499c966123ba46ac18c87192b1a0fc41c887351b320fcc3f593571e26260c98484050fba1fbca5b83790c6209dc314887b0d5a5334531872b160d1016b30955917ed0fceb3091dd23560c643ef87f1297a52dc1bc8f3f0c6209dca0f43f1acc256347a5933923ba46ac38c87390d8a18c46208bf687bb264446643db8e8e06921ebc8d31fc652da1cdc047010a57548f5432793be4e9a102c2fd044a277cb1e4203845218fc4ba832681db092407641a58406069433c8cb11bb637745c5820503490bfe8b0872722f1069610182ff196237646dd8ddd034a20ec618822b10261ef45c5807924f90db606c83eb11f50d4e114830104ea27ac3de42ff9b7637646e38cb11a5e2e2c169c3e70452163c687420384063772102c2031a5e0d0c80095231861080e3a08dde836f45a47e241a5868a34ba0cec4fd0b8a122c8854065a9ee1674849402580ca4e0c1698f67040a00940a58352804b0b4c06f8025161a052c06f806527060d8c1698f6704060db47b98664804b06749718024833b0e6c169820301be01949c186cd0faa052c46c82ff034a03ac0db836303390bfe28182d301be052c01285d900ca1e4c1c889e70ada4e0c35c89d507960bfc5868949226a36c41eb822b1c7d0f5e18c88a70fba1fbca5b8eff113a3c8a17fcadf15d22cb45668b2b164a2acc17f822b08ad0e6e06f814b06e50096012949300ca0b4c38c8e8d01be4fea012c0650faa17644ea80250f261c64169814b03ca1de41a9950b1d1a3f347b3820301be302c1b18b0d28363dca169c20300ca1c64b04967f02961764169839b091237da1cdc06504064e0c36685d913aa1e4c3ea88d9004a079462742d393ce524c2ec89b701be1682101c0652706080c7b38145040b1c0c27e86648407080c06f89e702960e6cb3f820509fa1682101c5d915f6019438c814b136e170c1018144840b01949c186cd0bb227543c9871902962364b8781e50ef227dc541820481bf236403287d527061b3406f80eb13ce268c9f286ff0e3259fc4fb81091f9a23c439382d307a305143c242d380ca4e0c06f88d90e321b34b3f89f70faa17644ea802502960d94101c1a3203d06de085967e81bf01942ec879303ca170c2ed97390dfe1cca032c6810bb259fc1f9849101be23644c489e713c606dc075810900ca1bfc4d1871311e207ae3938784836f07944c6973880cb59fc1f986f10d32019206fc5d92cfe2bec0db82d303d6080c0a280df143d080e0db820309fa0512101c2d30d3206dc7b382030dfe1c4c37e420384060b4c2ec85bf0d2606dcb3f81eb0c7623640d2802127d6052c34c8afb07b60504a5f80a4840717640a582d30d324f0491c873d0de65c3ca85959d04060292169d67f13ce0b4c27080650de61ba43fd42d3836e59fc1699239097e0192169d67f0bb21bcc2df8205ac32487a032c0650d9e48e20dbc9e72cfe052c2ec81b70de61ba4389927f0b7e12e43fd8f77040a0b4c9fa84e685a759fc2ec86f30b7e12e4398973d099508160a586ab138202920dbc5d900ca48e40db85bf0dba1a4c3969427040906de2ec873b029606dc0f281a30ef106de376923900ca17642e186dd0d261cb20d8c745127d06a672b8db318923104664419d961a4ec48aa414b836e06742ec8d2713ce59fc0d883d127824f4c91c8a570e7a1bcc1d284df0b7e06a40a595b1005a0b4ca84959d164e16821e8c1b12cfe06dc69385d907a2034cad883d713aa0b4c01243d78bb206c469383d101a627f406a81b70d9e1a4c4f39485284e3e421e8c5d9033a06dc26f89e32c7259fc0ce82e7280d06c6b3f85d907a20eec39d873d05ce042c0d843d1acfe06dc0ce85d909be042c1df83d127820dba1e8c3d111b20e8c0db85d9074a313c0ce84df2b623f34693873107ae0f6ca428e670d2610621edd67f13ce176486785a11f2236d490f43d7acfe06740db84df020a072c1e885bd0bb256c47e683650dfe4f942b786fd003a3ef21e8d67f033a06dc26f89e70bb2042c1df89b7292650a20dbc19d0bb2349c07480d701ce59fc25c84e1097e06dc4fe419d8bb2349c1eb819d07b616fc1e884b92cfd0f462ec8d2707ae06741ed85bf11b20fc41ee89c10dd2019491c8ac70d3a0c24b3f81050f8506761eb85d911b2183c0ce83f313160efc9f785d9080a236430783d7033a0f441d18d2707e6313c4c583bf276610541b74419a85e11aa20ac6ff27ca41e2202cad711b2176430783d7033a0fcc4c583bf09fa) (q (ReplayFast.packedGroup 6 0x2dfc5b294310fba210c24483fb107608d2244c4792dae2f840a58bf529d259dc5f54479829611e4243d4a1181111de5bf814b17a62d945fa858714c211dc5f0447988f22f845e9814b17ea01b42c18b650e262dfc94f859f20d111e60a58bf500da121c0fa84791545121e243806c88f32f4c0a58bf50e962e742c18478890f2f4c5b2813702962fd42c1912f08ea41f223ccb7f08ef2d9418b847517a604dc0a58bf52d4e52ac5f583e300be185223ac3f116fd118e5ce814b290d11760a594a0824b51a49e9859b0bbe049430844598dda352a133d0d504cd115e1a1900086ab0d5471c4127824e3ef2229cf5925a91146aea94e4889f408c762444d8cee36c2205c0251d210e0e091815e82b30564695436783ca30a21a3c06f21ed0c2e08c8594860b349c2d7430380b24e920f8c13909e606442eb94dd29b500160208004829700f45ce814b03e2268c50c8bd317c22d945308b7e83e300f41b4414b8e8a302205fc59d0c1a184ca86973920ae489c7f58984807b00f460490d916ca052c5e9902d17fa4b2c05f403d807a0c1418181f0860b16745e98b6502960bee1a28b7e83e300f448889ad067e2d940a58bd300eb183430984bd2e5226b4392939f065a04f4a13807509fa07c418281c483e3184c56b9699280e580a03ad427027e04f44d687250c1a184c25e86ff0a4a51ec3238895142a071418589bb07060eea01ecb65004a0bec01e812d154605145bf834512da1f743f48317068e2f849ab871102ae0cf416d859d0e3e0eb42fb890b17d613d403a85af171901d61a2896d0fba4d240c896c90bae16cc0f880750e990d1e55182fb007a04b40a28b7f068a25b43f287a10b3a586437f89110e2e13ec6538acf14ee17544a181410bba2fac843802d18662bbc0c88b8c8297052c2058c088297052c1a3830386062dfa1a3c71f05f5052e2878f9502960d1c551414b8a1e3e5436d844d0e4222a441c8851180a052c5f58ed306ce17247328bc2889b102c604902d06be2ff2205cb7f062e143c9eb8be10606051401e42fb88162f4c604874529422e74ad782fa88172a8c5b28131181243643a187450b1a2fd45ce82fb1efe052c5c6908317d50bee60490d917c2160417d812d16ca2dfc9b0896c85f73024551902d17fa1c045f08c0916fe055c86c8b6506de04c487a970902c223bc6e0403d96fe2a8c17d8b6517c20d1418b897102621f743f287e90f4220fc9ab912707222f4c2ce900f29ee14b437d8beb007a06340c8838917190bee4b383f117a60ddc5b2896d0fca20fc17d8beb26b2162c11643038606073c0e4804710461e149d6832c860704b414f8bd308163024181858d107e4d640128bea881704b42cd861305f6183425e8beb0b92509c279822d038a162c0c68a36853f1c0c2cb8acf0bc20a7c4d6937b28f60dbc38b94271ffe191c72943f1868a2d92181c7e52dba2d9213ec3f12c022f2c18c8303196a580413e96011cda5bf41e58bd110d62f32181d60106060fc6b00822d0afe2f2c5da84d10e862f54297859f16e2055c389929f09ca477a181cbcb107609f63a18bd4845b2d4c20582c5045a2e0c30f844d1766037c5d4822d1706102c1628713018a549ca4283cb166e01b42728b6d253e1aac5d084d502ae2ebc974827c81bf0fc45d980df018a2d4c316822d1706102c1629601174612b42ce8b910c1a0f2c181444dac022e8a116c40b058a2d4c5d98b6d045a509c2188ba1018a037c33c86ab174e2eb4b758977175d08b65d4844d16da102c1628b5307e22ecc06289e30b924d141168ba2889b0e8487344318796031220cc59b08fd102e205879c882b52241dd440b93462eca1f8c79d15222ecc06f8ba70c5a0fc450c8ba3026654745d992ff0ada4a4c5a9908317050fc60628a9117662d4c5b6867912e22eb43ee8bb301be2e9c42187e90e1e0c5c19f89a3058a13d40ab935728760cf41c8865313c617242a042dfa1aa3e34b05427f85de3fa480d817902de3e8c9dc8fbe8373346c0bdc1b903b605ec58e891e82f705ec0dcc7411a3905ee0bd8d1504fe076c16f862719c203643808ca507e219e40dc8d1704aa334438e84e516ba21e434a824907ca20e422592752656342499386432a9a33f213fc1db02f6549c68a41b982f634546528679037105ee65286350c3240b468e86ff02f633f413f8ce10e264a7c0ab8cd10e3a13941f3857f16c6477c8e6806f0e4e1ed40b341b983722d720bdd02d1a3a186431a8cd105be338438e84e507ce568443988191056102c06c84012402497c221817b08a5102e670859912465a8468442df8dfe09fe97081db84fe076c16f84058c4619fa1f8ca011a350b7e5ae82df19a10ede7b182ef076d0b7e60c8d1b05fa09fc68b81db2cba347420283f1213a1aac06186a105be1c9c652901d2baa092403c901120364c6c93c42df83b610141f8909d203a0b7c000834f19490b7e13f82df1a2d101613f8d1703b608d49b786ab21f20824202931b25f63294124864b0dad101660c8d1b05fa09fc68b8ca52742092403c901087e309fc0ed840507e2407433f440584fe345c6528f632912092403c8ffc87e74fe480143f19832346c17e827f1a2e48c416fc249194909feb2e8d1d19a219e468d8b5d18320bf46528b5d069e01e45ae81db1832345484e82750f7a21b44d889b519c2) (ReplayFast.packedGroup 6 0x3b6229bc82326f6056c35281c68a6704648648e4489ef4bfc1da92611eba547c44b832c830b13dc32891f9030a19fa285c3b5014e03547274185934606e432883cb05ee48043a381850a16339a288cf5d2a3d142e03684e509a24a02284c61303924e7c27cc823065913de32891f919420924328867f058a509c323921704be1dec89444db82ae1366209857f16a24754b869174899744ec89f84372279131e12483430001097e9bc9015087610d49394253884a109c0188252848b0914000925104be40fa1cac343072912e617e8066876f09241a183b700010f661ec8420896f56f448f44b5844a31ca259c84706f616ac4254263a4c201ac4b784b302d25552035c06b285a09a41319132896725bcb0e44b18cce510c9e044afa5fe020449093c085cf0b9c90e44a9845a01b417e9680822f045c81d44a58f120622249c34f04921c9c000448d8492357a1e2c4fb1285093e848920f23b246e20e9c0470659044e0e9808d0226477c7e891db094a093a089c1d3011a01840b5811320c241741e28f7888f347fc7f3817d223d0e5e16b822c84cb09948c5436d9abe0e5c6c88d5108f20db21cbcd511abe19e46cb84e509a60bdc1cb4489abaa020ca7143eda0c2020c17f43979aa22ddc03c8d7b277e15fc966824b20c10db61f3863f10ea1f9c1b68ad509120e5a1b6c4931abe123406c83ed0c7e21cc41f836d1aa1123631a867f1b2e124c6af848d0c6a1c546a8888d09ca134c6bd8b77242e15fcb434493891a1bfc6618e370926364c38a8729067e51b4b7e8d94892738dc246861725cd12362498b771aa201e424484a90e4e1232254d3f10f7a09d417a8f928927285c6a087271aa21bfc246832b0fc621c4a8095750c7e364c6ca83e70d8a27046af8d970d823092246c7130dfe04b409b80d926d2354494f848d034a18f49498d5f09ca365c50b84d3249e4e840b3448d9aa20c6424487db28da0f9c6ca96fd1abd12261ad8b7688f308a45bb44778e8e06e2235c72d08cf0afc3c6402980520064119445dacca11aa224c6171a1e08a44bc4447801e14b2208cfab22da10f48b743f182720a36114832b08220a343f2419d834606721e0c74701b10c2e2c8858b01b10bee53c8133026e2a2210acb0507ce0fac57e813119b907de951867e838741848ef816505fd004e02b96190282004caf540739512009454c88c3118a2a4c116859d008a134c0e183931b362a7454b86f309fe14042bf8729298e0cfc03995eb03ee335c8309179284a05948ef41f78b3a5ce47f5832c80e715fc1f3859d0a5a4b24827812d283a0c2c449876500ee01cc3eb90e1239e495496380a302a2088c22493d8838701140128a99152608b42ce87030386149429696370de61bdc37d8083001e507454b8729003a288cadd80550afe19e454386ab0ba63eec14b897b2181070e2ce83e32b5e183454b85c90cf215fc27a8a9f208657bc9af41bd8e8e01120cec19d29f5027e5b08413174a2d32022cb7f090e06f45a4809f154601145b2814b17ea05142fe897103862f843f180a10b3213ec4388bc3042a14946de8bfc837b027c551814b17ea07d45b282fb16ca027c551814b17ea0114096874318122dfc4b687e50f4206f40a2818d08c62dfc389809f154601145b2814b17ea3db42fe8be114a6166427d8beb128606442b48b8d03ee0e847c193530cce43ea04fc463090e11dc24380f1171a027c4798c0107422d945bf83170e261bfc022814b027e521423389c10d56111c5a48bfd033608ac30b8df30b324b9a04fc48701e22e34214814b07c2027c3399484813f01140788b8d090e24440a583e10e2625a437c831f07822ff437d8c052c92027c5e18bd3219e1d84b38891b17d50f06a9386b32a3e57f432740f182962fd44338b7f16ca0dd404f8045025a052c5fa834501621f743f4874318121bfc078903317c21c5c23b94852c6e5c8432395ea81e3052c5fa837516ca0114096834501621d0c60486ff0fc6221c04f8bc312220e4423b94852d6e4d4c35c80f11692270498e8c0517fa281c2258beb0e121c1c5f0898b078103c61ba8b65008a04b41a280b107221f8c438809f178603c460286ab117a2ff460092ed045903c61c8814b17ea0dd45b28045025a0d1405887431812278c2e493530d721f7442187e3110e027c5e186851fb609ec37092e526662fac3848be0813f01140968b6502962fd404f8b8d16fe0d1405887e30fba221c3f7874318121d2c5ce96fd01e230145e983f1072220ec1e59353169223545fe43f196ca5bf46028319296e3db45a440f182962fd43a18c090a1e11da04fc14b19860f2c37f8bfd205a3022022c3f108c6011407884790e06052c22e8c090e260e8404f8df303360722243c45d18110fc623c814b2dae121a078c14b090e2a8c23c8b7f2dae2d940a58bf50bfa2f82022c14b17ea01145e1845d181211e40788beb29de01b426884e529f22f845bf92d307e2055c23ac727238103c60a58bf508f211746048b8d08ea2a8cb6b8be10b9603c45bf96d90a2d11d60a58bf516ca11d48ce40f1845a052c2c88bf4808b2e345bf845d18120fc42448479008a2ff45bf83f12dae2f845b28703121e242c246815725c24a7ca428b49130e43b407893f6891b2ff423c8b7f07e22d94379852b10760f8c4c387da8913087423c845d1812))) (q (ReplayFast.packedGroup 6 0x3c97f833f006601340558c20809b4bfc19f8b1d1b0204a419587e310e255d402641298452013698e8d7c80674bfc1628079001e0cfc124831712e250f43f1822910fa00cc58e931d1e2e5aec78c4033862e0b1403c8249287a08940f48c79284e41643558c76801f0b1400492ff067e35fc03c803312ba003a025c1f52389003e16292ff1a0200245888d7f00960cfc03c80330262003c2938fb32d1643a2007d2ff1a0200246bf8eb105a63c5418b8079067e003c02b8141263a3ac46808b111fba31d4950822501423e22007c079147234040078525003a207c0be8f1e80974bfc19f80091afe0b1403c80331a022c444b887e310e2012c026800f00aa07da026cd01162204c419f83e307f63c543eb883b18e9012e680852d07c60fec41d8f1513ba31d2019cd01162225c43f2875d02620b140a28ed70b163ecc0c5939f03ea184c7864009809a012c175800910761bfc38b8679242e2344019958720e6509c22181e507da28242b184fb0252101c2188cc3073a27dc16b43eda5fe19e490b83b511a208d4337932e8067141caf093132ddd002633c82eb2dfa20ec97f82350aa6485c37f83bb27aa4f8420c815b006600741f69637028e073c0048f9d2bc60fd21f6c71720e619e420394e107da0f12221d6910396125cb1b43f5abae0cb2019c71720e64f5437f841907ea46fc01996912dc2110c19089a31985110e7dc850328691066016801b0a0e57847dc8af72626072441188f685d70bac20c801b0e2e1bfcb7786612646391419644198cf210644d184e505d64bfcac39065242e110cb46832c88870ed43e38fd8883319e483284150832139433c8401018a0b5c1f6c66726a50bae41182eb0e2e1bfc14092c4872b01e406242eb8cf2419420086ff0dee1be433090311f720bac0e384e5008e0a7e16b80c48503048c7c0427f808e073a101c823039106869ea82788097012c02681a125fe0cfc0e1867f05ee080c0368da31df23b2c2c596948407012c026867f05ee070c0d089a30e8e080a138c4d715e9080e97f833f1d823a2427280d909a601e409b830b07d9070e1e5867e83434bfc19f82031a46335433f807905ee33cc2c583cb19c6134c1f28443102a209441c92cf1302144c28d84451a1a13bc09685eb0b8a524c0d0815b242e13940e142038cf2080c0368d1f00f209c4832840119ee200c2c59217209d09c668f806d0dfe09fc2c5859104e233da13fd21725c208d44c3900a84e306e414f94e08407268c23b4185862e08120bec20518e90136162804d2dfa485c0be94270d6a1ac411a8079030a164480581e9015233fa0f4c229096906160dc8d7b1e1e40bc785417da84e013430985890c1a561c35881c50cfe079ca4c89f6809b4bfc392817d0c261624a138a15038a01341dd811b0742102a0bec04b25fe05f433c92ff242e1394162833f042e01e40c28f1103723c2c75683e709a641847e781691af60c5c10141858b22418426b84d11d6905f627282c5067e340478f8d7f1d6219fc7868079062e134c2c8820520c231d4359813a8097194433f9523009619440be968b0cfe0f2c0c294c7284e285427c8649265d061697f86510cfe0f2c02582c5030a01e419f84e503d230846388c5f049216442ae41e9844a07a4124878b2ab107a66c187471af505f602582c525fe061403c833f02fa149c0f480ab0a7204dc22b8d6a83d3149c16286510dfe308463282490b1604dc8a687252d8105f602582c525fe061403c8651067e04b404180ab18420c5c124827f287a08a463983cb25fe0cfc23f8c79058a31742698c7109ca16441f640ab844a0cac3f187bf04e209d412482fd1b05012e0c286510e2e19fc17b81e9072a089402583cb0156433c4a1828126964dec2b240ab8a321bfc32887172d8219fc0558e7d0ace159437e934b079e4dbca1780c307c102ae41181c7008e02ac1dd8897254201ac23c817924c102ae9ea81030a6d01460be8f8a809707a432885050502014402592ff0e2e19fc28185070df61bdc17b86ff09f202ac0418fc3028e5a3400e81cb0fda548499740ab8ca214141408051009619fc1e585030a0e02ac28cc2eb0c1913e617794a885d7177402640ab83a65172026c613284e073c27380ab00990a0607393d50846414a028c5070aae056c9ea90528097194438b867f0796140c28386fb0dee0bdc37f86ab05d6012c991947901860cb486f82808097194433f804b0c9e575427c96748097012c028899706590bae35587170dfe3f0c88b864e83d34bfc0f483b52b0e15020f4c6510cfe146417b862721720bac53d81e885d71acc2828507045e2ca401941e98ca21c5c33f82f70a32189c12a86b302761bfc17585650ad207a41dd4569a6f6056c09186fd0c8a1566930806b08ab05e422a42eba172194438b867f0a320bdc31385f10d6601c417589bf14960eea1cac3950ca219fc17b855913464bd22aed28120c20bbc20a455980f24bfc33f82f7067e162c09b83cb0ab2183430985dd298e106450a88d109ce0414b0282ef265d15662728c5f07d90e56328867f05ee01b46258c1f04920e543f1887d2d760d7c62b4395a5fe04dc60f867f067e0e549d5821d185e21fc2188509189213941f08c512c7e40742c392808aab452c0019147209245122a9d5ed067515063d696b718a514e609681370a4e) (q (ReplayFast.packedGroup 6 0x35400e81b585860eec35783a1053105be00486ff001e1c540198129028a08a40da808526464e84069801b227e447c0ad816e836b002400780330e2a08a405486ff0cf204a40a290731f423eccaa98fab036a3eb406241b5a5fe1bfc38a80a9009604a40a28229067e4fc43de82750cce1b4c7db404b81521c5433c86ff0252012a0c2c12d0a4d04a627d94e1078a395405dc66102ed012e114814506ee012c40184011f564e8489d404b81764bfc19f806d06ee08a49f88789028a1bfc1f58b0b1aea012c81794231dfa531c4e0973081770ddc97f833f0fae08a437f832b0fc621c4497872c815319e41ca4033858a01e401980bb0152003c33c800925fe0cfc0da823504520b140f08fa1026204a4589818515550786aea824b273e2574a63891724ae49542159258836b20ec004803301761bfc4e082c525fe0cfc0da8619205e04a42d241b59b020b4c75940bb815200cc00782c50cf2002497f833f161e35f478c8079026225c418b87e30fca0814414875d18e6012c78586791e320b1437f94c713823ecc78b858b10763b5475794ef0a5a134c1588f02815300cc00782c50cf2002497f833f2c3202a4af58079017635f478c8317040a20ec63940bb801e19e401982c5001201e444980832e1a08a449e40a98012003c33c88930106586416280bb00f202a205dd2ff00120514a7d800f025a00cc1628679067e07a41148b0f1afa28cc51a8f0312e22c743f28f170eba20ec0258eaf1e1602741828dd08153402c802842d086e401ca1b90088067003c1628679001233fc03c80332e1a58640a28083112602ec0da80a9127906d6a7d8cfb163a247c41d8cdf08de280a05dc009001e19e4019889301060514b0c8cff058a01e44a795eb0176164417081b88177402c41d80a8806700cc00782c500f219e467f80bb19d6162c1f58fb32baa45ba05dd2190a5a02e6aea832c8067002455f82c5025a04cc67580b92baa011c042824b006502e60968009157e04cc6758071a4320cb2028d7092e52278a026c15f05aa006c9f9403184b2215445c400f80121bfc0078717009a04b401880512742001ca71879515da025c124912904be12eca3b898f26de01c4866409783c22b4409b8ab480a3014404b80b9057e509a05cc03100a2011c05c409780a2011c0188097017311549304097808e040c05c801b012e4f540ad4097825a0cb2028c12d00a25224196809725fe01441da8717104602ec1c583890df6048c50483f52a8102ee02880970e2e06d433f87170dfe4f540ad85070dfa1904396409780a24bfc38b867f060e0ed4191405180a2529433f4051806204b4028809704c6021499180d5003a580c148409788321bfc38b803100a202ec4118097005a006c01781232c16101461940bb825a06d4117802d003600bc283824f05220a5c9918aa915da03a493084230dfa15cc3118435085a2c147ad93d080a300c409680bb045e04b400d932324c2093c0288aa8849f141c293422f82b6034c0428558836b1bec091942f05d628220b4c38d13a20e2a05dc12d0e2e02ec55490c102d21eca05dc4fb29c6159c8ca8564806304b412c885504aa3d6412b8f63003a00b401880d501ca03a499180bb02b6114c46489f1155101368fc804c817702e49c780ba809b003c38b80090dfe06d402683ed049e08bc16484311412159c091840688634e6c28384190e2e0fb419642c9845e1c5c1f6824f00d60b24196806b02b60394081867f263a0c3a164c10301261c5c00d8507017215841838774845f19fc97f871707da093c218822f076a1bfc23f86b3060e0b2425a87ad03ed141618589a6896b00b4b7781230886208c3118fae88ff4bfc38b83ed049e10c41da85530dfe4f540fb84430c46142a117d2ff076a154c38b83ed20ea1bfc33f8645088608bc9ea81f68887141c71644318e2e0fb4127806b0886158c2b086fb0861110e38b83ed0cfe110c95094670659110e38b864520ea1bfc85c952f045d10c637f8717080e141c20cc8970775101e50494411eb909ce3259446849f5224aea8047010a4c8c9d0939f01a6006c0ad824f04b6447c89f816f82de43b2026c00f0e2e00240d0827300990686b0c814508464d2c27d912a809b003c38b832d009a1bfc203815b01ce108c0d0898e880f00bc950842327c201aa1fac0d301ae4ff40ad42eba522056a0fbc15b065906d6007871700121bfc0fb82eb079e06d4299899a836b57540da42ebabaa1c5c1fa41f7801e1c5c00481f705d60fd60da83ed878a0512175d489008e020c9d0939f2282000c2aa82a3226507de0fb8273810a4c8c06b962883ef53d40fb947708464d2c0738273028a4decb8a4273a28a3e8c8a6914b2292453c0b985f921de26e441185a9221107deb0c81b59f4645340c0912082fb109451d95d280674e7c29480d3295a06d2007c2c5001e002403c8033025209240be95d5010a47b4a30939f01aa095c93b817902d2460a0bec12d02fa0954016818b82be0cb20bed01b02f23fa2094cca102622b4a055d14b229a10dc8a2403380664bfc1628079001e3284124833f0dfe013460a8f6119fe341417e82730f7621dcb5d9557123d013698e867e80670b1403c800f00124bfc19f803315a6092418b943d045208945878aab0d6604ec0269485028901367d9858b290a2c0a019c2c500f2) (ReplayFast.packedGroup 6 0x57c00d9130823f00240ab811f046a049e0de8ad716ed047e004804b02122b5c08941098c2600240ab814d02160414084851d15ae2cc2025c04b0011044e0ab814d04d658848ff93cb02c601fa07cd451213502ee3cb91ce809714bc0de922080671bfc97f83cb25c200cc11a9427001214bc10b96fd067e561c01d807f009602d405d871102ae466c8d780f9165e2cec5a18b47148e25b43f187dd10e21d5207cc20123224bfc14e82a12372426c1da9317092a050c24b848f11b63f44747917f239e0b6407c8039022502ee11a8b7d16d22cc4135827b247902d611e95330775012e004852f0dfe18f46618075179900ce97f8725006500ee096827f0a7500ce287800909e20f2c90b803b0066012a03fc23521fe44fc0ab826a8097485ca1380090a5e085cb7e86ff065a433c0a3802d023e0474722811b0c66072c9898495092e0e5a01dc6ff0796002429782170c7a330c5af8b790c1a14ec2e48068806702d40e783cb0cfe08b400f801b0a1e485c004852f0dfe015c258949900be0b5c03f969129060eea004c009006600ec02583cb17b5012e004803300765bf45ef8b5916e60c5c30c883b167a08ac973403b80124bfc0198b5900762f1c5b9833f00962eda035c1f5225d012e18b82c5026e0f942c594aa80774bfc004803316b22dcc18b833f0dfe00ecb7e8bdf07962f6cb6292e1167900ee97f8009045a011401d803316b20cfca42804b17b619e498e86ab17ba0bc459e8bdf0d76186c0968fdb05e62e22025c03300124bfc5db8b7316b20cfc1f3804b17be1abc52e8b3c8097002402280330c6a00ec34286b715ae1d1c5ec403b8076012c7e983fb0d621bdc171404b8066002401d8b5916e62a5c022874717b22edc98e8b3d13ce0c140508bd7119e2e2201dd2ff00120cfc0198b5916e62a5c098896d0fc621c40228bdb0cfe012c3eb95a50075012e00480330e8e2f6411688fd07ce0b845db403b967a29145ef4033801200cc01d806b001e012a054c74717c501ae0938045045a01ac1f5874713462fba035c22d0176012c03594e105f620ec5e68235167608ac265939f0151049e05d92ff009601aca7082fb067e45bc116858b179a1f5c41d8b3a81775754025806b065a012c38b806b29c202ae91592c480d71c5c37f814507da13ec29283fd017601aa025c1bd009501ae0d083ec8097268c97f806b0e2e08b433c804b067e036454d836d09ca42f4244813112da0c5c3f187dd10521fbc4918be301560f8ca7181a105ad02ae5dd8905090611f4b50809b23de11145f986a7288a069413b934680d7012c4d1839301b1012e4d18a9b16ee2eec4b887e5107e08b41f288fa807700cc004803b00964bfc035833f13462ddc18b861517c613cc52f822c80d701ac4d180d880d7419433c82f6809700ec0198009001e4bfcb7e833f13462fbc5bb8bf3062e5b1441d8b40807700240de40338012268c065400f8cf2070a004c6ff0012003c38a8679006600ec025806b29125754023808501064c8c9d08489273e0354069801d0036056ca8d89a30372480405583bb024e4a0c37e83810585049e37e83210702049c860864d154d02ae2818585018a193455e8c6f159501ae4d1806a81533e8489f818108f101ae03587150cf21bfc0dc80a91eba02ac333866f018a1644a7081288157282437d84fb04e6031405582d6815301ac38a867901521bdc330865f0cc628241279201025313dca4d40a9837201ac38a86790dfe02a406280790b223ecc2218a0909f60ddc26b906101574edc0fb40a9837201ac20f866f065a156c05480790b22498483393411ff217fc83040a980d60cb42ab81b9157207d4293920115da44ba035c7150cf21bfc0a283c51126107c337866100d603140dc80790b22498405493411596135c830406b8cc202ac0a2404b8e2a19e437f80c5158a01e4025806b028a0f1433080a90b2206e4055cca702ed02a60a286ff1c8a05047fc8ca703ea06e2035c6790096031403c806b01523eca035c5910b1606e44b38cf080970314a4495d5010a020c99193a109124e7c06a801d160a33c426593870b1602ac12d915a807700cc00786790012012c06280a900765224aea808501064c8c9d0939f01aa007426593870156096c8ad9157086e456201dc7150dfe00eca8d806b09f60cb4613817680d702a433c80c5028a01e47d989a3061500ee0548679018a1bfc4118f9b028a00ec035883b046a184c306946700360a040ef8663090a01e42bb8fa080d74bfc0548f9b0cf20cfc37f8145018a05a409494671eba48ac14088bb0cc60a140354129828a208c06294fd214e04a4283815b276e1d644d385fb0c0645ea0b4c14510460314330855b050253f40ad93b70a0a04a606c8d911e4e0c2cb4f403b8cf20314200803b09ca1044763907700f23ec201dc71520e619e437f803b0ab6519c2ee844311763d742738663021601aa01dc6ff0c225ce40ad8507024600ec85240a98cf204b4a708b0480974bfc0078715006619e4004833f0dfe08a4054804b025205140b78aed012e0c5c1028aa903c205e47ae81e907d604c41968823112e0eec17a82af064e05a456d41e98012003c019816f0e2a4bfc37f8129067e025c18b8229141905e697f8229067e025c18b820515520784805822902f23f9a0f0d489008e021499193a10276))))) (q (q (q (ReplayFast.packedGroup 6 0x1361e5895d002a00240258f6d046a03bc01a404b8afe15ec6a84039862e1c444894037808e01f4b0681ca806b0024297970d2c4100ce0ab83471fa100560048035009600cc97f80090a5e0cfc37f8015006e00e4096970d2c323db4035806509de509c4e081bf08de01cc034804d11ce2dd45b78b7d013a0c145b44073969a12dcac54069802a4bfc01c803700963db4035812d00120cfc9798073062e17f44b68be30fba13d43f480692cf64d5a039c15716b606e40fa96770f1e061a032c04b006e3db4019931d1b3500e602580090a5e48640258015001214bc01c8009009600545a6813100ca2de401b8f6d16de08b41f380b922dd01962978072806f005402580090a5e00dc90c8065169a04c403f80738cf22dec116817d14990196004852f0096005401b92190073055c87f9191065a06ec02381e2806f0054025803325fe0024297833f025a5c343fe9619111e00e4032871102ae466c1168083006e3f44328807701462cbc46f8b43062e17f44b69165044601ca051d2ff0012012c00a852f2e1a00cc3fe9619111e00e40328157233604b4116803701063f4403b86510e220cfc8c881f5014642745af8909062e25b410f807380e642ba051c015232207d41168077075a08ac11088e3037201cc8d382e904a246bc07b91b880e74bfc1168015001214bc8c8858903de10844fa840f1162571c16d91b9076a471a032c0330012012c00a852f2e1a1ff4b0c888f007209ac0419620807304b42978679254608b42128a7100722dbc5988e5b16f500e6297815709b65c9c84d4015806600242978a8b02ae0054096970d0ffa0194447919b0aee19e401c8a9e80cb00cc0328a9b00122a2c00a812d1512012c7b6806b153213d42e5806880d700ccb0c804b0dfe346427e94fb138215e40d74065801200cc54581570a5e0054b86804b00d62a644bf806509fa53ec2e280731126466c2bb883b148a15c2039c3fb00e501ae00a812d00662a24545800909ea01361e48068802b4bfc0198a8915160c5c004804b0a5e53bc54c804d026a04bc00a8a9b21ae14b4b8e832c802b055c38888c5118614bc19f967709660dec42683cd0ebe4d5c19e82db040e00549bb824d0ca2194c5d2822c809b2a2c0ab852f21ae43fa025c033001214bc0a282fb0096465c0268a8b15122a6c54a8157268a43fc2e490ba809b012c004919700660bec0a2804d013e01ac5bb409f8bfa298406c404d80d606e2025c033001214bc025809f009a2d3454483c91145013697f80090a5e00cc025809f05f60cfc026883b14c22a2c89388410fce0cac1e5826a809b4bfc004852f0066012c04f82fb028a0cfc4ab9601106e1fa40268a8b151a055c18b935721fe0e4407c404d80124bfc29780330096027c4ab88410fce0bec0a2833f12da4f5c0588b6f062a01340e9800301422cc438983a1264a5924982842903ce275c429404d801214bc0af804d19a5027e17d8145251243fc028d7290c19012e01a80088067002401980358afe08b2019c0090a5e00cc01a86790096085c90b822d290a0114028815716f6104c3a380bf16ed01467e88b5123aa10bc32391ce809700d433c8033001201440258b4d16c22d5c0ab852f045a0f945a8841325864754993815e809700d433c80090096028c04f8bce814704b402592ff01462e1c004833f0a1209f2051c0a30742002429783bb017603e6a898383071102eea44853a814700d433c804b179e002404fc52f2512027a025d2ff001200d433c852f067e04dc9eb831716f6012c04fc4d90459012e00492ff12ae21043f3883d110e00d433c833f27ae0c5c5bd8a47062a04dc195821d00960d7c2c4804516fa0424334826680eb1c343888b7a80a300d433c8033001214bc5aa8b6f177e2ed409b803989b608b201ac03325fe0024297833f006a2d5401c968b2e12544cb8683830712149c5c29601176900e609392ff006600d45aa8317177a0024388811f2b0e0cfc37f803900a252144e08bc10c3201d41f1809f2baa14ea04fcbc10c3218dc888887509ea1f9c5dc93ab033a2e1203acb55062e002429794fb177212cc03a8bba80a32d5418b93d7176900e65de8b55046a2ce4115919a806f14bc26d809f0e162fe201ac0090a5e0144093811f03664bfc004833f075a464401a8391076a46e407d80a3006e466c05d80471fa200e415c91af0f8a03dc07ad0331c821faa01bc3ad25fe047c1da91b9006e0a6c0d993712726469c7e8803905a20b0407c4037853646e40d980d5015a426c05d919b1206469c16888b5008200dc8e795d51fa102ee84d91b9043a4e44a5a82c28147047c97f8035076a46e402281b3075a08d405d919b0146041484d937327220b3c8d382e9235d028e08f8045017600d4ac3803301463b742748c2b21c5028e08f92ff046a466c8c883b5237203ec01986ff075a18342c4872d03da24dc35b91af0d0a0f5201ac045023e0eec01a80bb0216028c08f83bb008a00d4ac380bb00664f84aad810b00724ca435b40bb846a466c30991df09aa427201ac3bb061200d4051c0472796073a01ac11f07760c2401a829b2322471c0eb81b3075a3f4407a8039057e426c05187710f561d1c0fd4039865a047c0199485219e102405d4035806a4be47e88039006e466c15d909a824f047c004852f0066049c11a826b2336) (ReplayFast.packedGroup 6 0x1d1c163806c802f327c6798cdd19ee055c12484d523be5204940401380ca017c29284ff001214bc003800f002613944ae80568027004c02f852d027e561c52a80650a4a005c004852f042e001c00a84f900e22c74147803700b21372038c0170026017c292852d027e561c52a84f92bc6001c14480170026017c292852d027e561c52a84f92bc6521427f86f3001214bc10b8015006e02d41598fc901c50196009805f0a5a04fc2928017000e4bfc33c80c32a4e0f8419d8a5509f202d4af1405fa30e01940078fdf00bd019697f8009001e001c03280130cf201c472c8725032618acb9786ff00e61bec72a89cb079e5214aea8017002a14bc10b80e32a0e072c1da819b2dcd01ce88b83d31d0101c60098065001e19e40c9862b25fe57543928017001214bc10b8007002a1bfcb978fdf0642137488b89c500b1019697f95d50e4a005c00980090a5e085c00380150dfe28ec0719485076a191c26e805913820c1c727405981de42742bd8032802f51940098235219a557c00b85250a5a1bcc37d805912d200da02cc00f000e0024297867f09ca015e06284b105ad005e97f955f219a08d400986ff00b208e41078725002e4f340e7401380264e84009800f00ae0164325943880af004c97f86ff0e4a015c32280651c8a4f3a032c0090a5e14a4b45832c80af00242978013112601c2025c679084a4b02024c66f04a5004e0098015001214bc97f86ff0e26278c9e09649253e0ed43ec804b01c6575497f801313c60ed4004852f0e264a7c00a93c10fb21bfcb24804b01c614b4024844680970ccc33380cc8027002429792ff2e52001c007801309fe13f48f0804b076a5b9cb5b93530eae516c98e895d26aa1484196404b801214bc003801309fa3f5427f804b12064e1c02b87fd0a59012e004852f000e004c27e91e109fe14040078065279e012c296931d018d0196004852f28865ca400a805701c64f2c296405fa3f252649c34057801214bcb94800f002a5754a2180e323f219e4a4c8fdf270d012e11a93cf0c9614b2009c5270a4a003c37f87130025001e306805700960024297800f0c26162450a84e701aa001c08289d7263a1cd46cd867f08b20ba4a5740078096184c2c4800f09ce0354004852f21ae257402b83d9142a005402f867904ae038c95093cf000e14b202fc04b0b12003c37f80090a5e435c4ae805707b2285400a8d9b046a13f49f680e323f20c1451e96a280af012c284813f001e285456b960305f1012e007804b0c26162402b9565039d015e97f804b0b12184c306800f0dfe1cb450a8725038a0eec08d87352c06308a025c00f001214bc02581612e52034c07384e70c21014603c857f1f65012e0a294c7065900ee04b87950492055c8d391a32342423419891a4806b03bc0ab8077000601fc87985750546304a007c00f298e0024297800f00a220ec01d8035002a13741e580ef1f321cfc608400f801e020c00793150096003c02b8047001214bcb948035037215ec41d86ff0e265754228832f098619342fa8ab51a6616dc0ab891f2c62203c4cf91ae80af003c023804b001214bc0e6832f08a1003e004852f00965ca4196800925fe00d40dc857b0a5e012cb94883b002a1bfc00791e10e260f2c11a805719860cec053926123f24b74089884e80af08d4297972900e5003e00786ff00be330c02b405f907608d4004852f00965ca401a81b900e6005202bc03525fe06e4004852f00965ca4389833b107608d42bd80150dfe1cb402f972100ae1484245886126ce137401980ee8097002497f883b002a14bc02580cf00ca01f41e582350e26017c4f1873701020ed43ec80e280fb019402580090a5e033c4bf807c80ef2aa41138b0480cb012c01a81b9242e25fc041883b001214bc067857b284e1ac47d2807e8097019490b883b001201941e582350a5e085c00a804b09b901960048035037220ec00a852f00ca5c340a287fd111e4a8c04180738af613742bb80ef03ea446a032c009006a06e42bd852f00ca011ca3080730b961c4cb248ac123121932039d17d23c6058c9174065801214bc85d832c806b1bfc9708034809701940774035806a01cc9cf804b001214bc028807700fb0514196407780e600d402583cb00ee111c00c82e10cfd01de37f947a80e7184c01a404b801214bc01a805100760f2c30992170dfe0054396849500e6073a01dc3cb046900d641d803b006a012c00a80090a5e245c03e8077016202e489f80970f2a2bb4209824924ae094c91b40b9844a2aa48ad826904b63ecc8f3914c816319e4051857701de17f48b240a3a27e492455482fd06ed01de01a883b001214bca4493d500ed01f6004852f25424e840c5407782c20cb2035c5750af6036201dc0352a0a4bfc00a804b07960cfc00480350dfe330c297821700d604dc06c857b007501ae11a852f00d6245c89f406b844a08a48b28c0d2a5a31a201ac04b07961bfc02680090a5e5c3400a8917010620ec01a808300d50136a8f92e12541012e026804b0ffa01dc69a8055254501de026804b001214bcb86895d002a224c41d807389ba01ae11280ef1f3221fa034c0d5278d012e293852d07f620ec11a80090a5e5a2c4ae801500ca012c077913f23360594805404d809a149c29681cf092e4baa026c04d001214bc10b83cb12ba0054032cf990189)) (q (ReplayFast.packedGroup 6 0xe401b902d14d1015e0a2870302ed00ee3a08039807200ec4e187491509014606c81370371012ea6c828b063e0e2c1d483c680930094b33403b807200ea020c035064900ee01d803714d900ee0df803b14fe530c4448049009500ee0df803b126a1cb4045808f0e061c044b18a2714da01243e8892a807700ec46e808b011e29143578a2700921fdc02889a905160104396823f1ede258c0d3814902723dc2020c8dd011a02440458a4f297621643d1804080a30234047837d06362652024c03b11ba023404587a10083535c4b1403b807602240468091008201244b1805114fe29144e08a270dd6015c4d489270fee215ca5d8025149d015ea0586af05164282028c9630082015c53694c311161fe4493805080af4c74024c041126a012453f891512c6022c047822500ae1f2c1554057811a1fbc85a8051874226a2024c915126a0d7c536808f00920efc19f8a85128e258a024c35f14da023c0458935044e0bd415387cb0fde4d243e6886900820b941c8803b011a02441879407020618e430781cb0dc21b8c2e4837f0b6a26a40d18a4e8083258c01d808d01220094a348a4f147e13d402089a9269a249a020c995150a0224045891506b206fc49a8f770e5a1bbc4b4403b8076010401c8a4f12c60144048808d1de252ea020c03b14ca29040208a2f09ea000c2b6808d012216cc0dc88590ff2249c0d2897d0e2659242e485168083000c2b685990372036409b8a4880770234045803b0072258c02089a9124e1fdc3d0804911ba535c028c1bf00975214513404992c601044d489270fea221c41487cf0116023c01b8a6d1256530c49a8a7f09922844a608a84806f1c0401b4041874232a44ff8a3f008223740d1891b24fe29642f7838b0e72247434e8da68083258c046808b037e5214513813923e2535a01dca6500731bfc01bc1bf0e59009e00c8026806b00d40de8037068a07f401a833f0372284c5ac92ff02ae1c442b6859d045a2d5c278803916c219e45af803b108a14f42e48041107a21c4ad38fc1123d010601b8345006a07f40dc833f25fe16745ab822d00722d8433c8b5f1426299a01dc037068a00d419f81fd00722d8433c8b5f03724bfc2ce8b57045a15b443694eb2b4e2d54b7e891e80730cfc01b834503fa06e4509803516b24bfc2ce8b5709e208b42b6871102ae104c29f8845109220e443e966f16aa5bf448f8659008900de01a804524f600d401b81d903fa0cfc97f859d16e2284c3918b7b16e619e42788b792de6150c5be840d04d500de0fe80370082012201bc03b007207f43288037006a0cfc0ec804914264bfc2b68b69148e2dc45b9889d00ea104c89384f1043a20f441b88171086414429f861b0c2e05c45be8b79222a1102024c03525e5010619f8a18807700dc5b5833f252500e619f80392526048201cc1fd0dfe194401a833f0072284c0908a8b077e0ee410b82e529124af439680df0cfe225498e9407240d00e601a8a8b16d22ddc01a874701e100de5a68035867e04844948035006e0d3c0ec81fd0dfe0cfc0908035077e00e401d93c502160cfc09081fd077e0d3c1dc82e506b624ec61593c0807701e419f83b927720d3c1ad92ff2bea00ec0dc859b0b3a183c87890cf288657f47e5403b89ae32aa01cc10308d500de19f82030f0900d61a7835b03fa0cfc09092ff156a00d43c28f6500f200dc2cc859b012e06e40fa8f9e806f5c241dc403583fa0cfc97f814501061ff42ce8035007200dc1164039867e0d841ad834f03722ad464c81f5284e4e241df82bd02fd00de01a833f01061664b86859d0a46586441d84e5240e4614a2196351cd61cda01ac5992e1a020c3fe859d111e05b401b8035045900de1ad834f03b62ad413581f50cf209540bf40358b325c34041859d067e148c78483bf26364f841ec920680675164009c5990025005e7a182491b2d004e0098e06802b470481d8173256d003e4a2902b071500269e182ca800f2c14554822705f5000e004852f000619e40038f5d02be4e840194007802e003c0e78003006e5224004852f28c2003c00b80070026245c33c8015007202c401a80a2807300dc04280d526460074a44800f036a04ea01bc0090a5e000c38a929f0067005c196400f802e002429780470316004c00380090a5e000c023800f09ca19e4200802f00ad005e004852f000e004c00189170cf2003c00a80830a22005cb46804f284e00b4a83938924c1005e00b8013000619e4004852f000e020c00784e50802012414f40178026000c33c851101060024297970d001e001c2728401122e00541a380331f2e413c6ae8d488007005c04180090a5e005c125939f2baa47e4003801300d65184023800f002a00dc01d800321fe45e48a6916f22ea0cd4045815502ae0544079847b0082129c1e18d630486091c9bf403784fe005e0098007001e005400492ff067e1c9433f8017006e03644ab8137106e1fa40258d5100723a22025c52f00a2433cb67804a806f4bfc0048015001e001c0098725002e14bc48b84e50dfe00dc3a3806d013e3e645d295130706153c4ec967528f100de0048015001e001c00984e50a5e245c01b8d552d12368a01bc00f002600243a3806d1aea359c105843e802f14bc48b84e50dfe06e400b8059006e326c64e8cab09ae10fa02cccd51a4609c4b4340378a5e) (q (ReplayFast.packedGroup 6 0x4ce3ea83a1212e57b44ad412b93160c24095412f8faa526438c84e313ee04ae2f28752825322b42384127957604cc66e41219762474208fc11f1c421d2478f411f8242047c240412197ba0b140908f151a0235fc81782d31e3a5bf4758412197ba00d4001856d1a020b140908f0d004a16747828ed71e3e04dc03c8d7f21060c5c1028dd302a631d2090c7471e3d047e3a08f1e8227047c70981131c2e24e470c811f1c2634ec65b8b9308ae548c61c411fa21e385c1e08e171bda19e470880351a7632dc18b8b93023e30e4b62894705a6385413b86571bfd047e33c8b931c22392c70a8cb7205e34ea089ce11006a34ec65b895f172504263888157006a1fa442193572cf614f207dc52f058d03e69d095d50c9d03de358953481eb24b467c90e51aee3c0407a8db50902115c5ea40f599f243946bb831727a61ae4a348391004a3b9c7bf8dcf053628a477f84a3296e19d43fa861b110e120497287c71fea3aaa007c71b2cda58c41d089ff07c23e0c2f981ab139e003a079c035188102763808350806f00dc04e40f1806e04aa076c0370ea1038e01b881a81bf3b3c631827b1b95033eb2a8cc0819b06943a191aa818f178c42940bf8fde4d240c88d59299102e611284b8816307940f389e281531c9c483408d8e9200f203ec07d013e01d4058803c80430084570407d813e0d5c70383690b3a19e48fc808d01764af42b68713253e02a403e80be81532d6c05c8ca2813f01d405d8003134615b404f8d0b19f619e45ad8d0d0826328c8fc8ba501d9027e001859d134601d404f8edf026e01d47818035000615b405d8be500f2361c18b81570151027e01a8003017619e495e809f017f35b45ba8d891af204dc03c84130e4e457c0419036813f02ec95e80350ada1c4c94f91f900fa1c9c046407d862e1c440ab807d026e13c4b038789108a062429f807908262f9a03ecbc91dc2092420991a2807b02ec68880351b1a0c5c03e809f000600f44d1856d0b3a01e47838ee502ae04dc054d6070949027e6c68d111c0e166c2ce8f0714c23b9203ecf2b1b1a01d47978d110e2602ec5f5807900fa3c1c94f81570bfa2c5c1e5921709ca157c7e7407d80ea3cbc6888d8d062e004c77280351a2202ec05f83e507963aea03ac07500fa344405480bb013e3b942c589af0452011205fc58b2cc502a61a08d8c80fb1d2403ac09f0c6a01d405480c7019a01f40638b3f01760fac31f88750f8202fc60b82fd006a5bea066c075013e031c05d8e0d197630f44da88750fce343c69f40c7972e2f245ad80bf800615b405d8b3f006a26ba054c075013e02ec6888ee518fe0fac4ee88750fce3634aac804480eb027c05d80751a223b9471780031b1a15b40228229068626ba03ac075172e027c5e48b7501761d1c1f5809f0c6a2f8c01a80030e26268c94f883b0802227c0ab8bd680eb02ec04f86350e2601d46768cbb006a0fac3a38003194606e44d1929f107633ec200891880eb18d405d8075045202a401a80bb0452000c2b689ae81532daca6a40a78b3a000a04fc0cd013e029c001859d08ed029e04f80a70199027e05f809f019a286405440bf81c60da204fc0350176033431a822900f20d4c04f859d2b5e531c0018e1b0afe402c05f80c71c05027e05d80cd006a01e41a982290c6a1c4c009929f013e38a41b48e1b1a7e135c077815727423f1204fc71300264a7c05d8079006a1bfc06f80e3013e03bc9d082351126033c0b340efa49e4e7c80140e38e4e000a06fc0bb09ae3ae46c2831725c2081463e40cf9eda1392066c0cd006a1664783859d1e5636348968157019e13942af8474819f344418b80351eda31fcb6296fd1e6903360018e2f019a1d2c79540cd80063444066822908c50336ad78f07017615fc31a8beb298e01e480580bf1d76031e06383e7209d02fe7b68234817702ec03640b5816a1d2471840bb816a3a1205cc0ed1a1902d63a48df100061c9c6a7822d018a19e473f91f901d902c63a48e2a814f1d2465d40a38e8e38a204fc0030b3a485c81d9003284e139435a8234812f431c3d882a1247d024648f82291e9d023e79b8b2b1bce5b7c791408d9e0a35e45eb84c719f5022e38994b8810302045f640898e7a008430740819b1e0d0c689407f9a6e32cc1a18b8e80fb01d4676407783f2036203ac0750e823b9a03acd6d1cbe1bfc76f8343062e08a4a3682d31dc65014752407381ca0e7c0cd82790392072cb749551071501ae30780751bd20564035948500e6039c0cd81c480e701d46f4860f2b0e01ca03ac07500d6056203ac60d0b2e3c940ac803500ea0e4472087eb206636aa03ac60f0776042cac38af12916521457c894a80e70e8439e80212c0501c62d0860c80d73c0409b8f010c1a15b403583b9067e01c46f49083004a3ce2038cf0100d618342b680711e7236ac1dc833f2d3d01c60d1807480d701cc792860f2b0e01dc6f4839f073a27dc768806d2cde21043f3806b00e101de0ac839100e63c946d5803501e901d61b2969080e718342b68a771e0200d40ac89ed072201cc6f4908329b648d479c40738c1a05646d58a771e0200d42b690cb2d3e3ce2038c96d1b5501ae1ad848680cb009479f400f835a06ac00d800e80bf072c4f295b880b34e9c36f9590807733a456680a1183900e624b81cb039e046c5d840378076) (ReplayFast.packedGroup 6 0x268400d859d0a1a01bc01a80d50e261acc0bf960306d202d40028f87026e049a0d0c6b5073500162ce80050225067607589372d7d02b60af80ac82bb00d42ce8713253e0da40e840ada1fa02340568035008e16744d18025023e5b2c30785e3033a4c9c0ae819f8e4e07420cec03500421c4c054819d1f0606220cec021006a02a495e819d029b1c9c337826102990676333867f01861b3a08fc609020a438c27340ad808e1674389931d015a20ec040840101f6182427389890faa1b7207dc02113461c4cb65867f0faa183c6d680eb0f064d4ca4c83a706d2062490340ed81da202a024c0351c4a012470f8cb9023e38040ce8b95045203ec3de815f188a08d4186827500de48fc01094950e4e10f421d8231248e2674920411f99721d1c70e80491c3e008426983e7004a00f408f8e232b4a5664b50411f9c3e00841f3811f1876277443a87e7297a34f208fcb1d0339012671281a3023e044c5ca819f1c0232e40ce81a11c460124012803d0042112ca9183e518760c346228225253a192c922411f833e380465c81a11c46067471291d71c3a19e408f86bb0b3a0094306803d0b92235c73d888509de1b943f090c5201d067e358819e834f1aaca4241a38e8e38720d0c6ab033f509c0cece250e82389a0c9c025007904a68bb8128831745dc456404da2ee01320c4d1771be9061e8bb821a82ff45dc941417da2ee4c4a0bdd177237505e68bb860482ef45dc4784173a2ee4f120b8d177280905be8bb866482d345dcb9f4167a2ee5b020b2d1772a8d05468bb93cc827745dc1e940bba2ee4c3a04fd1770df902360018e06810345dc4e0407da2ee330a03ac26d0d0100a68bb802904661a0410689aa80bf45dc396403d807a0204046807d1c5100f601a809f00be01d401e808d02f63c9c04f8d85062e0084795931d18fa05945f1409f813e017a046c15100bd01f602f89a300f90206046805f8292017c0b48f311a2608a45f6405f8176226c79c917702ce3af40b48f3107ce02040b78a510e8e134c796911d0e5a017c1d0809b215a19cc09d960280bf059c75e81691e620f9c0408f3909a6447404d805e82df020468981691e62320411581671d7a02ec1f380351e72134c3eb911d025a026c0e74169a2ee23bc0b48f3902ce0204b34835f00be05bcb9c810506b905be6408dd71e6e09ec0b380811d7a02ec26996cb06ba03540818295250e0bf45f64169a31a226a0b3c3cb0d05058e269802081470fac01040818102028c44d8745010254c2051c0a30102381a051c0a30b3601f2051c163014600f479c40a38e92020405141638102310a0afd17725c103ee11480fa816b3e9c12595d5273e42a2040c0bb02c602d40af8f311b1e344c0408c8103fa0c5c29894bd2d8a12043f187dd1e6e1c6443887ef0d8a277439c83e707220e8475e8dd7082e195a040c163016a057c79880811b1e344c7b68ebd05a62fb2040c163016a057c7988b191a263b9c0408bed07e20fac05d415f816a058c6898d8f062e057c98e8c8101022fb4010816580f208120b1c74102bf02d40a48f38816b027c0a8800300ea36147938be30cf202d479441518e8e00f2092c439004103be3ff8b0c80db04dc9964021804201b4a1340c58ca20eda05ac65123f2124a036c06d016a03bc30e40b5804212b407780c50d5637e43588deb263a30dc036871f024a012401280b5089608b418684a9044a1924922412581de0f7a07dc03513d503be07d822d024a008407780c50d5601b46ab8c5708ae19e474c40ef824a03bc48f412580da04941ba8685004218b4062931d0d6208b40d48151193611dc01286790176525c66a415180420314116862d1882307c0a8867918a905463a3949718a2009405d412580da1a14010822d018a4c74358812502a210a41d0960326a619e491141519a5a32bc6178db315b202841ac4125a63a1a1409283e107b5049635880210e261a14001859b004a5a641628679017643ec36e84f51b6636fc2e4940e81f71acc06240ef8d56031206dc7b52a09033e06781b880430fe46fe802106be0312010cea1231a371466d862d00da031498e822d1882316a002c035018a166c1d680fb1f8e19fc3ea8a7d045204940108151060201e400290cd2742554c81a883b1005001680180ef008e57541258083217e492c92694030009008606286ff2792036ca44802102be493c1f99003095e10e4925415f857a1cb20a8c56d292a43349d084212aa64c42092d0b3046a0c3491f4109828a492c10a913881f73bd40628151179a03ec63482fd02923bdc00181091ae103ee6b880fb02a104269818bcd006a052477b808b0b361c9c76a929f02ae01e40db40fb99e20c5c98180251dbe2f3401a81491dee287404580030ada166c76a80c500f2055c27a810901f61e1c3ea9499026606240958b0507760e944f040fb82923bdc37f808b024a35c406280351de6052477b808b1daa446494f84130afe055c07d91bc816700d40598635018a057c1f5891f02c62a84584828c82c7247c1f8804482bf0fac48f8747163e0fc45f940b393920362025c093015a02cc025819f03360f1a0aac6ad0d8e08620a9c8430fd20c5c8f28157067a194c29f41518e92044a04bd0c7012e515c869414d828a011417d80351f5105261cc89f8828f04143d3413b8bc6022209ac3a50d0d)))) (q (q (ReplayFast.packedGroup 6 0x524566408f82922d9a043c149173d01ce0a48b148047052401183cb007101763188149123e01cc5958025007a02440fe813106561f749a4805d2b5e3c8c27a80871bce023c0c885c9273a18341c88da90ada1e4c38881530901021e0a495371c8e021c98e8c9500e62cac48f9631079636a40c6962b1d9d01760a4891f00e62cac0fe809102620cac3f2883f2a6e391c77f805d224e379c7bf8f228123052448f80912cd63252048d31d010f052401c8c07050e02440438f49029254dc723891f00e6041c6f38da9089212040998178820f0524012803d00e62cac48f8375274e01740c887e30fba56bc9ce88712692023c1c892290b920e1a043c5f70c6101760a48025007a247c0398b2b00ba3bfa039c631010e0f2c032802500e6022c083959f06ba06642054107829200947ab8065192a247c03980d32b72026c6d48359180d021e0a4807300ca00947ab87491c8e017c04386b68113009402f95b9015e1ada039c1491d6e05243188107007a247c54080652c620e847bf9603252601cc64a8da9031a3c8c044833f062e1724603963d0fba4d2499d4107804a18c207dc6b107ee0a0a064c4fd0079031e410803c815b570c11c40a9a9d200f204ac5bf007902361f2802080cb4c740324079857e017a032c0050d0500e671f803900ca2c940b8805f00f24634a3780879cca3a2c53a4065a31a378ca9e8f3f00ca00f40438f1b2b5e07f40464087804254f4032803d09ea46346f181911a420c640fe81310afe536c2eb8325072217243ee873b0f261c1424081531b3d00e60438038811b348477b805d811607c201cc08d164a01e40fe804b007254f479f8d9f00ba3c6c10b815706de196c11a919880bb1c6c2ef805c811b3b247a88d21010e323c0508d9f06b22ffa043cd211b3e3d445378bff06de0314240874707723cfc1d287d51aa501e6a3785f700c90176307873b2112051c26f404b8d6e017a01cc04b0072323a025cd2114de4ad402586a70902114c6cf836b098e2ffa01cce3f1ea2367c690805d0e3200e202ecd9f0742348439c86c50073120422b8bfe80570524780401d806a423a00cc6630cda027a008c0790041001e95592a70b5247d2002c08d0042025400c8005005602342ce80c70b36510c86785e50bc651240f58005818e178c2f288f9000a0b9cba14005811a011c00c8011012a00842ce80050e4e4e8402e8039006a02149918083012e035400e90a9032a0a4c061800702110176046859b049500e60468727011a011c00c80950042167400280352646020c854801b00ba2aa200cc019008e00e200cc01900220234455859d264e017605481c6807302342cd80110b3a031c9939425115607aa00cc08d018e166c2ce8011264e5094aea80ac8023023406385e3012a167400293430032035417380390022248419b808700ba12743588fd900420da4085405d82ca004601c8019011a167404a80c70bc600842cd8005004a004425084990f5e4c34015401181aa1c4c3568f83231204a40a280210022405c00d801f284a108402e403980320354046859d012a4d0c01c80c90d62065407d40c98072023404a80210b361264250930d008e00aa01cc08d0072017a00cc08d0b3a02549a180c70bc6179401280eb0032032401c9426819302bc24d81cf029e433c356930a803302342ce80952686031c2f285e301d600640468727018e178c04a80210b3616740028235020e042ca8794b3204a032424d81030299042e11a8035028a0fcc0038114820f0094aea93230022007c0b8847080331ac4083808d0b3a190c00c80f90159041e04680c7012a008400289cd0cf21ebca87802a818f183c04ac0c7004a0254046859b0b3a433c98381450c124f0425f89890e261cec00283a9284e561c0e289f706ce027c34884910c421ada063c095011a167430493c10e26051425f8609018e046c0e2805e818f051439d80252d1a1e9a04ac0c7011a18249e089890e261cec08384e3012a024c023940903d5041e04680c7023e073a04ac1c7032e02544fb40e784560caa063c08d0c124f042cd859d000a1c9c06480c7004200d49cf8173262245441bb82fb05fa2aa2063c713011a1824393873b0b3616749b680c70a6a023401a87270c121c4c39d859b0b3a006c9c081d0818f4db4389906f027502d660d813918d502c65a286bb168d02a601280b1039e06aa002c08d000a4e84002859d02a2581405a402b806a02a200cc59b225900160af802b0b3616740028019020e035c06980c70842512486789a1006a16740cf40c7805600840028019006a1674085810701524c7420040ad806a067a015c0050032042c3094019800a0b9c00c800306210066002801901ba178c05640198042166c2ce80c7003200ac47c842102be100c01a84e70151031e173871301d604ac9e440b58b3a05142cd912d03d502b64c4805f015a03ac16696ca815b4f04073823a800b1c4c05682c3000a02d49e092f121fa02b438982c31346001405a860d0b3a4f0439d8025033a1d4cb6583a9059a359467284e7093e021c0ae40b58bca031a002c08d000a167406b80d3015a268c16180250e260434304873b159256cc3938145278200d438980b50922197c0bb81d0816b4f0416187130d3605dc3c2400580be0094991801f01ae02b40d084690042268c04195d5273e) (q (ReplayFast.packedGroup 6 0x1c9c9498715006a000c39386790182037c0f7801301a6058206fc0d70026062401e40078472001c0928826807b00f40db40c18006013e3938928807b00f481a822d254900f60108125206d00ce11d915c8053086cb38803c801f1ad424e400b80160964007825f0052046c3a481508053004c005825907c209441b180f5026e00ca005c04f0052004c0e6811b001638ec1a68013005600ce0c982272d3d002e7bf804f0236004c0158029039a4a4c019833f00165a7a03ac2170931013e014804f00261d2471d81e7037605440c9956f06c615b4b4f404f8e8e3dfc12d403383d659b2014c25f1efe597a00ac1ed00b9004e009868300260dbc009801503fa13ec29583ff12ce3f5c0e384e52646458481d81752429005600a80292642004c66240298026005402a84fb006604f40144015809e005435883fb1c16350c07d80c30de2591c2b5807501ee13b40a184c3007e05b203ac3fb083a1ac497e84bd020a127c01f8d0302d900560099103002a004c27d80c1194e050408e80748183005400981fd09f613940e3825d249e037c13681d900661c6cb2f81670182047c0eb81b081bf097400a87fd023a4a4c1904015834e004cad78e3b2b5e04fc0728013006628ac60784e5038e0054291825d006628ac38d92e9181e004c0fe93230206037a00ac0132b5e03940198a2b181e071c272804f03fa25741b7801481cb00cc1f0805f0c8e2b3a027c1df009e0394019819b26f503960ef811910464ee49bd80e50ffa05041ff80c3071e1be4108906a809f0464ae786b1083a350c9bd89e9009e4edcb0741df83be0fec1ff811910464dec0a080d3048d0976009836e848f00ccacf41df8232208c9bd80d303be1be46a182112b3e56fc19041df89f614940bd864100bd037e0db928f0aa248141f480de836f4aa481d822f256106c60e384e521b905561af8682822305540c993d3035a046c27a8711022207643688152822301c4b428111072201740ef834882ab11cc18c807103260dd401c867d04561c64b4287d506520e443f187dd110e1fbcac8837900ba09dc0c591228213064c35c93d3036201c40aa81d92b565a1408885c907220174225803506320ce4192827b0fba4b5c08441b1832611cc35c83750362017422586bb03b21c64ad592e9048e0c340e28749250a09ec09d41b188e6064c35c83750ede1aac743825d03b2055635d815386be0172097c63502b2041c1ba812f02a601744f7808e82a7597cad786ad08be0554210825d0cf504be0a98635036e597c0c981b1198e01c433e87d5025e52647fa96cb0c26441c0d1856d0b924d6441b9349267606340c888b3012109661af825884bf06c4663410b833e065c085819d01e604aa12dc0bd029d066e069819b2b3d096602f825528b2012c0528d9d0cf907860f0804884ab5164356802284a74dbc07d4251a8b205348c6824f8e9204ea126c4c5044108e611c92b2835306a4125c747035908fe11f81ca848700d40a285a111da458a11dcfa7045e457a0e4c08b0bc61302038c23b00e200140774071825a07240e7860d02061c9c0e4812d048608ec0384243839e18342cd823f86de040a0e4c12d047e07240e782431022011c1b78784848f130c1104243839e040c393823f935a000c1b7423d8022400a11dc23b047a183c12184e309c2057c11f84df1b81090e11e860f2e7208fe11e860f025a08ec4b38161273e1e12081c3bf00be040c233423d847604b44b3972912b108ee053836e84734ae42d491f6830b03240c24233897a2402118c21705da086c04a802d2e5508563638215041e15120c5c18b2a7105b60b681eb007900862158020845f10bc010422d88660082113c58b0041088e26b80208443169c236421f8b4e1fb201ec5c10079086e2e2803c8433171c01e421788c200f210ac4650079083e2f6803c82db140c01e40d182da0342106c0350765082e01a9080826b019409a415581d20552007cf7f001d05e601a8b34826704cc0bc4207806a09ba102c0051805080e01a963c840300d495d41fb806a41620fcc35b083505e66ce817883ef1d2466341f5a4261c9c91341ef8f6a57543c240bb8e26062c22e40ad817602b20f6c22b274e1f8c3ee88870fde0c641eb41eb8bd200f208fc225098e047a0f4d601089900960f48e3b0042440c0128db503ce00f40ec83eb121a21cc41f89810ada55ba0f4ce3b00420174881802503ce5bd401e41e782261d240154199832e1d240cc414989a2008201cc149007103d60a480f483c7052483640df8292037a01dc149007501ae0a4806a80ff052403f41e1829226920efc1490a9502f60a480bc83b705241c241d9829212020ebc1491549074e0a4933883a3052484c41cd829228820e3c14908b507160a493b0837f05241b841bb82925ab20dbc14912c906d60a48930835f052476d41ad82923c920d5c1491ba906a60a48f128347052468341a1829239220cfc14918c506760a48ce883330524704419782923b420bfc149164505de0a48b2c82e705245594165829232ca0aec1491959054e0a48cf882a305246a3414f82922fda0a6c149192d051e0a48c8a82770524623413182923d2a095c1491b9504a60a48c34824f05246f4411f829230b208dc1491b5504560a48ade821b05245c7410b82922f12084c14918f5041e0a48c1c8123) (ReplayFast.packedGroup 6 0x16c009803d084e0efc9f095270cfd016e00580398072509a02cc22302c62eea01cc00b000e225201bc1f3028a4492018c6790015009603b811280474bfc0054015800a002e34180152596002a00ad459002a008c005803102ca009406e965e80630f2c0978038804b095402f402384be00560058015004600940af80dd006251a49e985df074a56c45158dad294d00c60118015004a03740c9803103fa022c0d581af03e201ca012c0310016078401283cb0071008e005801502be008c01b8193006207f40f0844d03ce46a4ab7403782e2399409a8036802b07f4045800b00b2016c066815f079605c40e98015007101668ee90e50062022c066813703fa4eac3ee87ef035200ac09b81fd27561f9441f8a1b03e205fa015c1eb005605b2025c6b10c46085c0618231093e0ad4a22403b83d6031a018c1fd006200ecb0091dd019900ee01890e4806f057c1e581712b0e02240e440318a5e168401880ef06de090a018c00b0c26138c30685e50062561c0e440318016057c01181fd03d2079a011c171004500ae3c0873a801700c4040805d001600dc0ac8319007600ac0cb8031008a07e498e8038806f1d1c01b4031806e17dcb2f800b063200c401b85f70e8e074c0aa805d008a08040bc87dd05ea1fbc47594b6807700dc009824b006e17dcb2f803b006e17dc0f187470bfa046a01dc0370bee113c01880370af6004c2fb800b0076597c0ed85a30192012c29287e30fba0f8c41487ef09ca071c23e8483088a026c04a821b1d2a17240c691df0c0e4ea40b58391082a4182025c1fd0026012a01dc1fd002600dc2fb800b10ca1f7c01d804bacbe168c0c293aa8077004c01b85f703b500c60188037801600dc0cb81590262064c0258013005600ec1a6813700fd00ee01b8131009651a41c885df032e064c0ac800b00e200ec035814d02ee23a4a6795e8809700dc0cb81310326002c0ac8319035a13d401d814d00b205dc02580a10322063c088807103820174362879b017e19f202cc037035a00ec0a6813103260564005805900e206841a6806700ba021c13b811b06961fac3ef94bd272a00e410e80c32b3a5114363807a810f00dc0d0800b0236282c1a5406780e206841aa804480b300dc0d6803b029a04c40c98159032e002c02c806702220d7c03586b900ba172413d83dc80cf00dc0d6803b029a04c40c9800b02b20c640cb834d27561f8c3ee888726921fbc033805d089609ec46694b71d2e1a32033c059006e06b401d800b06ea3d548e9803702b2002c1a693ab0fba04c40c984f503b21c34828803b0fc61efc0a6814b044a019a03fc08d15d5019e0ec834d02960c340e282070ca60dcc94b4059806e06b401d814d0262064c27a800b02b20c640cb803903fa074407380590fce017437381d901720292025c037069a06840988193001605640bb81bf076100ee01b8065026100de01b931d001600dc03f806700ba00e41058065029d00de0338037049e017400581f701e6021a01bc0350096019c02e800b006e06e40a380f3029d00de005805d032601c401b827b017a06740478091007657a43cf87cf110e0aa436992e4811f017405e800b04f6064c1ba8135011e0bf4072888b0fa60aa404d80de81cb064c02e80bd033a112c005827b06ea1b0c97281d90d721c643ea968525d2088494683b5250902f6005827b00e2064c1ba93ab06721f8c1c888870d860764b4286b925ca042a01bc0710326002c083819f036a04249d5844b0fc61f7401b8887269205cc34486e10b5a060c2d9404b8096019e0fe8066810f1d24043407f80ca06e2033c08100ce01fc12d800b01720d7c33e40b980e2064c1ba87190d8a1f5445e862907220ce413b818b0d5101fe00581b903260d7c33e86c5117a36d4ad58391034617240ae84f5211606340c8823f0121019e0fb8e3b00160c640c980a50c461aac0cc8749021204ec18681c5010e080c11287e30f9e1d6c15682a50db209dc23d86a3288a1b1c1b9807b252900c62fb8e3a8017516403f800b231a0662005c0bd006a002c0a68159008a0894018817700ce1f343f081bf065500c68c68e3b03260c3400580bd006a096402e844b00621f5411080ea80630764022815906d6046c01884c680171d24005918d198d002e3a4800b231a04ea005c749017a002c11280b8817b0bd4b0181c480171d2400580b9a31a021a005c0bd01720764005918d032600d418680e50d8a0174126844b01d70dac94c40e5806a0dac94d400b8faa1c6401a800b0d725a147b4830d014a0dac310923f26de4dc452d40b9817a064c3a4845701721ae40a8808b1ed102e622b8749006a02e43f1832b00e2054205cc871110e55dc46b8153007101fea2c812b025205940868225024e0bf403f844d019a064c038832b0fc61f3c05c82ad022a026c09a80df839643c410f40dd82661a0202dc25928b20f82003c003014e1c9c00384e5107600a698d83be800f000c00380df0cf2030439380130f1a3db4b978120800f037c06080030e4e00d40098715007a4c343c68f6d077e0ee417280290a3e2c74081817d00b658645cd9443000d016eac381cb03ca0ccc075402980061c9c0148103039d00a600187270e2a030406f8013006a00f433786610f1a0efc29583d9284e040c37d80dd057a0acc02d8186800f001c01440df8006))) (q (ReplayFast.packedGroup 6 0x2a025c7150015012600180488087000c08940418006381201dc0031c7900e60018d44806f000c186402b80062e62006c0350056003481d402b806a020c8b088f526b9003690a806f030205d472e92b722c2003408c947d036d00a6005856d0e4e07d47fd822f2421008606c80a301b206e4028822729550076aea8083015100660018377006d001611480a300d9000e00580030e4e0012007c04f2baa4e7c042932322ba458406b801f0042108c8af4005806a0012003c00b0e264222002c00700720514005800f005619e411a801d009600ec001856d000a0bfc00c924e800b002c0078005005100ce926924b045e400a015c00b009619fc022801d001e001401c8007028a0ddc8b084e526364e7c129805328ee0c0c01940198032001c09c95c101690076025800700720ddc0058005000e000c0259293099e00740a48041006a010c6e6801927561f743f7803b00be1c4c015859e80bf467400c404380960064949831d0016006401d8139001e012c00e92930072000c2b6903d064a0f8c05187dd0fca1fbc41f935929fe010c33c82530d62591c25087af0079010e0058713003237840158f18808300d400580190076012c0038ea902724a4c6e4801d0072000c2b690832a5a3ad40f581451409003e00e800f0292017a007c043009601040498099001e283a020c00b0086012c389801907720e94020815f1ace0efc022898b018a5994199820f099a3b2a020c00b00ca012c00c9293063a018c001856d26b221043f3804080cb012c003815f1d51018e025800700720dda02fc04b000e00e41bb800b0086001c01c80030ada00d40a282fe8087002c002883b09c900ee01a8007252600e400c803b00962b74b008b0a8077007401c8043003a4a4c01c803b0e8e2b7201dc00b0072001c0a2801d0032000c2b681bd00962c2c1bb803b21064e7c0f58a0480971d1c00e40438e8e2c4a01dc039000e0ddc027401d8016001c94980050e2600e400c80d9034a010c01d80350096007458d86ab0c46027402880f9009f00447d3401d81460072025c00b000e001406c80190272000c2b6803b006a4a4c0d296d50fca20fc28a84ef04260f8c389803903e2010c027808d0cf2030c3558623009608246af84c71d81013e0058005000e03643898019000615b40f8821307c6028c0468ebf0d5a01d410b821500b900ee0058043000a001c94981a5003200e406c8713000615b454d8139006a07c410996d50fca20fc28a84f117b200ec0468bba8087002c0028039009e010c58f404f809e017c021c0350085017e005800500722a6a027c00b000a4a4c0d28039003200d41058043163619e41dc82ef2e360002021c00b008600140039293034a006406c8713000615b409c81f12daa057c3f2883f07720efc28a8391061213bc27894db0176063410c820f03d628c46b44043801600140039293034a006401c80d90086013c33c805f155a32246438b41190a04e40fd8c2480bf002c01c80052526069400c8043009e19e438992e900be3d1c7a08bf308ae365202fc00b000a001c94981a5003200e406c827b00be2c840228139006a08948a988cb2475017e005800501e62fc454d86bb0c3604e401a8fda809f006479e8c831e7603cc5f740438016006418c8007000a02cc1068b4104f608ac11b83ef11021b4c5904039877e017c01c8313000e581201cc00b00be0ee4003800300724c9c455889712b100e6005804300ca001c001859f077e00d4494805f09ca0ee417281b3075a00f42a48551009e433c03589732e9e018c02280590071018e000806309ca091408b8c3f00220b747f680f101c1013e00580070006167c2728035007a15444ac404387720efc172936b000e017c0338401077e25ec9f083b926ea00d401e80430842433c0e740438016001c2008035007a0064001859b0a92010c3cb8011009e09048b2406780160ee41df805f26ea000c03388ab039d019e005867900be0efc4bd93e107724dd400381cf006a433c211803c80bf002c003801500fa000c2cf819502be0ee41df82e5072200649f0830f27aa4c6c01a88b322020f2c0c6812d0f6a536c01e81a50aa215241208265024a00e2027c4012496400c0088796808708d49259211255243449554019801600640038003000a167a00cc00b000615b4003859b03720064111805f00861ab43588cf7123e347c051804f06ee5aa428d404f8016000c2cd81b90032088c02f80430d621ad460d8045001600d40018011158608d490b87272005010e00580030b36033c00cc00b0032000c2cd80ca8033002c001859b006a013c00885510a8e1c5c3938067230240ec81b84e5276e056c9bd81231f4e027c00c86b126610066005810f00061c9c29780070cfe48ac7ae816f003240d4801904100020f0cabf804303fe03b2035c0072d65019e060800a809f002c001804f001600d4001859b00721c9c1df805ba636057c2724039801626cc3938e5c804f1d1c0284007801600e40058003009e002c00180070e461c9c009929f0f09001e005800700061c8c393805b014e004cb0c87fd004e147c2129293006a358433f803d2e1a4c74033888f077a030c13083a302d24224367804509be30fc08280970161019e5f4800a80bb55c4272405b8016029c003805b0386139202dc00b0006485c01a8727000e) (q (ReplayFast.packedGroup 5 0xbc00d84e50a9a004c3228261004e057c16f806d0009002e0008023001215440278007006a00f4321817b02464b12004c02300de0002003c8f50001001601180010f06018a001c0290045000600a802b000e000c90b803100160054002807b000e000c0118009006e000406d8f84800300dc14d800d004600443c28fc51fda22ac03081d501fa00f481a866f0cce000461f84ab05ba038c3b5948f00f23e3a004c00b001a005400281b900f6000c007800900223f14814804102c6365c79e8157062e3c440098020801f01ec11a909d0479002635a80b703ba3e141d780091eba3232005c015000a001c00184e500b64e7c018800b0d6a02dc7b68ce4801708d484e80d0800b1d2c0058003000a010c0098049006a003c0ab8011242e3f12007c023000e012c00a804500b2088c018800d273e1e1428f80ad02be003a002c0810a1e001c011856d002e011401880050075005e0038015044600349cf84e50f0a00c40af804d001f019c068400b8e8e00e2003c015000e00d4272800d002e01cc00040078006005400780350cfe01cc0af8025006e094c04682612542192c00396470079001e005808b276e001c03584eb00ba035405780771c9e085c119821f002645aa00bc01700320164111848d1d8100660228ecb0492359a00bc14902c6005c022400f8106011c0e78003802a000c00e80190046000c01a80150026003c06a80d704ae109c3c28523003e00f4014805b00ca098402a864500a6015a007c019002a000c3c28023006a004cb0c8523001e109401e802900b613ac25f807f00c900660118003006a00540098019006200743c296190a46224c00f826500ea09840328029011e3fb200fc01d004600d400996190a46224c210803d0052016c1308064803b00d40238083010a5754991939f003a034c06b801b003e0034ba082b70112126c0b8803e80334c0400a80030f0a003e011803500261ff4291938701aa03a41ec84eb0079000e00a8003011a00d400c800f00a2088c006939f07a1003e01a81450062003a001c035002a000a013c14505f6019489240038032009c0a2912500e2000c051915d2baa0f42047d437024a003203fc07f0002040407f86552be101067618bbb0602010202cc05909ca0032046c01500550226579814904462c02015c0450e8e1d2401540258d6219fa001c0030049021e0018ab68103000c4fd407f8006249203ec00306d101ee001913680170814005407780060eaa03ac00325b501ce8fc800a80e3000c571406fa25a002a036c003282d01ae001877880cf000c4f9406580062a3a031c9e30015017e2cd800a80a71c8c005404f8e2e) (ReplayFast.packedGroup 2 0xfa000401180070012004c0278551000a00d400180ab0079000e0118009006a001c00280010aa2017c00993b709ca056c9158f5d000600cc0af8086800b0024000802300be002c9db815b0246001c0bd862300b601a40169387006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38168 : (runProg 6 (evenMask 217) (s38168,get4 s38168 0) p38168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h91 h94 h100 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z6795,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z4518,(R Z7412 u80 80),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),(R (R Z5184 u84 84) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u64 Z2464 64),Z5599,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3801,Z6895,(R (R Z190 u84 84) u100 100)⟩,⟨Z1044,Z4716,Z7623,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z5290,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R Z5683 u100 100),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4162 u84 84),Z7050,(R u71 Z361 71)⟩,⟨Z1200,(R Z5009 u120 120),Z1200,Z1200⟩,⟨(R u121 Z2119 121),(R Z5385 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5786 u120 120),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4346 u91 91),(R Z7188 u80 80),(R u12 Z564 12)⟩,⟨Z1484,(R (R Z5100 u84 84) u91 91),Z1484,Z1484⟩,⟨(R u12 Z2252 12),(R Z5477 u91 91),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3415,Z6674,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z6819,(R u65 Z25 65)⟩,⟨Z871,Z4575,(R Z7464 u80 80),Z871⟩,⟨(R Z1813 u100 100),(R Z5213 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2535 121),Z5620,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3840,Z6922,Z267⟩,⟨Z1082,(R Z4917 u84 84),Z7719,Z1082⟩,⟨(R Z1976 u110 110),(R (R Z5318 u90 90) u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2766 u125 125),(R Z5703 u100 100),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4215,(R Z7069 u80 80),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5039 u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2171,(R Z5406 u90 90),Z2171,Z2171⟩,⟨(R (R Z3095 u52 52) u58 58),Z5809,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z632,Z4392,Z7219,Z632⟩,⟨(R u127 Z1583 127),(R (R Z5127 u84 84) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5499 u91 91),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3456,Z6734,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z6847,(R u1 Z42 1)⟩,⟨Z919,Z4623,Z7514,Z919⟩,⟨(R Z1842 u52 52),Z5241,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2587 116),(R Z5644 u120 120),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z298,Z3955,Z6955,Z298⟩,⟨Z1121,(R Z4944 u90 90),Z7798,Z1121⟩,⟨(R u71 Z2016 71),(R Z5347 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2848,Z5733,Z2848,Z2848⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4266 u90 90) u100 100),Z7096,(R (R Z487 u76 76) u90 90)⟩,⟨Z1395,(R Z5066 u84 84),Z1395,Z1395⟩,⟨Z2215,(R Z5436 u91 91),Z2215,Z2215⟩,⟨(R u64 (R u62 Z3275 62) 64),Z5843,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4462,Z7252,(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5144 u84 84),Z1659,Z1659⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5528 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3515,Z6752,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,Z6874,(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,(R Z4664 u120 120),Z7584,Z975⟩,⟨Z1905,(R Z5265 u120 120),Z1905,Z1905⟩,⟨(R u116 Z2642 116),(R Z5665 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4126 u84 84) u90 90),Z7012,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4979 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z5366 u90 90),Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z5763,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4304 u90 90) u120 120),Z7132,(R (R Z544 u76 76) u91 91)⟩,⟨(R u12 Z1411 12),(R (R Z5083 u84 84) u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2236,(R Z5458 u91 91),Z2236,Z2236⟩,⟨Z3341,Z5990,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4490 u100 100),Z7284,(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5162 u84 84) u120 120),Z1706,Z1706⟩,⟨Z2434,(R Z5574 u120 120),Z2434,Z2434⟩,⟨Z3566,Z6774,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z6801,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4535,(R Z7436 u80 80),(R u65 Z840 65)⟩,⟨Z1763,(R (R Z5190 u84 84) u120 120),Z1763,Z1763⟩,⟨Z2485,Z5606,Z2485,Z2485⟩⟩,⟨⟨Z194,Z3808,Z6900,Z194⟩,⟨Z1054,(R (R Z4905 u84 84) u90 90),Z7639,Z1054⟩,⟨Z1954,(R Z5295 u120 120),Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5688 u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4167 u84 84),Z7055,(R u71 Z367 71)⟩,⟨Z1222,Z5017,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5390 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z5794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4355 u91 91),(R Z7193 u80 80),(R u12 Z570 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5106 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2256,(R Z5483 u91 91),Z2256,Z2256⟩,⟨Z3433,Z6717,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z6829,(R u65 Z29 65)⟩,⟨Z879,Z4584,(R Z7471 u80 80),Z879⟩,⟨Z1817,(R Z5218 u91 91),Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z5625,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z271,Z3859,Z6927,Z271⟩,⟨(R (R Z1100 u30 30) u54 54),Z4927,Z7743,(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z5323 u90 90) u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),(R Z5714 u120 120),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4231,(R Z7074 u80 80),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5049,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2186,(R Z5413 u90 90),Z2186,Z2186⟩,⟨(R Z3120 u128 128),Z5818,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z646,Z4415,Z7227,Z646⟩,⟨(R u127 Z1595 127),(R (R Z5131 u84 84) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2310,(R Z5504 u91 91),Z2310,Z2310⟩,⟨Z3471,Z6739,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,Z6856,(R u65 Z63 65)⟩,⟨Z926,Z4631,Z7518,Z926⟩,⟨Z1876,(R Z5247 u100 100),Z1876,Z1876⟩,⟨(R u116 Z2599 116),(R Z5650 u120 120),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4060 u90 90),Z6974,(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z4948 u90 90),Z7808,(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z5352 u90 90) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2866 127),Z5741,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4272 u90 90),Z7101,(R Z491 u90 90)⟩,⟨Z1399,(R (R Z5070 u84 84) u120 120),Z1399,Z1399⟩,⟨Z2220,(R (R Z5443 u91 91) u100 100),Z2220,Z2220⟩,⟨(R u64 (R u62 Z3279 62) 64),Z5848,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4471 u100 100),Z7265,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R Z5149 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,(R Z5539 u120 120),Z2401,Z2401⟩,⟨Z3524,Z6756,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,Z6880,(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z4683 u120 120),Z7591,Z982⟩,⟨Z1919,Z5271,Z1919,Z1919⟩,⟨(R u116 Z2646 116),(R (R Z5669 u100 100) u120 120),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4130 u84 84) u91 91),Z7037,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z4989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),(R Z5371 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2949 121),Z5768,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4318 u91 91),Z7145,(R u12 Z550 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5088 u84 84) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2240,(R Z5462 u91 91),Z2240,Z2240⟩,⟨Z3359,Z6014,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4495 u100 100),(R Z7297 u80 80),(R u71 Z748 71)⟩,⟨Z1725,(R Z5168 u84 84),Z1725,Z1725⟩,⟨(R u127 Z2439 127),(R Z5584 u120 120),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3572,(R Z6780 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z6807,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4547,(R Z7445 u80 80),(R u65 Z849 65)⟩,⟨Z1771,(R (R Z5196 u90 90) u100 100),Z1771,Z1771⟩,⟨(R (R Z2505 u80 80) u128 128),Z5611,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,Z6906,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z4909 u84 84) u100 100),Z7648,Z1070⟩,⟨Z1962,Z5305,Z1962,Z1962⟩,⟨Z2746,(R Z5693 u100 100),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4180 u84 84) u120 120),Z7059,(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5024,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2151,(R (R Z5394 u90 90) u120 120),Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R Z5799 u120 120),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,(R (R Z4360 u91 91) u120 120),(R Z7198 u80 80),Z609⟩,⟨Z1553,(R (R Z5115 u84 84) u100 100),Z1553,Z1553⟩,⟨(R u12 Z2260 12),(R Z5488 u91 91),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3441,Z6723,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,Z6836,(R u65 Z33 65)⟩,⟨Z909,Z4596,Z7490,Z909⟩,⟨Z1823,Z5228,Z1823,Z1823⟩,⟨(R u121 Z2551 121),Z5630,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z289,Z3868,(R Z6933 u80 80),Z289⟩,⟨Z1105,(R Z4934 u120 120),Z7749,Z1105⟩,⟨(R u7 Z1993 7),(R Z5333 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),Z5720,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4245,(R Z7079 u80 80),(R u12 Z452 12)⟩,⟨Z1355,(R (R Z5058 u84 84) u91 91),Z1355,Z1355⟩,⟨Z2196,(R Z5425 u91 91),Z2196,Z2196⟩,⟨(R u127 Z3255 127),Z5826,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z651,Z4434,Z7238,Z651⟩,⟨(R u64 Z1616 64),(R (R (R Z5135 u84 84) u100 100) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5519,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,Z6743,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z6860,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4644,Z7528,(R (R Z964 u84 84) u91 91)⟩,⟨Z1894,(R Z5251 u100 100),Z1894,Z1894⟩,⟨Z2613,(R Z5656 u100 100),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z4078,Z6978,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4956 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R (R Z5356 u90 90) u100 100),Z2041,Z2041⟩,⟨(R u64 Z2886 64),(R Z5750 u120 120),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4284 u90 90),Z7107,(R u12 Z497 12)⟩,⟨Z1403,(R (R Z5075 u84 84) u90 90),Z1403,Z1403⟩,⟨Z2224,(R (R Z5447 u91 91) u100 100),Z2224,Z2224⟩,⟨Z3319,(R Z5860 u120 120),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4476 u100 100),Z7269,Z705⟩,⟨(R u65 Z1692 65),(R Z5153 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z5553,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3533,Z6760,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3780,Z6887,(R u12 Z155 12)⟩,⟨(R Z994 u52 52),Z4695,Z7596,(R Z994 u52 52)⟩,⟨Z1923,Z5278,Z1923,Z1923⟩,⟨Z2651,(R Z5674 u100 100),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4142 u84 84) u100 100),Z7041,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z4994 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z5376 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z5772,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4332 u91 91),Z7152,(R u12 Z554 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5092 u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2244,(R Z5467 u91 91),Z2244,Z2244⟩,⟨Z3376,Z6122,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z4501 u100 100) u120 120),(R Z7303 u80 80),(R u12 Z769 12)⟩,⟨Z1734,(R Z5173 u84 84),Z1734,Z1734⟩,⟨(R u127 Z2444 127),(R Z5590 u100 100),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3591,(R Z6785 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z6813,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4564,(R Z7457 u80 80),(R u65 Z856 65)⟩,⟨Z1790,(R Z5201 u90 90),Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z5615,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,Z6912,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z4913 u84 84),Z7691,Z1075⟩,⟨(R Z1971 u110 110),(R (R Z5314 u90 90) u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2757,(R Z5698 u100 100),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z415 65),Z4202,Z7063,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5399 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z5804 u120 120),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z626,(R Z4376 u100 100),Z7205,Z626⟩,⟨(R Z1577 u63 63),(R Z5120 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2271,(R Z5492 u91 91),Z2271,Z2271⟩,⟨Z3449,Z6728,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z6842,(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4604,Z7498,(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5635 u120 120),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3899,(R Z6939 u80 80),Z294⟩,⟨Z1112,(R (R Z4940 u90 90) u100 100),Z7760,Z1112⟩,⟨(R u71 Z2007 71),(R Z5343 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z5725,Z2825,Z2825⟩⟩,⟨⟨Z459,(R (R Z4254 u90 90) u91 91),Z7085,Z459⟩,⟨Z1363,(R Z5062 u84 84),Z1363,Z1363⟩,⟨Z2209,(R (R Z5431 u91 91) u100 100),Z2209,Z2209⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5835 u120 120),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4454,Z7244,Z657⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5140 u84 84),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2334,(R Z5524 u100 100),Z2334,Z2334⟩,⟨Z3506,Z6748,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z6866,(R u65 Z71 65)⟩,⟨(R Z969 u91 91),Z4655,Z7557,(R Z969 u91 91)⟩,⟨Z1899,(R (R Z5255 u100 100) u120 120),Z1899,Z1899⟩,⟨(R Z2634 u52 52),(R (R Z5660 u100 100) u120 120),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4096,Z6994,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z4967 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R (R (R Z5360 u90 90) u100 100) u120 120),Z2052,Z2052⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z5758 u120 120),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z519,(R Z4298 u90 90),Z7123,Z519⟩,⟨Z1407,(R (R Z5079 u84 84) u90 90),Z1407,Z1407⟩,⟨Z2232,(R (R (R Z5451 u91 91) u100 100) u120 120),Z2232,Z2232⟩,⟨Z3328,Z5958,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R Z4484 u100 100),Z7278,(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5158 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),Z5566,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3547,Z6765,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3786,Z6891,(R u12 Z161 12)⟩,⟨Z1025,Z4704,Z7613,Z1025⟩,⟨Z1931,(R Z5282 u120 120),Z1931,Z1931⟩,⟨(R u116 Z2694 116),(R Z5678 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4152 u84 84),Z7046,(R u7 Z341 7)⟩,⟨Z1191,(R (R Z4999 u100 100) u120 120),Z1191,Z1191⟩,⟨(R u57 Z2102 57),(R Z5380 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),(R Z5780 u120 120),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4340 u91 91),Z7163,(R u12 Z559 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5096 u84 84) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,(R Z5473 u91 91),Z2248,Z2248⟩,⟨Z3385,(R Z6322 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z777 12),(R Z4506 u100 100),(R Z7398 u80 80),(R u12 Z777 12)⟩,⟨Z1746,(R Z5178 u84 84),Z1746,Z1746⟩,⟨Z2459,(R Z5594 u100 100),Z2459,Z2459⟩,⟨Z3596,(R Z6789 u80 80),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z6796,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4523,(R Z7413 u80 80),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),(R Z5185 u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2472,Z5600,Z2472,Z2472⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3803,Z6896,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1046,(R Z4722 u120 120),Z7633,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),Z5292,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R Z5684 u100 100) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4163 u84 84),Z7052,(R u71 Z363 71)⟩,⟨Z1203,Z5012,Z1203,Z1203⟩,⟨(R u121 Z2121 121),(R Z5386 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5790,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4351 u91 91),(R Z7189 u80 80),(R u12 Z565 12)⟩,⟨Z1485,(R (R Z5103 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2253,(R (R Z5478 u91 91) u120 120),Z2253,Z2253⟩,⟨Z3425,Z6713,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z6821,(R u65 Z26 65)⟩,⟨Z873,(R Z4579 u120 120),(R Z7465 u80 80),Z873⟩,⟨(R Z1814 u100 100),(R Z5214 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2538 121),Z5621,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z3841,Z6924,Z268⟩,⟨Z1088,(R (R Z4918 u84 84) u120 120),Z7723,Z1088⟩,⟨Z1977,(R (R Z5319 u90 90) u91 91),Z1977,Z1977⟩,⟨(R Z2767 u125 125),(R (R Z5705 u100 100) u120 120),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4218,(R Z7071 u80 80),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5040,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,(R (R Z5409 u90 90) u120 120),Z2177,Z2177⟩,⟨(R u116 Z3105 116),Z5812,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z635,Z4396,Z7220,Z635⟩,⟨(R u127 Z1588 127),(R (R Z5128 u84 84) u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5500 u91 91) u120 120),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z6849,(R u1 Z44 1)⟩,⟨Z921,Z4624,Z7515,Z921⟩,⟨(R Z1844 u52 52),Z5243,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2589 116),Z5645,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4049 u84 84),Z6961,(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R Z4945 u90 90),Z7799,(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5348 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),(R Z5735 u120 120),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4267 u90 90) u100 100),Z7097,(R Z488 u76 76)⟩,⟨Z1396,(R Z5067 u84 84),Z1396,Z1396⟩,⟨Z2216,(R Z5439 u91 91),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z5844 u120 120),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4463,Z7253,(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5145 u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5529 u100 100) u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3517,Z6753,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,Z6875,(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z4666,Z7588,Z976⟩,⟨Z1908,Z5266,Z1908,Z1908⟩,⟨(R u116 Z2643 116),(R Z5666 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4127 u84 84) u90 90),Z7018,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z4985,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z5368 u90 90),Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z5764,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4307 u90 90),Z7133,(R u12 Z547 12)⟩,⟨Z1412,(R (R Z5084 u84 84) u90 90),Z1412,Z1412⟩,⟨Z2237,(R Z5459 u91 91),Z2237,Z2237⟩,⟨Z3351,Z5998,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R Z4491 u100 100),Z7287,(R u71 Z742 71)⟩,⟨Z1712,(R Z5165 u84 84),Z1712,Z1712⟩,⟨(R u127 Z2435 127),Z5575,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3568,Z6775,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z6802,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4539,(R Z7437 u80 80),(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),(R (R Z5193 u90 90) u91 91),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5608,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,Z6903,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R (R Z4906 u84 84) u91 91),Z7645,Z1058⟩,⟨Z1956,Z5296,Z1956,Z1956⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5689 u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4177 u84 84) u120 120),Z7056,(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z5018 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),(R Z5391 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z5796,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4356 u91 91),(R Z7194 u80 80),(R u12 Z572 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5108 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),(R Z5484 u91 91),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3434,Z6719,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z6832,(R u65 Z30 65)⟩,⟨Z882,Z4592,(R Z7475 u80 80),Z882⟩,⟨Z1819,(R (R Z5219 u91 91) u120 120),Z1819,Z1819⟩,⟨(R u121 Z2547 121),Z5626,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z284,Z3861,Z6928,Z284⟩,⟨(R (R Z1101 u30 30) u54 54),Z4928,Z7745,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R (R (R Z5324 u90 90) u91 91) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2803 126),Z5715,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,Z4239,(R Z7075 u80 80),Z436⟩,⟨(R (R Z1314 u30 30) u58 58),Z5052,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2187 u110 110),(R (R Z5415 u90 90) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3204 126),(R Z5820 u120 120),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,(R Z4422 u100 100),Z7228,Z647⟩,⟨(R Z1600 u91 91),(R (R Z5132 u84 84) u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2313,(R (R Z5506 u91 91) u120 120),Z2313,Z2313⟩,⟨Z3472,Z6740,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z6857,(R u65 Z64 65)⟩,⟨Z938,Z4635,Z7523,Z938⟩,⟨Z1879,(R Z5248 u100 100),Z1879,Z1879⟩,⟨(R u116 Z2602 116),(R Z5653 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4064 u91 91),Z6975,(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R (R Z4949 u90 90) u120 120),Z7812,(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5353 u90 90) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2868 127),(R Z5744 u120 120),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4276 u90 90),Z7102,(R (R Z492 u76 76) u90 90)⟩,⟨(R u12 Z1400 12),(R Z5071 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2221,(R (R Z5444 u91 91) u100 100),Z2221,Z2221⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z5850 u120 120),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4472 u100 100),Z7266,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1675 1),(R Z5150 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2402,Z5540,Z2402,Z2402⟩,⟨Z3527,Z6757,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,Z6884,(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z4686,Z7592,Z984⟩,⟨Z1920,(R Z5274 u120 120),Z1920,Z1920⟩,⟨(R u116 Z2647 116),(R Z5670 u100 100),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4132 u84 84) u91 91),(R Z7038 u80 80),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z4991 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5373 u90 90),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2951 121),Z5769,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4322 u91 91) u100 100),Z7146,(R u12 Z551 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5089 u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2241,(R Z5464 u91 91),Z2241,Z2241⟩,⟨Z3372,Z6018,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4498 u100 100),(R Z7299 u80 80),(R u71 Z749 71)⟩,⟨Z1726,(R (R Z5169 u84 84) u120 120),Z1726,Z1726⟩,⟨Z2440,(R Z5587 u100 100),Z2440,Z2440⟩,⟨Z3574,(R Z6782 u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z6808,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4556,(R Z7446 u80 80),(R u65 Z851 65)⟩,⟨Z1773,(R Z5198 u90 90),Z1773,Z1773⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z5612,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,Z6907,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z4910 u84 84),Z7663,Z1072⟩,⟨Z1963,(R Z5307 u120 120),Z1963,Z1963⟩,⟨Z2748,(R Z5694 u100 100),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z398 1),(R Z4182 u84 84),Z7060,(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5026 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5395 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z5800,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z620,(R Z4362 u91 91),Z7202,Z620⟩,⟨Z1554,(R Z5117 u84 84),Z1554,Z1554⟩,⟨(R u12 Z2261 12),(R Z5489 u91 91),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,Z6725,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z6839,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4597,Z7491,(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,Z5229,Z1825,Z1825⟩,⟨Z2556,Z5632,Z2556,Z2556⟩⟩,⟨⟨Z290,Z3875,(R Z6935 u80 80),Z290⟩,⟨Z1106,Z4935,Z7754,Z1106⟩,⟨(R u7 Z1995 7),(R Z5338 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),Z5721,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4246,Z7082,(R u12 Z453 12)⟩,⟨Z1358,(R Z5059 u84 84),Z1358,Z1358⟩,⟨Z2198,(R Z5427 u91 91),Z2198,Z2198⟩,⟨(R u127 Z3256 127),Z5830,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z652,Z4442,Z7240,Z652⟩,⟨Z1623,(R (R Z5136 u84 84) u100 100),Z1623,Z1623⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5521 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z6744,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z6863,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4650,Z7541,(R Z966 u84 84)⟩,⟨Z1895,(R Z5252 u100 100),Z1895,Z1895⟩,⟨Z2629,(R Z5657 u100 100),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z4084,Z6982,(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z4957 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R (R Z5357 u90 90) u100 100),Z2042,Z2042⟩,⟨(R u64 Z2887 64),Z5754,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4286 u90 90),Z7108,(R u12 Z499 12)⟩,⟨(R u12 Z1404 12),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2225,(R (R Z5448 u91 91) u100 100),Z2225,Z2225⟩,⟨Z3321,Z5864,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4477 u100 100),Z7273,(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5154 u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),Z5554,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3534,Z6761,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3782,Z6888,(R u12 Z156 12)⟩,⟨(R Z995 u52 52),(R Z4698 u120 120),Z7605,(R Z995 u52 52)⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨Z2656,(R Z5675 u100 100),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4143 u84 84) u100 100),Z7042,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z4995 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z5377 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z5774,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4334 u91 91),Z7153,(R u12 Z555 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5093 u84 84) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2245,(R Z5469 u91 91),Z2245,Z2245⟩,⟨Z3380,Z6130,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4502 u100 100) u120 120),Z7322,(R u12 Z770 12)⟩,⟨Z1735,(R Z5174 u84 84),Z1735,Z1735⟩,⟨(R u127 Z2446 127),(R Z5591 u100 100),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3593,(R Z6786 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z6814,(R u65 Z21 65)⟩,⟨Z859,Z4567,(R Z7461 u80 80),Z859⟩,⟨Z1791,(R (R Z5205 u90 90) u120 120),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z5617,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z3833,Z6913,Z247⟩,⟨Z1076,(R Z4914 u84 84),Z7696,Z1076⟩,⟨(R Z1972 u110 110),(R (R (R Z5315 u90 90) u91 91) u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2758,(R (R Z5699 u100 100) u120 120),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z418 65),(R Z4206 u100 100),Z7064,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5400 u90 90) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z5805,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z628,Z4379,Z7211,Z628⟩,⟨(R Z1579 u63 63),(R Z5121 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2274,(R Z5495 u91 91),Z2274,Z2274⟩,⟨Z3451,Z6731,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z6843,(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z4610 u120 120),Z7502,(R Z915 u90 90)⟩,⟨Z1833,Z5238,Z1833,Z1833⟩,⟨(R (R Z2584 u52 52) u58 58),Z5636,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z295,(R Z3927 u100 100),(R Z6941 u80 80),Z295⟩,⟨Z1114,(R Z4941 u90 90),Z7765,Z1114⟩,⟨(R u71 Z2010 71),(R Z5344 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2826,(R Z5729 u120 120),Z2826,Z2826⟩⟩,⟨⟨Z465,(R (R Z4256 u90 90) u91 91),Z7087,Z465⟩,⟨Z1364,(R Z5063 u84 84),Z1364,Z1364⟩,⟨Z2210,(R Z5433 u91 91),Z2210,Z2210⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5839,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,(R Z4458 u120 120),Z7249,Z663⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5141 u84 84),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2336,(R Z5525 u100 100),Z2336,Z2336⟩,⟨Z3508,(R Z6749 u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z87,Z3750,Z6869,Z87⟩,⟨Z971,Z4659,Z7568,Z971⟩,⟨Z1900,(R Z5256 u100 100),Z1900,Z1900⟩,⟨(R Z2635 u52 52),(R Z5661 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4111 u120 120),Z6995,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z4969,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R (R Z5361 u90 90) u100 100),Z2053,Z2053⟩,⟨(R u57 Z2939 57),Z5759,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4299 u90 90),Z7124,(R (R Z540 u76 76) u91 91)⟩,⟨(R u12 Z1408 12),(R (R Z5080 u84 84) u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2233,(R (R Z5452 u91 91) u100 100),Z2233,Z2233⟩,⟨Z3335,Z5962,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R Z4485 u100 100),Z7279,(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5159 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z5567,Z2431,Z2431⟩,⟨Z3550,Z6769,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3787,Z6892,Z164⟩,⟨Z1032,(R Z4710 u120 120),Z7614,Z1032⟩,⟨Z1937,Z5283,Z1937,Z1937⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z5680 u100 100),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4154 u84 84),Z7047,(R u7 Z342 7)⟩,⟨Z1193,(R Z5000 u100 100),Z1193,Z1193⟩,⟨(R u121 Z2112 121),(R Z5382 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z5781,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4342 u91 91),Z7164,(R u12 Z560 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5097 u84 84) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2249 12),(R Z5474 u91 91),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3386,Z6370,Z3386,Z3386⟩⟩,⟨⟨Z782,(R Z4507 u100 100),(R Z7400 u80 80),Z782⟩,⟨Z1755,(R Z5179 u84 84),Z1755,Z1755⟩,⟨Z2461,(R (R Z5595 u100 100) u120 120),Z2461,Z2461⟩,⟨Z3610,(R Z6790 u80 80),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z6798,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4527,(R Z7416 u80 80),(R u1 Z825 1)⟩,⟨(R Z1761 u100 100),(R (R Z5187 u84 84) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u64 Z2474 64),Z5601,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3805,Z6897,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1049,(R Z4723 u120 120),Z7637,Z1049⟩,⟨Z1951,Z5293,Z1951,Z1951⟩,⟨Z2719,(R Z5685 u100 100),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),(R Z4164 u84 84),(R Z7053 u80 80),(R u71 Z364 71)⟩,⟨Z1207,Z5015,Z1207,Z1207⟩,⟨(R u121 Z2123 121),(R (R Z5387 u90 90) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z5791,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z566 12),(R Z4353 u91 91),(R Z7191 u80 80),(R u12 Z566 12)⟩,⟨Z1487,(R Z5104 u84 84),Z1487,Z1487⟩,⟨Z2254,(R Z5481 u91 91),Z2254,Z2254⟩,⟨Z3427,Z6715,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,Z6823,(R u65 Z27 65)⟩,⟨Z875,Z4582,(R Z7469 u80 80),Z875⟩,⟨(R Z1815 u100 100),(R Z5215 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2541 121),(R Z5622 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z3854,Z6925,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4919 u84 84),Z7741,(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z5709,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4223,(R Z7072 u80 80),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5045,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2183 u110 110),(R Z5410 u90 90),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3106 116),(R Z5814 u120 120),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z641,Z4403,Z7222,Z641⟩,⟨(R u127 Z1589 127),(R (R Z5129 u84 84) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5501 u91 91),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3469,Z6737,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z6851,(R u1 Z45 1)⟩,⟨Z922,Z4626,Z7516,Z922⟩,⟨Z1871,(R Z5244 u120 120),Z1871,Z1871⟩,⟨(R u116 Z2590 116),(R Z5647 u120 120),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4051 u84 84),Z6965,(R u7 Z309 7)⟩,⟨(R Z1124 u94 94),(R Z4946 u90 90),Z7803,(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5349 u90 90) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z5736,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4268 u90 90) u100 100),Z7099,(R (R Z489 u76 76) u90 90)⟩,⟨(R u12 Z1397 12),(R Z5068 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2217,(R (R Z5440 u91 91) u120 120),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3277 62) 64),Z5845,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z683,(R Z4469 u100 100),Z7256,Z683⟩,⟨(R u1 Z1666 1),(R Z5146 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5530 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3519,Z6754,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,Z6877,(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z4667,Z7589,Z978⟩,⟨Z1911,Z5268,Z1911,Z1911⟩,⟨(R u116 Z2644 116),(R Z5667 u100 100),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4128 u84 84) u90 90),Z7027,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z4986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5369 u90 90),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z2947 57),(R Z5765 u120 120),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4308 u90 90),Z7134,(R u12 Z548 12)⟩,⟨(R u12 Z1413 12),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2238,(R Z5460 u91 91),Z2238,Z2238⟩,⟨Z3352,Z6002,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R Z4492 u100 100),(R Z7293 u80 80),(R u71 Z745 71)⟩,⟨Z1723,(R Z5166 u84 84),Z1723,Z1723⟩,⟨(R u127 Z2437 127),Z5579,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3569,Z6776,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z6803,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4543 u120 120),(R Z7439 u80 80),(R u65 Z845 65)⟩,⟨Z1765,(R Z5194 u90 90),Z1765,Z1765⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5609,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,Z6904,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R Z4907 u84 84),Z7646,Z1060⟩,⟨Z1957,(R Z5300 u120 120),Z1957,Z1957⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5690 u100 100) u120 120),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4178 u84 84) u120 120),Z7057,(R Z386 u80 80)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5019,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2131,(R Z5392 u90 90),Z2131,Z2131⟩,⟨(R u57 Z3032 57),Z5797,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R (R Z4358 u91 91) u120 120),(R Z7195 u80 80),Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5112 u84 84) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R (R Z5485 u91 91) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3437,Z6720,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,Z6834,(R u65 Z31 65)⟩,⟨Z885,Z4594,(R Z7479 u80 80),Z885⟩,⟨Z1820,(R Z5220 u91 91),Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z5628,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z3864,Z6931,Z287⟩,⟨(R (R Z1102 u30 30) u54 54),Z4930,Z7747,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z5718,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,(R Z4242 u120 120),(R Z7077 u80 80),Z440⟩,⟨Z1349,(R Z5054 u120 120),Z1349,Z1349⟩,⟨(R Z2188 u110 110),(R (R Z5419 u91 91) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z5821,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z649,Z4427,Z7233,Z649⟩,⟨Z1606,(R (R Z5133 u84 84) u100 100),Z1606,Z1606⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5509 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z6741,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z6858,(R u65 Z65 65)⟩,⟨Z940,(R Z4639 u120 120),Z7524,Z940⟩,⟨Z1885,(R Z5249 u100 100),Z1885,Z1885⟩,⟨Z2605,(R Z5654 u100 100),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),Z4068,Z6976,(R u7 Z317 7)⟩,⟨Z1129,(R Z4950 u90 90),Z7823,Z1129⟩,⟨Z2024,(R (R Z5354 u90 90) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2869 127),Z5745,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z493,(R Z4278 u90 90),Z7103,Z493⟩,⟨Z1401,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1401,Z1401⟩,⟨Z2222,(R (R Z5445 u91 91) u100 100),Z2222,Z2222⟩,⟨(R u64 (R Z3289 u63 63) 64),Z5855,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4474 u100 100),Z7267,(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1678 1),(R Z5151 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2423,(R Z5548 u120 120),Z2423,Z2423⟩,⟨Z3530,Z6758,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,Z6885,(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z4687,Z7593,Z987⟩,⟨Z1921,Z5275,Z1921,Z1921⟩,⟨(R u116 Z2648 116),(R Z5672 u100 100),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z334,(R Z4136 u84 84),Z7039,Z334⟩,⟨(R u71 Z1171 71),(R Z4992 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5374 u90 90),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2952 121),Z5770,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4324 u91 91) u100 100),Z7147,(R u12 Z552 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5090 u84 84) u91 91) u100 100),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2242,(R Z5465 u91 91),Z2242,Z2242⟩,⟨Z3373,Z6030,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4499 u100 100),(R Z7300 u80 80),(R u71 Z751 71)⟩,⟨Z1729,(R Z5170 u84 84),Z1729,Z1729⟩,⟨(R u127 Z2441 127),(R Z5588 u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3579,(R Z6783 u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,Z6810,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4562,(R Z7448 u80 80),(R u65 Z853 65)⟩,⟨Z1787,(R Z5199 u90 90),Z1787,Z1787⟩,⟨Z2507,Z5613,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z6909,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R Z4911 u84 84),Z7689,Z1073⟩,⟨Z1966,Z5308,Z1966,Z1966⟩,⟨Z2749,(R (R Z5695 u100 100) u120 120),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z401 1),(R Z4183 u84 84),Z7061,(R u1 Z401 1)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5397 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z5802,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R Z4363 u91 91),Z7203,Z621⟩,⟨Z1564,(R Z5118 u84 84),Z1564,Z1564⟩,⟨(R u12 Z2262 12),(R Z5490 u91 91),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3446,Z6726,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z6840,Z35⟩,⟨(R (R Z912 u84 84) u90 90),Z4599,Z7494,(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5233,Z1827,Z1827⟩,⟨Z2560,Z5633,Z2560,Z2560⟩⟩,⟨⟨Z291,Z3881,(R Z6936 u80 80),Z291⟩,⟨Z1108,(R (R Z4937 u90 90) u91 91),Z7755,Z1108⟩,⟨(R u7 Z1996 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),(R Z5722 u120 120),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z454 12),Z4247,Z7083,(R u12 Z454 12)⟩,⟨Z1359,(R Z5060 u84 84),Z1359,Z1359⟩,⟨Z2204,(R (R Z5428 u91 91) u120 120),Z2204,Z2204⟩,⟨(R u127 Z3257 127),(R Z5832 u120 120),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z653,Z4444,Z7241,Z653⟩,⟨Z1637,(R Z5138 u84 84),Z1637,Z1637⟩,⟨(R Z2321 u61 61),(R Z5522 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z6745,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z6864,(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4651,Z7542,(R (R Z967 u84 84) u91 91)⟩,⟨Z1897,(R Z5253 u100 100),Z1897,Z1897⟩,⟨Z2632,(R Z5658 u100 100),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4088,Z6988,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z4959 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5358 u90 90) u100 100),Z2044,Z2044⟩,⟨Z2888,Z5755,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z500 12),(R Z4288 u90 90),Z7118,(R u12 Z500 12)⟩,⟨Z1405,(R (R Z5077 u84 84) u90 90),Z1405,Z1405⟩,⟨Z2226,(R (R Z5449 u91 91) u100 100),Z2226,Z2226⟩,⟨Z3325,(R Z5866 u120 120),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R Z4478 u100 100),Z7274,(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5155 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z5557,Z2428,Z2428⟩,⟨Z3545,Z6763,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3783,Z6889,(R u12 Z158 12)⟩,⟨(R Z996 u52 52),(R Z4699 u120 120),Z7607,(R Z996 u52 52)⟩,⟨Z1925,Z5280,Z1925,Z1925⟩,⟨Z2657,(R Z5676 u100 100),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),(R Z4147 u84 84),Z7043,(R u7 Z339 7)⟩,⟨Z1182,(R Z4996 u100 100),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5378 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z5776 u120 120),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4336 u91 91),Z7154,(R u12 Z557 12)⟩,⟨Z1447,(R (R Z5094 u84 84) u91 91),Z1447,Z1447⟩,⟨(R u12 Z2246 12),(R (R Z5470 u91 91) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3382,Z6138,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4503 u100 100) u120 120),Z7354,(R u12 Z771 12)⟩,⟨Z1743,(R (R Z5175 u84 84) u120 120),Z1743,Z1743⟩,⟨Z2449,(R Z5592 u100 100),Z2449,Z2449⟩,⟨Z3594,(R Z6787 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z6815,(R u65 Z22 65)⟩,⟨Z864,Z4568,(R Z7462 u80 80),Z864⟩,⟨Z1805,(R Z5206 u90 90),Z1805,Z1805⟩,⟨(R u57 Z2521 57),Z5618,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z262,Z3837,Z6918,Z262⟩,⟨Z1077,(R Z4915 u84 84),Z7706,Z1077⟩,⟨(R Z1974 u110 110),(R (R Z5316 u90 90) u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2761,(R Z5700 u100 100),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),(R Z4207 u100 100),Z7065,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5037,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,(R Z5401 u90 90),Z2164,Z2164⟩,⟨(R u121 Z3058 121),Z5807,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z629,Z4386,Z7216,Z629⟩,⟨Z1581,(R (R Z5124 u84 84) u120 120),Z1581,Z1581⟩,⟨Z2280,(R (R Z5496 u91 91) u120 120),Z2280,Z2280⟩,⟨Z3454,Z6732,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,Z6844,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4614,Z7508,(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,Z5239,Z1836,Z1836⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5640 u120 120),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3939,(R Z6942 u80 80),Z296⟩,⟨Z1115,(R Z4942 u90 90),Z7782,Z1115⟩,⟨(R u71 Z2012 71),(R Z5345 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2832,Z5730,Z2832,Z2832⟩⟩,⟨⟨Z473,(R Z4260 u90 90),Z7090,Z473⟩,⟨Z1365,(R Z5064 u84 84),Z1365,Z1365⟩,⟨Z2212,(R Z5434 u91 91),Z2212,Z2212⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5840 u120 120),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4459 u120 120),Z7250,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5142 u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2339,(R Z5526 u100 100),Z2339,Z2339⟩,⟨Z3509,Z6750,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3753,Z6870,Z88⟩,⟨Z972,(R Z4662 u120 120),Z7578,Z972⟩,⟨Z1902,Z5259,Z1902,Z1902⟩,⟨(R Z2638 u52 52),(R Z5663 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4115,Z6996,(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4976 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R Z5363 u90 90),Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z5761,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4300 u90 90),Z7129,(R Z541 u76 76)⟩,⟨Z1409,(R (R Z5081 u84 84) u90 90),Z1409,Z1409⟩,⟨Z2234,(R Z5454 u91 91),Z2234,Z2234⟩,⟨Z3337,(R Z5970 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R Z4486 u100 100),Z7280,(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5160 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,(R Z5569 u120 120),Z2432,Z2432⟩,⟨Z3563,Z6772,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3789,Z6893,(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,(R Z4711 u120 120),Z7618,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),Z5285,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z5681 u100 100),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4156 u84 84),Z7048,(R u7 Z343 7)⟩,⟨Z1195,Z5002,Z1195,Z1195⟩,⟨(R u121 Z2115 121),(R Z5383 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5783 u120 120),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4343 u91 91),Z7167,(R u12 Z561 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5098 u84 84) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2250,(R Z5475 u91 91),Z2250,Z2250⟩,⟨Z3388,Z6410,Z3388,Z3388⟩⟩,⟨⟨Z811,(R Z4508 u100 100),(R Z7401 u80 80),Z811⟩,⟨Z1756,(R (R Z5180 u84 84) u120 120),Z1756,Z1756⟩,⟨(R u64 Z2462 64),(R Z5596 u100 100),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3611,Z6793,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z6799,(R u1 Z11 1)⟩,⟨(R u1 Z827 1),Z4531,(R Z7419 u80 80),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),(R Z5188 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2476 u46 46),(R Z5605 u120 120),(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3806,Z6898,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1053,(R Z4904 u84 84),Z7638,Z1053⟩,⟨Z1953,Z5294,Z1953,Z1953⟩,⟨Z2735,(R Z5687 u100 100),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z4166 u84 84),Z7054,(R u71 Z366 71)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨(R u121 Z2125 121),(R Z5388 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z5793 u120 120),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4354 u91 91),(R Z7192 u80 80),(R u12 Z569 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5105 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R Z5482 u91 91),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3432,(R Z6716 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,Z6826,(R u65 Z28 65)⟩,⟨Z877,Z4583,(R Z7470 u80 80),Z877⟩,⟨(R Z1816 u100 100),(R Z5216 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2542 121),Z5623,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z3858,Z6926,Z270⟩,⟨(R Z1099 u54 54),(R Z4921 u90 90),Z7742,(R Z1099 u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),Z5710,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4227,(R Z7073 u80 80),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R Z5048 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2185 u110 110),(R (R Z5412 u90 90) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u116 Z3117 116),Z5817,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z644,(R Z4411 u120 120),Z7223,Z644⟩,⟨(R u127 Z1594 127),(R (R Z5130 u84 84) u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2295,(R (R Z5503 u91 91) u120 120),Z2295,Z2295⟩,⟨Z3470,Z6738,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z6852,(R u65 Z62 65)⟩,⟨Z924,Z4627,Z7517,Z924⟩,⟨Z1873,Z5245,Z1873,Z1873⟩,⟨(R u116 Z2598 116),Z5648,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4052 u84 84),Z6972,(R u7 Z310 7)⟩,⟨(R Z1126 u94 94),(R Z4947 u90 90),Z7804,(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5350 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2865 127),(R Z5740 u120 120),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4271 u90 90),Z7100,(R (R Z490 u76 76) u90 90)⟩,⟨Z1398,(R Z5069 u84 84),Z1398,Z1398⟩,⟨Z2219,(R Z5441 u91 91),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z5847 u120 120),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4470 u100 100),Z7261,(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5148 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2347 u125 125),Z5535,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,Z6755,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,Z6878,(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z4679,Z7590,Z981⟩,⟨Z1914,Z5270,Z1914,Z1914⟩,⟨(R u116 Z2645 116),(R Z5668 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4129 u84 84) u91 91),Z7028,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z4988 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5370 u90 90) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5766,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4316 u91 91),Z7136,(R u12 Z549 12)⟩,⟨(R u12 Z1414 12),(R (R Z5086 u84 84) u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2239,(R (R Z5461 u91 91) u120 120),Z2239,Z2239⟩,⟨Z3353,Z6010,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R Z4494 u100 100),(R Z7294 u80 80),(R u71 Z746 71)⟩,⟨Z1724,(R Z5167 u84 84),Z1724,Z1724⟩,⟨Z2438,Z5582,Z2438,Z2438⟩,⟨Z3570,(R Z6779 u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,Z6806,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4544 u120 120),(R Z7440 u80 80),(R u65 Z847 65)⟩,⟨Z1770,(R Z5195 u90 90),Z1770,Z1770⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z5610,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,Z6905,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z4908 u84 84),Z7647,Z1067⟩,⟨Z1960,Z5301,Z1960,Z1960⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5691 u100 100),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R (R Z4179 u84 84) u120 120),Z7058,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),Z5023,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2136,(R Z5393 u90 90),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z5798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z603,(R (R Z4359 u91 91) u120 120),(R Z7197 u80 80),Z603⟩,⟨(R Z1499 u125 125),(R Z5113 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2259,(R Z5486 u91 91),Z2259,Z2259⟩,⟨Z3439,Z6721,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,Z6835,(R u65 Z32 65)⟩,⟨Z897,Z4595,(R Z7483 u80 80),Z897⟩,⟨Z1822,(R Z5223 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2550 121),(R Z5629 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z288,Z3866,(R Z6932 u80 80),Z288⟩,⟨Z1103,Z4931,Z7748,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z5719,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4243 u120 120),(R Z7078 u80 80),(R u12 Z443 12)⟩,⟨Z1352,(R (R Z5057 u84 84) u90 90),Z1352,Z1352⟩,⟨Z2189,(R Z5424 u91 91),Z2189,Z2189⟩,⟨(R u127 Z3254 127),(R Z5825 u120 120),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z650,Z4430,Z7234,Z650⟩,⟨Z1614,(R (R Z5134 u84 84) u100 100),Z1614,Z1614⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5518 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,Z6742,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z6859,(R u65 Z66 65)⟩,⟨Z943,Z4643,Z7526,Z943⟩,⟨Z1893,(R Z5250 u100 100),Z1893,Z1893⟩,⟨Z2611,(R Z5655 u100 100),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),(R Z4076 u100 100),Z6977,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z4954 u91 91) u100 100),Z7833,(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5355 u90 90) u100 100),Z2030,Z2030⟩,⟨(R Z2874 u120 120),Z5748,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4280 u90 90),Z7104,(R u12 Z496 12)⟩,⟨(R u12 Z1402 12),(R (R Z5074 u84 84) u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2223,(R (R Z5446 u91 91) u100 100),Z2223,Z2223⟩,⟨Z3318,Z5858,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4475 u100 100),Z7268,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5152 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u63 63),Z5549,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3531,Z6759,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3778,(R Z6886 u80 80),Z141⟩,⟨(R Z992 u52 52),Z4688,Z7594,(R Z992 u52 52)⟩,⟨Z1922,Z5277,Z1922,Z1922⟩,⟨(R u116 Z2649 116),(R Z5673 u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),Z7040,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z4993 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z5375 u90 90),Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z5771 u120 120),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4326 u91 91),Z7148,(R u12 Z553 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5091 u84 84) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2243,(R Z5466 u91 91),Z2243,Z2243⟩,⟨Z3375,Z6054,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z759 12),(R Z4500 u100 100),(R Z7302 u80 80),(R u12 Z759 12)⟩,⟨Z1732,(R Z5172 u84 84),Z1732,Z1732⟩,⟨(R u127 Z2443 127),(R Z5589 u100 100),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3589,(R Z6784 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z6811,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4563,(R Z7452 u80 80),(R u65 Z854 65)⟩,⟨Z1788,(R Z5200 u90 90),Z1788,Z1788⟩,⟨(R u57 Z2509 57),(R Z5614 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3829,Z6911,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z4912 u84 84),Z7690,Z1074⟩,⟨Z1969,(R Z5310 u120 120),Z1969,Z1969⟩,⟨Z2755,(R Z5696 u100 100),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z402 1),(R Z4191 u90 90),Z7062,(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5033 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2160 u58 58),(R Z5398 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),Z5803,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,(R Z4364 u91 91),Z7204,Z625⟩,⟨Z1565,(R Z5119 u84 84),Z1565,Z1565⟩,⟨Z2269,(R (R Z5491 u91 91) u120 120),Z2269,Z2269⟩,⟨Z3447,Z6727,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z6841,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),Z4603,Z7497,(R Z913 u84 84)⟩,⟨Z1829,(R Z5235 u100 100),Z1829,Z1829⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5634,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3887,(R Z6938 u80 80),Z293⟩,⟨Z1109,(R Z4938 u90 90),Z7759,Z1109⟩,⟨(R u7 Z1997 7),(R Z5342 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2821 u120 120),Z5723,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u12 Z456 12),Z4248,Z7084,(R u12 Z456 12)⟩,⟨Z1361,(R (R Z5061 u84 84) u100 100),Z1361,Z1361⟩,⟨Z2207,(R Z5429 u91 91),Z2207,Z2207⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5833,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,Z4451,Z7243,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5139 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2332,(R Z5523 u100 100),Z2332,Z2332⟩,⟨Z3505,Z6747,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z6865,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4654,Z7548,(R (R Z968 u84 84) u91 91)⟩,⟨Z1898,(R Z5254 u100 100),Z1898,Z1898⟩,⟨Z2633,(R Z5659 u100 100),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z4092,Z6993,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z4963 u91 91) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R (R Z5359 u90 90) u100 100),Z2047,Z2047⟩,⟨(R u64 Z2898 64),Z5756,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4291 u90 90),Z7120,(R u12 Z503 12)⟩,⟨(R u12 Z1406 12),(R (R Z5078 u84 84) u90 90),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2230,(R (R Z5450 u91 91) u100 100),Z2230,Z2230⟩,⟨Z3326,(R Z5869 u120 120),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4480 u100 100),Z7275,(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5157 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z5564,Z2429,Z2429⟩,⟨Z3546,(R Z6764 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3784,Z6890,(R u12 Z159 12)⟩,⟨Z1023,Z4703,Z7608,Z1023⟩,⟨Z1928,Z5281,Z1928,Z1928⟩,⟨Z2665,(R (R Z5677 u100 100) u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),(R Z4150 u84 84),Z7045,(R u7 Z340 7)⟩,⟨Z1183,(R Z4998 u100 100),Z1183,Z1183⟩,⟨(R u57 Z2100 57),(R (R Z5379 u90 90) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),Z5777,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4338 u91 91),Z7155,(R u12 Z558 12)⟩,⟨Z1461,(R (R Z5095 u84 84) u91 91),Z1461,Z1461⟩,⟨Z2247,(R Z5471 u91 91),Z2247,Z2247⟩,⟨Z3384,Z6202,Z3384,Z3384⟩⟩,⟨⟨Z773,(R (R Z4504 u100 100) u120 120),Z7357,Z773⟩,⟨Z1744,(R Z5176 u84 84),Z1744,Z1744⟩,⟨Z2454,(R Z5593 u100 100),Z2454,Z2454⟩,⟨Z3595,(R Z6788 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z6818,(R u65 Z23 65)⟩,⟨Z869,Z4571,(R Z7463 u80 80),Z869⟩,⟨Z1808,(R (R Z5210 u91 91) u100 100),Z1808,Z1808⟩,⟨(R u57 Z2522 57),Z5619,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z265,Z3839,Z6919,Z265⟩,⟨Z1079,(R Z4916 u84 84),Z7708,Z1079⟩,⟨(R Z1975 u110 110),(R (R Z5317 u90 90) u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2764,(R (R Z5702 u100 100) u120 120),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R Z7068 u80 80),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5038,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,(R (R Z5405 u90 90) u120 120),Z2166,Z2166⟩,⟨Z3071,(R Z5808 u120 120),Z3071,Z3071⟩⟩,⟨⟨Z631,Z4388,Z7217,Z631⟩,⟨Z1582,(R Z5125 u84 84),Z1582,Z1582⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5497 u91 91),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3455,(R Z6733 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z6845,(R u1 Z41 1)⟩,⟨Z917,Z4615,Z7512,Z917⟩,⟨(R Z1839 u52 52),Z5240,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5641,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3947,Z6949,Z297⟩,⟨Z1118,(R Z4943 u90 90),Z7797,Z1118⟩,⟨(R u71 Z2013 71),(R Z5346 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2838,Z5732,Z2838,Z2838⟩⟩,⟨⟨Z484,(R Z4262 u90 90),Z7091,Z484⟩,⟨Z1394,(R Z5065 u84 84),Z1394,Z1394⟩,⟨Z2213,(R Z5435 u91 91),Z2213,Z2213⟩,⟨(R u127 (R Z3263 u125 125) 127),Z5841,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4460 u120 120),Z7251,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5143 u84 84),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5527 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3512,Z6751,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,Z6871,(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z4663 u120 120),Z7581,Z973⟩,⟨Z1903,Z5261,Z1903,Z1903⟩,⟨(R u116 Z2640 116),(R Z5664 u100 100),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4123 u84 84),Z7003,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z4977,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R Z5364 u90 90),Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z5762,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4303 u90 90) u120 120),Z7130,(R (R Z543 u76 76) u91 91)⟩,⟨(R u12 Z1410 12),(R (R Z5082 u84 84) u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2235,(R Z5457 u91 91),Z2235,Z2235⟩,⟨Z3339,Z5978,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R Z4487 u100 100),Z7283,(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5161 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2433 127),Z5570,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3564,Z6773,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3792,Z6894,(R (R Z189 u76 76) u100 100)⟩,⟨Z1041,Z4715,Z7619,Z1041⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5289 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R Z5682 u100 100),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4160 u84 84),Z7049,(R u7 Z344 7)⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R Z5384 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5784,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4344 u91 91),Z7184,(R u12 Z563 12)⟩,⟨(R Z1473 u61 61),(R (R (R Z5099 u84 84) u91 91) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u12 Z2251 12),(R Z5476 u91 91),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3390,Z6614,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4515,(R Z7407 u80 80),(R u1 Z814 1)⟩,⟨Z1758,(R Z5181 u84 84),Z1758,Z1758⟩,⟨Z2463,Z5598,Z2463,Z2463⟩,⟨Z3613,Z6794,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38168 ok38168)
