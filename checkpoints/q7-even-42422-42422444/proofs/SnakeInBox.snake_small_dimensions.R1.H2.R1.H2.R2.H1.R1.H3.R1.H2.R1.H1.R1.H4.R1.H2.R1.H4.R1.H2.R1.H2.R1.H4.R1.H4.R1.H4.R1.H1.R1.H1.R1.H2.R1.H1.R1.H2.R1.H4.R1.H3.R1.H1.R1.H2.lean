import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s23067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874344) (lf 57349) (lf 57349)) (node (lf 96768634470540) (lf 8412679177889687191624) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728659) (lf 909835988728627270) (lf 1728659) (lf 1728659)) (lf 3211559)) (node (node (lf 42334217805837) (lf 15301640288) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 104465953783870) (lf 105015777091751) (lf 105015777091751)) (lf 53332690018385) (lf 3359063)) (node (node (lf 10256777031044682629126) (lf 864785690750451752) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187618913386528) (lf 7010528436916257636364) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 13355938164155175485482) (lf 11543830572)) (node (node (lf 11476983971) (lf 1116987273641558060) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 7453232287984164061210) (lf 14564270279) (lf 14564270279)) (lf 16577650871) (lf 1053944574500093963))) (node (node (node (lf 1597573) (lf 12214435894) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 8634112172065223917654) (lf 12819243183) (lf 12819243183)) (lf 122610110881991) (lf 3178801)) (node (node (lf 1187979) (lf 837764092583575580) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 972886380290703430) (lf 16711688377) (lf 16711688377)) (lf 15504007363) (lf 3539301)) (node (node (lf 837756402512576650) (lf 102261024309288) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 855768595756695572) (lf 13356277955) (lf 13356277955)) (lf 13429720636300764741676) (lf 1106016)) (node (node (lf 1368103) (lf 8412553067204515938358) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7453340377673756033056) (lf 44535388921925) (lf 44535388921925)) (lf 210014640521278) (lf 1035937874518523976))) (node (node (node (lf 4630683653) (lf 136351925076026) (lf 4630683653) (lf 4630683653)) (node (lf 11215908654132681310224) (lf 909809597228335126) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 9076798001593970114710) (lf 3277119)) (node (node (lf 2214731789) (lf 900822184887795740) (lf 2214731789) (lf 2214731789)) (node (lf 104466155389082) (lf 792710503452540940) (lf 104466155389082) (lf 104466155389082)) (lf 13208400242012121219110) (lf 3391859)) (node (node (lf 6375858207) (lf 128649974612008) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 972868784883023892) (lf 125907571875973) (lf 125907571875973)) (lf 15973613744) (lf 5100503051)) (node (node (lf 162730472685604) (lf 1035927976699134006) (lf 162730472685604) (lf 162730472685604)) (node (lf 7449731143) (lf 7453340379872779288612) (lf 7449731143) (lf 7449731143)) (lf 3244303) (lf 125351037239307))) (node (node (node (lf 79174032212100) (lf 136352864600136) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388627) (lf 909817293809729572) (lf 12282388627) (lf 12282388627)) (lf 136354006221000) (lf 3342663)) (node (node (lf 7674638256168252833928) (lf 109957605818396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115691405487) (lf 7674539165976971395084) (lf 106115691405487) (lf 106115691405487)) (lf 15504023753) (lf 3473789)) (node (node (lf 10625612834976808796176) (lf 837764094328520748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7896134315035445444742) (lf 8191102048734865047574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 991349) (lf 819749693805658119)) (node (node (lf 8633913991695749628042) (lf 1053944574500241466) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 7010555475006696325162) (lf 53331750363153) (lf 53331750363153)) (lf 3277083) (lf 688156)))) (node (node (node (node (lf 548871) (lf 102266124582956) (lf 548871) (lf 548871)) (node (lf 3288719403) (lf 125351037141068) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 7674728344649111994430) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3326247)) (node (node (lf 81000834017453136398098442) (lf 126459138850916) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802102669463) (lf 114361558433872) (lf 135802102669463) (lf 135802102669463)) (lf 1585320401457315920) (lf 3277151)) (node (node (lf 118209782145171) (lf 94564442800168) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288670369) (lf 7453277316283856453644) (lf 106115288670369) (lf 106115288670369)) (lf 129207851638955) (lf 12483354682)) (node (node (lf 15235113123) (lf 9150548925446248644652) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 7453340374375221149722) (lf 119310502109321) (lf 119310502109321)) (lf 206716307161204) (lf 105558217064459))) (node (node (node (lf 1204363) (lf 126456051843126) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 76974940913676) (lf 16040452267) (lf 16040452267)) (lf 135804250415255) (lf 3359031)) (node (node (lf 1695889) (lf 94563637493788) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 972888579313958986) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3359083)) (node (node (lf 18143888187405) (lf 105559559241768) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 936833390257324052) (lf 13624729795) (lf 13624729795)) (lf 7449927727) (lf 15435874315)) (node (node (lf 88858040197222780681601030) (lf 864791189114060854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 7674755349754201849888) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3318163) (lf 9328918604))) (node (node (node (lf 13221568645) (lf 12885688384) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 891797397742075930) (lf 12953460909) (lf 12953460909)) (lf 66526426882133) (lf 3408193)) (node (node (lf 5436088337) (lf 1026922976333217820) (lf 5436088337) (lf 5436088337)) (node (lf 4094124061) (lf 891789696731086860) (lf 4094124061) (lf 4094124061)) (lf 15504007335) (lf 3408249)) (node (node (lf 14966595743) (lf 1035945568885194792) (lf 14966595743) (lf 14966595743)) (node (lf 1026930679425286276) (lf 909831583300042772) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 974899) (lf 6442680331)) (node (node (lf 58827831877675) (lf 8486529194683838267446) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 828759099599880230) (lf 14966989007) (lf 14966989007)) (lf 3178773) (lf 136348502524000))) (node (node (node (lf 109960827576454) (lf 15435874380) (lf 109960827576454) (lf 109960827576454)) (node (lf 12349489316) (lf 891803994811842598) (lf 12349489316) (lf 12349489316)) (lf 1663131) (lf 3342667)) (node (node (lf 1812127763) (lf 5637767196) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 7231844329804901122060) (lf 105015911309471) (lf 105015911309471)) (lf 2040037) (lf 3383707)) (node (node (lf 10805821584) (lf 7379562415175108132908) (lf 10805821584) (lf 10805821584)) (node (lf 8486466157489704943750) (lf 972878684648833046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147495) (lf 1116987273641295883)) (node (node (lf 26941055131661) (lf 1026922976333529146) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 7453340383171314171946) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3391773) (lf 15704342556)))) (node (node (node (node (lf 286739) (lf 11543412780) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 126450683084876) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 7969885257028256448574) (lf 48934106488855) (lf 48934106488855)) (lf 3195179)) (node (node (lf 94567664820362) (lf 136355146301546) (lf 94567664820362) (lf 94567664820362)) (node (lf 135802505322647) (lf 909831587460890686) (lf 135802505322647) (lf 135802505322647)) (lf 6913040483) (lf 3408225)) (node (node (lf 963870386419851398) (lf 864791188308672552) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115624206496) (lf 7453340366678639755276) (lf 106115624206496) (lf 106115624206496)) (lf 129207784521898) (lf 12885426187)) (node (node (lf 11611185315) (lf 8634103141776224976940) (lf 11611185315) (lf 11611185315)) (node (lf 14027399305) (lf 8781559990880253329434) (lf 14027399305) (lf 14027399305)) (lf 16712130745) (lf 1026926274868150283))) (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 972854494453497868) (lf 1450033) (lf 1450033)) (lf 122609976533143) (lf 3522871)) (node (node (lf 1302663) (lf 1116987273641295900) (lf 1302663) (lf 1302663)) (node (lf 11584834534455803985946) (lf 999917873659625560) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 13134604257418382180388) (lf 3506539)) (node (node (lf 2214846487) (lf 109957605818408) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 882793492458504212) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 16644137080)) (node (node (lf 127005875298467) (lf 8486367065097252634678) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 7453232293481722200100) (lf 5436465227) (lf 5436465227)) (lf 3178765) (lf 128652189450316))) (node (node (node (lf 882795696314450053) (lf 136352327729216) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3959873587) (lf 909815094786474016) (lf 3959873587) (lf 3959873587)) (lf 53332287332425) (lf 3547567)) (node (node (lf 11879456909) (lf 105558217064476) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 999876089398591500) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3506553)) (node (node (lf 12819095703) (lf 7084369473998944649260) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 7010456384819777716246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13651122103079349665842) (lf 128652189450268)) (node (node (lf 90068884532267569981440010) (lf 7896071256936496496698) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 891813892429758502) (lf 16040714443) (lf 16040714443)) (lf 3211543) (lf 1117021358502264843))) (node (node (node (lf 221195) (lf 786516) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 891806193835098154) (lf 1499191) (lf 1499191)) (lf 122059885199514) (lf 3490125)) (node (node (lf 14161207443) (lf 128649974611996) (lf 14161207443) (lf 14161207443)) (node (lf 864796144299262110) (lf 7969714092754625363980) (lf 864796144299262110) (lf 864796144299262110)) (lf 1925227) (lf 3539327)) (node (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 7231844337501482516506) (lf 48933703852103) (lf 48933703852103)) (lf 974935) (lf 100062001020939)) (node (node (lf 90673421238059478307651620) (lf 1035933474257207360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912791167120) (lf 7674755355251759988778) (lf 114912791167120) (lf 114912791167120)) (lf 3178785) (lf 12482723880)))) (node (node (node (node (lf 1106053) (lf 136350985551916) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 1117018059967332428) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151174) (lf 3326251)) (node (node (lf 385041) (lf 109955994943516) (lf 385041) (lf 385041)) (node (lf 9076653869361651826838) (lf 936856483760046148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15772459235) (lf 3375461)) (node (node (lf 10404098780955983101962) (lf 1026920777309929512) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 7674755338759085572108) (lf 5033730115) (lf 5033730115)) (lf 7315742765) (lf 13422911560)) (node (node (lf 15369347237) (lf 7379535399074901999670) (lf 15369347237) (lf 15369347237)) (node (lf 12175328513094859710474) (lf 7453250305681208459296) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 208914994790460) (lf 109956800512011))) (node (node (node (lf 1409392645) (lf 12483035194) (lf 1409392645) (lf 1409392645)) (node (lf 35737416572945) (lf 114358336749588) (lf 35737416572945) (lf 35737416572945)) (lf 8191327264458147414166) (lf 3506491)) (node (node (lf 1695903) (lf 100060658843676) (lf 1695903) (lf 1695903)) (node (lf 105015911211163) (lf 720652908340871180) (lf 105015911211163) (lf 105015911211163)) (lf 1892455) (lf 3309935)) (node (node (lf 4228112411) (lf 117653516156968) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 972865486348091412) (lf 55531042054213) (lf 55531042054213)) (lf 1958097) (lf 102258473926667)) (node (node (lf 1035927981531652230) (lf 100062001201206) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 8781415881189735350308) (lf 5302214727) (lf 5302214727)) (lf 3293453) (lf 128649974677515))) (node (node (node (lf 1122439) (lf 13422559304) (lf 1122439) (lf 1122439)) (node (lf 1466531) (lf 747687707224096804) (lf 1466531) (lf 1466531)) (lf 12691792317210438565960) (lf 3211591)) (node (node (lf 14026940553) (lf 1026926274868150300) (lf 14026940553) (lf 14026940553)) (node (lf 4228341815) (lf 7010456379322219577356) (lf 4228341815) (lf 4228341815)) (lf 135805726941383) (lf 3375485)) (node (node (lf 35736342749213) (lf 8412535047308448284716) (lf 35736342749213) (lf 35736342749213)) (node (lf 118211393167559) (lf 6272631657866327261206) (lf 118211393167559) (lf 118211393167559)) (lf 1859795) (lf 109955994943499)) (node (node (lf 6862972516324592599178) (lf 9150449853951027707962) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 999900283486847014) (lf 1712209) (lf 1712209)) (lf 3326231) (lf 12482723868))) (node (node (node (lf 1269899) (lf 16643981396) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 891809492369981488) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510338079) (lf 3293521)) (node (node (lf 1243008891726479364) (lf 125351037239324) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738356162593) (lf 7969732107153134878732) (lf 35738356162593) (lf 35738356162593)) (lf 61030076604459) (lf 229387)) (node (node (lf 11208532131) (lf 94564443062316) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 7969714100451206758426) (lf 13490512069) (lf 13490512069)) (lf 16712130775) (lf 102259682131975)) (node (node (lf 97318390292621) (lf 963880277192048712) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761491) (lf 7453340386469849055280) (lf 1761491) (lf 1761491)) (lf 3326241) (lf 688168))))) (node (node (node (node (node (lf 155653) (lf 15704342568) (lf 155653) (lf 155653)) (node (lf 95119165653132) (lf 1026930672914923592) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972254741) (lf 936859785516154954) (lf 48933972254741) (lf 48933972254741)) (lf 3227943)) (node (node (lf 80999653353768227677749252) (lf 15435874400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 107764488667204) (lf 105015777091735) (lf 105015777091735)) (lf 53332690018337) (lf 3490135)) (node (node (lf 10256777044238822162438) (lf 900814488306286632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691389105) (lf 7453250294686092181516) (lf 106115691389105) (lf 106115691389105)) (lf 131407411962059) (lf 11543085067)) (node (node (lf 12013854883) (lf 1026915279752036396) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 7453250302382673575962) (lf 119310502125705) (lf 119310502125705)) (lf 1117028512710705334) (lf 1053944576715079738))) (node (node (node (lf 1204359) (lf 12214501430) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 9150639020528540401750) (lf 16040468655) (lf 16040468655)) (lf 122610110881943) (lf 3211569)) (node (node (lf 1187975) (lf 864785690750451740) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 999907978054975558) (lf 136352328261814) (lf 136352328261814)) (lf 15504007331) (lf 3424615)) (node (node (lf 18143888236565) (lf 1026922976333217832) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 882790193923571732) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 786443)) (node (node (lf 30239321546787) (lf 8486340043499488362550) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 7453367399271520305184) (lf 44535388921869) (lf 44535388921869)) (lf 3195139) (lf 6443073543))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 936831194992607254) (lf 106114751783085) (lf 106114751783085)) (lf 1777753) (lf 3309887)) (node (node (lf 3288473613) (lf 102259682131996) (lf 3288473613) (lf 3288473613)) (node (lf 102816283967642) (lf 101164465160204) (lf 102816283967642) (lf 102816283967642)) (lf 13208400238163494748198) (lf 3506547)) (node (node (lf 10805829787) (lf 117653516222504) (lf 10805829787) (lf 10805829787)) (node (lf 125357748953282) (lf 909820588183601172) (lf 125357748953282) (lf 125357748953282)) (lf 958563) (lf 9328754716)) (node (node (lf 162730942472230) (lf 8486466144289054965814) (lf 162730942472230) (lf 162730942472230)) (node (lf 7449862223) (lf 7674755351953225105444) (lf 7449862223) (lf 7449862223)) (lf 3260687) (lf 126452897726560))) (node (node (node (lf 900799099506311300) (lf 688204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824099) (lf 972867688593031204) (lf 12550824099) (lf 12550824099)) (lf 16644776136) (lf 3162443)) (node (node (lf 1204243) (lf 1026930672914726940) (lf 1204243) (lf 1204243)) (node (lf 106115691405471) (lf 7969687071156861091852) (lf 106115691405471) (lf 106115691405471)) (lf 2040039) (lf 3506557)) (node (node (lf 10625756950164884652048) (lf 8412553061706957799468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486430125394151096454) (lf 7453250300183650320406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958565) (lf 94563100622859)) (node (node (lf 1417261) (lf 1026922976333430842) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 7453277332776530870314) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293467) (lf 786460)))) (node (node (node (node (lf 155659) (lf 105564659515436) (lf 155659) (lf 155659)) (node (lf 3288719399) (lf 126450682986572) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 7969876249829001691198) (lf 1761367) (lf 1761367)) (lf 3424553)) (node (node (lf 81000834017453136196747268) (lf 128658162139236) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015642841239) (lf 118759604944984) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457315872) (lf 3318163)) (node (node (lf 819742003734659206) (lf 1026915279751708712) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 869299194036617376) (lf 7969786150348663422988) (lf 869299194036617376) (lf 869299194036617376)) (lf 130857656139978) (lf 12483387450)) (node (node (lf 1351717) (lf 1026915279752134700) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 7453376403172240179226) (lf 13490495625) (lf 13490495625)) (lf 1693419988264583256) (lf 105558753935371))) (node (node (node (lf 1335435) (lf 128655075131446) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 720652915320291340) (lf 12819226791) (lf 12819226791)) (lf 122609976631495) (lf 3408183)) (node (node (lf 1302667) (lf 94564442800156) (lf 1302667) (lf 1302667)) (node (lf 32439015923739) (lf 999910177078231114) (lf 32439015923739) (lf 32439015923739)) (lf 13134604257418382426180) (lf 3391851)) (node (node (lf 10478020867438799962124) (lf 1026926274868150312) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161600707) (lf 972862187813158932) (lf 14161600707) (lf 14161600707)) (lf 13503516619794991923246) (lf 15704580202)) (node (node (lf 88859811084653856798556166) (lf 864791189650931766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 7969930276531855818784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3514795) (lf 125351037075467))) (node (node (node (lf 11074117765) (lf 125357211287616) (lf 11074117765) (lf 11074117765)) (node (lf 12953460881) (lf 909811796251590682) (lf 12953460881) (lf 12953460881)) (lf 53332287348809) (lf 3440961)) (node (node (lf 5436219409) (lf 1035930175722176540) (lf 5436219409) (lf 5436219409)) (node (lf 4362575917) (lf 909804095509004300) (lf 4362575917) (lf 4362575917)) (lf 16577847527) (lf 3424633)) (node (node (lf 10671579287) (lf 125351037239336) (lf 10671579287) (lf 10671579287)) (node (lf 125357547602052) (lf 909834881834975252) (lf 125357547602052) (lf 125357547602052)) (lf 811091) (lf 125351036682251)) (node (node (lf 90067113590792198824411146) (lf 7379562422871689527354) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 7453277330577507614758) (lf 16040730831) (lf 16040730831)) (lf 3195157) (lf 136347495694347))) (node (node (node (lf 109960827576452) (lf 15704342604) (lf 109960827576452) (lf 109960827576452)) (node (lf 1507506) (lf 909818393321357350) (lf 1507506) (lf 1507506)) (lf 14967005387) (lf 3375437)) (node (node (lf 3422740499) (lf 6443073564) (lf 3422740499) (lf 3422740499)) (node (lf 7084410014100092207262) (lf 7305631306099873546252) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1876169) (lf 3408255)) (node (node (lf 12886220958) (lf 864785691555921964) (lf 12886220958) (lf 12886220958)) (node (lf 1646665) (lf 7453340372176197894166) (lf 1646665) (lf 1646665)) (lf 8121147479) (lf 837769595577647158)) (node (node (lf 24741897609229) (lf 900825484228100160) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 8781505956480817807402) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3473693) (lf 16643981340)))) (node (node (node (node (lf 548883) (lf 11543511084) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 128649974775884) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 7674755366246876266558) (lf 52232641470535) (lf 52232641470535)) (lf 3244331)) (node (node (lf 94567463469188) (lf 94560953106460) (lf 94567463469188) (lf 94567463469188)) (node (lf 7010591510958326464662) (lf 936853185225162814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181475939) (lf 3440993)) (node (node (lf 7896026205551422750854) (lf 100060658843688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115221553312) (lf 7453367388276404027404) (lf 106115221553312) (lf 106115221553312)) (lf 1071985919098699946) (lf 13422362631)) (node (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 6272631663363885400096) (lf 14564270217) (lf 14564270217)) (lf 16711884985) (lf 1053947873035026443))) (node (node (node (lf 1597603) (lf 12482871354) (lf 1597603) (lf 1597603)) (node (lf 35737416622121) (lf 107761266884628) (lf 35737416622121) (lf 35737416622121)) (lf 135804653068439) (lf 3359035)) (node (node (lf 1433735) (lf 837769590141796380) (lf 1433735) (lf 1433735)) (node (lf 11584834533905444192282) (lf 1071975467697684568) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15369789605) (lf 3539307)) (node (node (lf 4228128799) (lf 1026930672914726952) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128323) (lf 891800691847462932) (lf 46734412128323) (lf 46734412128323)) (lf 16040911055) (lf 9328459804)) (node (node (lf 819750800901554310) (lf 9150449851752004452406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 7010528450110397169700) (lf 5436465223) (lf 5436465223)) (lf 3195149) (lf 136347495530507))) (node (node (node (lf 188423) (lf 13422395464) (lf 188423) (lf 188423)) (node (lf 3691405331) (lf 936836692550746144) (lf 3691405331) (lf 3691405331)) (lf 66526963769429) (lf 3227973)) (node (node (lf 14026940557) (lf 105558753935388) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 1071933684510261260) (lf 35738356244535) (lf 35738356244535)) (lf 15503777959) (lf 3539321)) (node (node (lf 14966579351) (lf 7379517379178834346028) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 7453178242589612261398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023651) (lf 136347495137291)) (node (node (lf 129204361732267) (lf 864793389479493690) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 909828290939273254) (lf 14966972615) (lf 14966972615)) (lf 3227927) (lf 327708))) (node (node (node (lf 352267) (lf 15301640276) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 909820592344612906) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3178833)) (node (node (lf 12013756563) (lf 125351037141020) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 6272631652368769122316) (lf 864796144030826654) (lf 864796144030826654)) (lf 61030211084331) (lf 1105931)) (node (node (lf 2617548835) (lf 8486367059599694495788) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 7305631313796454940698) (lf 48933703852101) (lf 48933703852101)) (lf 974903) (lf 1026920777309929483)) (node (node (lf 90673421238057828838834188) (lf 1026926274868412480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 8191264189316566958122) (lf 1728595) (lf 1728595)) (lf 3211553) (lf 12885426216)))) (node (node (node (node (lf 1138821) (lf 102266795671606) (lf 1138821) (lf 1138821)) (node (lf 7449600047) (lf 1053968763756265548) (lf 7449600047) (lf 7449600047)) (lf 103367511432038939215151126) (lf 3391789)) (node (node (lf 647185) (lf 5100601372) (lf 647185) (lf 647185)) (node (lf 9076653868811560468630) (lf 972885280779075652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789635) (lf 3391845)) (node (node (lf 10404224882845128286218) (lf 864793387331960872) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 5033746499) (lf 8781559983183671934988) (lf 5033746499) (lf 5033746499)) (lf 7315693645) (lf 1105996)) (node (node (lf 125905692565637) (lf 837769591349788726) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 7453277327278972731424) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7449862207) (lf 963880280480464968))) (node (node (node (lf 2483134469) (lf 125356808634426) (lf 2483134469) (lf 2483134469)) (node (lf 91880723694654925561987088) (lf 118756383326228) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 9076798002144061571222) (lf 3522875)) (node (node (lf 1695919) (lf 100061195714588) (lf 1695919) (lf 1695919)) (node (lf 102816351084699) (lf 738667307118788620) (lf 102816351084699) (lf 102816351084699)) (lf 56631493189671) (lf 3342703)) (node (node (lf 6375596059) (lf 6443073576) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 909817289648668692) (lf 55531042086981) (lf 55531042086981)) (lf 1958065) (lf 102263909990428)) (node (node (lf 8486322024707295297670) (lf 1026920777310109750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 7010555471708161441828) (lf 6375989323) (lf 6375989323)) (lf 3326221) (lf 128652189450324))) (node (node (node (lf 1237127) (lf 125357748158536) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 765702105733611556) (lf 1466515) (lf 1466515)) (lf 136903762043081) (lf 3227975)) (node (node (lf 11879587985) (lf 1035933474257109020) (lf 11879587985) (lf 11879587985)) (node (lf 4228309039) (lf 7231817308207136849932) (lf 4228309039) (lf 4228309039)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 53328528793629) (lf 8486322023603420708908) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023060679) (lf 7453223278585886048278) (lf 127008023060679) (lf 127008023060679)) (lf 1859763) (lf 5100601355)) (node (node (lf 8633859947400709554314) (lf 102260219150394) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412365) (lf 1071957877524906022) (lf 53331750412365) (lf 53331750412365)) (lf 3162395) (lf 12885426204))) (node (node (node (lf 1400971) (lf 14362083414) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503480342) (lf 909823890879496240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12913153249393488019486) (lf 3342673)) (node (node (lf 10182981046450943836164) (lf 1035953265466703900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441187619047702576) (lf 828753600296828940) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13355938164705535475786) (lf 1105960)) (node (node (lf 11476967587) (lf 1026915279751970860) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 6272631660065350516762) (lf 110514274869385) (lf 110514274869385)) (lf 16712130743) (lf 102259682131979)) (node (node (lf 95119232770189) (lf 109957605851208) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 909831590682116158) (lf 14430134467) (lf 14430134467)) (lf 3195173) (lf 14362001448))))) (node (node (node (node (node (lf 286725) (lf 16643981352) (lf 286725) (lf 286725)) (node (lf 96768634421388) (lf 8634103157169387765832) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308436063486623812) (lf 7305793463174249873470) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260711)) (node (node (lf 81000833945388945089052676) (lf 15704342624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505339063) (lf 108864000294982) (lf 135802505339063) (lf 135802505339063)) (lf 53332689952801) (lf 3178841)) (node (node (lf 10256777044239291965446) (lf 94563100622888) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691389089) (lf 7969759128750899150860) (lf 106115691389089) (lf 106115691389089)) (lf 131407411962027) (lf 11543863340)) (node (node (lf 15235080355) (lf 1035922479140995116) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 7453277323980437848090) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 1116994970222805003))) (node (node (node (lf 1335431) (lf 12214599734) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 8634112179761805312100) (lf 11745452199) (lf 11745452199)) (lf 135804250415303) (lf 3244337)) (node (node (lf 1302673) (lf 900814488306286620) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 1071965572093034566) (lf 1531963) (lf 1531963)) (lf 15772442819) (lf 3457383)) (node (node (lf 18143888236557) (lf 105558217064488) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 891797393312530452) (lf 14161584323) (lf 14161584323)) (lf 7449960551) (lf 15301927012)) (node (node (lf 56628003282983) (lf 9150422830154240180278) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 7969876233336327274528) (lf 42336231399437) (lf 42336231399437)) (lf 3227907) (lf 9060483148))) (node (node (node (lf 9463472261) (lf 12885524544) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 972859992011636758) (lf 11879702701) (lf 11879702701)) (lf 53332287348821) (lf 3350935)) (node (node (lf 5435957261) (lf 102260219002908) (lf 5435957261) (lf 5435957261)) (node (lf 4362575931) (lf 855760899175251980) (lf 4362575931) (lf 4362575931)) (lf 16040911075) (lf 3252619)) (node (node (lf 10805829783) (lf 6443139112) (lf 10805829783) (lf 10805829783)) (node (lf 109964384813188) (lf 909823886718533652) (lf 109964384813188) (lf 109964384813188)) (lf 974947) (lf 5637373963)) (node (node (lf 162730942472228) (lf 9150548930943806783542) (lf 162730942472228) (lf 162730942472228)) (node (lf 14027448523) (lf 828755801064947750) (lf 14027448523) (lf 14027448523)) (lf 3293455) (lf 128649974775819))) (node (node (node (lf 900799099506311300) (lf 786508) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824083) (lf 101166210940966) (lf 12550824083) (lf 12550824083)) (lf 1826971) (lf 3195211)) (node (node (lf 1543675923) (lf 1035937872303685660) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372703) (lf 6272613637970259607564) (lf 106115691372703) (lf 106115691372703)) (lf 1892553) (lf 3539325)) (node (node (lf 10625756967207516225552) (lf 8486340038001930223660) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466154191170060422) (lf 7453277321781414592534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 958549) (lf 94564442800139)) (node (node (lf 26941055131685) (lf 1035930175722389562) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 7969786166841337839658) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326235) (lf 15301640220)))) (node (node (node (node (lf 286731) (lf 109962706092076) (lf 286731) (lf 286731)) (node (lf 4228259887) (lf 1053959967663112268) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 7453376422963449479230) (lf 52232775721031) (lf 52232775721031)) (lf 3457321)) (node (node (lf 774698310208405636) (lf 136354743648356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642742935) (lf 882809989696618558) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401054597152) (lf 3342687)) (node (node (lf 963857191810515078) (lf 1116987273641295912) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115624272048) (lf 882806691430170636) (lf 106115624272048) (lf 106115624272048)) (lf 130857656139946) (lf 12885426183)) (node (node (lf 55528357437477) (lf 1035922479141093420) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 7674755346455666966554) (lf 14564335817) (lf 14564335817)) (lf 206716307144792) (lf 963875879145439243))) (node (node (node (lf 1597579) (lf 136351656640566) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 891789701160681484) (lf 16040452263) (lf 16040452263)) (lf 118211661586583) (lf 3424567)) (node (node (lf 1433739) (lf 1026915279751708700) (lf 1433739) (lf 1433739)) (node (lf 11584834534455804051498) (lf 1071967771116290122) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 13134604257418382426148) (lf 3441003)) (node (node (lf 1302559) (lf 109956263641128) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 765699900402040852) (lf 15235342531) (lf 15235342531)) (lf 16040943847) (lf 16644104312)) (node (node (lf 88859811120685952419553286) (lf 864791190456238134) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531337228) (lf 6272640672762163413028) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3547567) (lf 128649974611975))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 882793497022201888) (lf 864788446912544912) (lf 864788446912544912)) (lf 66526963769431) (lf 3506497)) (node (node (lf 9731940489) (lf 1116994970222805020) (lf 9731940489) (lf 9731940489)) (node (lf 4362575901) (lf 936825693675880460) (lf 4362575901) (lf 4362575901)) (lf 16040911047) (lf 3449251)) (node (node (lf 12819095707) (lf 126450683084840) (lf 12819095707) (lf 12819095707)) (node (lf 125357748953220) (lf 936859778536783892) (lf 125357748953220) (lf 125357748953220)) (lf 811059) (lf 125353654517788)) (node (node (lf 90068884478223274941366282) (lf 864793388137316410) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 855785095410728998) (lf 13893198023) (lf 13893198023)) (lf 3227925) (lf 1053967664244621323))) (node (node (node (lf 1138699) (lf 16643981388) (lf 1138699) (lf 1138699)) (node (lf 1458340) (lf 936839991085629478) (lf 1458340) (lf 1458340)) (lf 14967005339) (lf 3391821)) (node (node (lf 10403111059) (lf 125351037075484) (lf 10403111059) (lf 10403111059)) (node (lf 864796144299327662) (lf 7453205258689818394636) (lf 864796144299327662) (lf 864796144299327662)) (lf 2040009) (lf 3441023)) (node (node (lf 105563922088080) (lf 864785692092792876) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120453701) (lf 6272613645666841002010) (lf 44535120453701) (lf 44535120453701)) (lf 8121147447) (lf 900819990092513334)) (node (node (lf 26941055082509) (lf 105559559340096) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 7453367404769078444074) (lf 14027448521) (lf 14027448521)) (lf 3490077) (lf 11543085096)))) (node (node (node (node (lf 548899) (lf 125355869110316) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 1035953265466703948) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470487) (lf 7969930293024530235454) (lf 52232641470487) (lf 52232641470487)) (lf 3260715)) (node (node (lf 139275) (lf 102258474024988) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 972881982244192318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7181492323) (lf 3490145)) (node (node (lf 1269787) (lf 100061195714600) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 7453376395475658784780) (lf 1597507) (lf 1597507)) (lf 7315742821) (lf 13422878792)) (node (node (lf 15369281699) (lf 8634112148975479734316) (lf 15369281699) (lf 15369281699)) (node (lf 12175202411205714526218) (lf 828753601639006240) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 136905708208312) (lf 1116998268757737483))) (node (node (node (lf 7158066364012550996100) (lf 12482936890) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 108860778528788) (lf 35737416605737) (lf 35737416605737)) (lf 135804116066455) (lf 3391803)) (node (node (lf 1695879) (lf 864791188308672540) (lf 1695879) (lf 1695879)) (node (lf 105015911276715) (lf 675616911396077580) (lf 105015911276715) (lf 105015911276715)) (lf 15369543845) (lf 3342701)) (node (node (lf 6375612447) (lf 1117002666804314152) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 909815090625380372) (lf 46734412161093) (lf 46734412161093)) (lf 16040911023) (lf 94560953008139)) (node (node (lf 1035923583015338118) (lf 900819986133090358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 7453250307880231714852) (lf 6376005711) (lf 6376005711)) (lf 3244301) (lf 9060483156))) (node (node (node (lf 319495) (lf 13422461000) (lf 319495) (lf 319495)) (node (lf 1499315) (lf 972865489569775648) (lf 1499315) (lf 1499315)) (lf 66526426865737) (lf 3342661)) (node (node (lf 10805715081) (lf 963875879145439260) (lf 10805715081) (lf 10805715081)) (node (lf 4362592315) (lf 7453160222693544607756) (lf 4362592315) (lf 4362592315)) (lf 131407143526599) (lf 3187075)) (node (node (lf 14966841503) (lf 819749695282135084) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 7010483406417541988374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023635) (lf 100064886702120)) (node (node (lf 129205167038635) (lf 8412580091001303466042) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 936849888703545382) (lf 16040714439) (lf 16040714439)) (lf 3277079) (lf 11543085084))) (node (node (node (lf 614411) (lf 15435874388) (lf 614411) (lf 614411)) (node (lf 11437260579116744491030) (lf 972870987127914538) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6510338135) (lf 3211601)) (node (node (lf 14161240211) (lf 126450682986524) (lf 14161240211) (lf 14161240211)) (node (lf 860289795624386718) (lf 7010501415318493364236) (lf 860289795624386718) (lf 860289795624386718)) (lf 59930564976683) (lf 229383)) (node (node (lf 2885984291) (lf 8486403088396713525292) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 7453205266386399789082) (lf 114912455614661) (lf 114912455614661)) (lf 7986798647) (lf 1053942377691824182)) (node (node (lf 90673421238059478307602444) (lf 8486529200181396406336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 8781559999676346351658) (lf 5839167571) (lf 5839167571)) (lf 3244321) (lf 13422362664)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 1117018059967332436) (lf 11879702699) (lf 11879702699)) (lf 119311441748167) (lf 3457325)) (node (node (lf 385035) (lf 125351036780572) (lf 385035) (lf 385035)) (node (lf 12953526455) (lf 909835985507401798) (lf 12953526455) (lf 12953526455)) (lf 15369789603) (lf 3424613)) (node (node (lf 10404224882845061103626) (lf 102259682132008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5570617411) (lf 909809593067159572) (lf 5570617411) (lf 5570617411)) (lf 7315693613) (lf 1106004)) (node (node (lf 15369281669) (lf 837769591886659638) (lf 15369281669) (lf 15369281669)) (node (lf 15772246211) (lf 909828290536620064) (lf 15772246211) (lf 15772246211)) (lf 210014640652382) (lf 109957605818375))) (node (node (node (lf 4630618117) (lf 126456320278586) (lf 4630618117) (lf 4630618117)) (node (lf 11215841098488869093392) (lf 882787999464062998) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9076770979996205891734) (lf 3211583)) (node (node (lf 7600842271574581133446) (lf 1026920777309929500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104466155454634) (lf 747674506507747340) (lf 104466155454634) (lf 104466155454634)) (lf 61029808136231) (lf 3482023)) (node (node (lf 4228112407) (lf 125351037075496) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 101166210138132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040730801) (lf 105557411463179)) (node (node (lf 26940786663461) (lf 1035927976699068470) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 7969786163542802956324) (lf 7449731147) (lf 7449731147)) (lf 3162383) (lf 125351037239303))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 882795696045457444) (lf 12550856883) (lf 12550856883)) (lf 14564376776) (lf 3260743)) (node (node (lf 14027071633) (lf 109956263641116) (lf 14027071633) (lf 14027071633)) (node (lf 4228309023) (lf 7305604284502109274124) (lf 4228309023) (lf 4228309023)) (lf 1892581) (lf 3416479)) (node (node (lf 35736342732817) (lf 7084387488397454164012) (lf 35736342732817) (lf 35736342732817)) (node (lf 127008023044291) (lf 828753600967917590) (lf 127008023044291) (lf 127008023044291)) (lf 1728691) (lf 6442778635)) (node (node (lf 8633913991695816810634) (lf 102261024456762) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412361) (lf 7453340380972290916390) (lf 53331750412361) (lf 53331750412361)) (lf 3195163) (lf 13422362652))) (node (node (node (lf 1663115) (lf 125358687682646) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 936845488643768368) (lf 101717107957927) (lf 101717107957927)) (lf 14967038111) (lf 3391829)) (node (node (lf 1237015) (lf 819749693805658152) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702560) (lf 7453232280287582666764) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 13355938164705535475754) (lf 327691)) (node (node (lf 12013838499) (lf 1035922479140929580) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 7453223280784909303834) (lf 14027399367) (lf 14027399367)) (lf 16577781975) (lf 1026922976333217803)) (node (node (lf 97318390243469) (lf 1035937872303718472) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 972881985465417790) (lf 14430134419) (lf 14430134419)) (lf 3227941) (lf 786472))))) (node (node (node (node (node (lf 155655) (lf 100067101294636) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 9150611991234194735176) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 7453367415764194721854) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 16643981408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 111063023550538) (lf 101717107859607) (lf 101717107859607)) (lf 53332287299617) (lf 3162463)) (node (node (lf 84023517546408279781031942) (lf 963864884028997672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691323553) (lf 7010555458514021908492) (lf 106115691323553) (lf 106115691323553)) (lf 131407411765419) (lf 12214919222)) (node (node (lf 12013887651) (lf 8486466138791496826924) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 909828290133966874) (lf 114912455598217) (lf 114912455598217)) (lf 1693419988264583256) (lf 900825483422728203))) (node (node (node (lf 1597575) (lf 125356540198966) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 76973665845260) (lf 12819226795) (lf 12819226795)) (lf 119311441649815) (lf 3309873)) (node (node (lf 1433745) (lf 94563100622876) (lf 1433745) (lf 1433745)) (node (lf 33539064422427) (lf 936859782294929482) (lf 33539064422427) (lf 33539064422427)) (lf 15772442787) (lf 3539303)) (node (node (lf 15944730714125) (lf 105558753935400) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 909811792090447892) (lf 15235326147) (lf 15235326147)) (lf 7449927759) (lf 15436144742)) (node (node (lf 56628540153895) (lf 7379562420672666271798) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 7969885240535582031904) (lf 44535388872717) (lf 44535388872717)) (lf 3293443) (lf 6443073547))) (node (node (node (lf 11074084997) (lf 12885590080) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 999881589775908886) (lf 12953460911) (lf 12953460911)) (lf 48934106603593) (lf 3375425)) (node (node (lf 3288604689) (lf 963872580610506780) (lf 3288604689) (lf 3288604689)) (node (lf 4094124077) (lf 882782497342128140) (lf 4094124077) (lf 4094124077)) (lf 15504007367) (lf 3375481)) (node (node (lf 12819112095) (lf 125351037141032) (lf 12819112095) (lf 12819112095)) (node (lf 1026930679425286276) (lf 111063023042580) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 974931) (lf 117653515763723)) (node (node (lf 1400875) (lf 1026920777310273590) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 7453250308979743342630) (lf 14027448519) (lf 14027448519)) (lf 3326223) (lf 128652189450336))) (node (node (node (lf 109960357789828) (lf 15301640268) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416606373) (lf 882796795557085222) (lf 12416606373) (lf 12416606373)) (lf 1728715) (lf 3244363)) (node (node (lf 1812111379) (lf 1117002666804314140) (lf 1812111379) (lf 1812111379)) (node (lf 105015911309487) (lf 7010483400919983849484) (lf 105015911309487) (lf 105015911309487)) (lf 16711999689) (lf 3359103)) (node (node (lf 105563922088080) (lf 9150422824656682041388) (lf 105563922088080) (lf 105563922088080)) (node (lf 8486466157489772093574) (lf 909828289865531414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 991351) (lf 1026915279751708683)) (node (node (lf 33538393350187) (lf 9150548933142830039098) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396644407632502292496) (lf 909828291207708714) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3375389) (lf 15435874332)))) (node (node (node (node (lf 548875) (lf 11543347244) (lf 548875) (lf 548875)) (node (lf 7449485359) (lf 125351037239372) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 7674737351848366751806) (lf 52232775720983) (lf 52232775720983)) (lf 3162411)) (node (node (lf 79174300680324) (lf 136354877866086) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802505322663) (lf 891817188951375934) (lf 135802505322663) (lf 135802505322663)) (lf 1859683) (lf 3375457)) (node (node (lf 963870385950048390) (lf 837769590141796392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115624272032) (lf 909828289194442764) (lf 106115624272032) (lf 106115624272032)) (lf 130857655943338) (lf 12886007872)) (node (node (lf 10773096719422698307588) (lf 8486529189186280128556) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311039013001) (lf 8191264180520473935898) (lf 119311039013001) (lf 119311039013001)) (lf 16712130777) (lf 105559559241739))) (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 909804099670196236) (lf 16040583343) (lf 16040583343)) (lf 135804653068487) (lf 3473719)) (node (node (lf 1695883) (lf 1035922479140667420) (lf 1695883) (lf 1695883)) (node (lf 11584834534455804051482) (lf 972891877848842320) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 107598678076771388835266596) (lf 3457387)) (node (node (lf 2214846491) (lf 109956800512040) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 855771894291628052) (lf 15235375299) (lf 15235375299)) (lf 16040943823) (lf 16643981323)) (node (node (lf 88859811120685952352403462) (lf 8412580088802280210486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 828753601907441700) (lf 1695823) (lf 1695823)) (lf 3383707) (lf 128649974611979))) (node (node (node (lf 13221798021) (lf 128655746220096) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 891800696276959264) (lf 1466419) (lf 1466419)) (lf 66526426882121) (lf 3522881)) (node (node (lf 10805715085) (lf 900825483422728220) (lf 10805715085) (lf 10805715085)) (node (lf 4094009373) (lf 972854491231715340) (lf 4094009373) (lf 4094009373)) (lf 16040911015) (lf 3473785)) (node (node (lf 14966579355) (lf 6863008545114027376684) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 5903651740395191353366) (lf 1630279) (lf 1630279)) (lf 679987) (lf 128649974218763)) (node (node (lf 90068884532267570048622602) (lf 864793388674187322) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 882806693175001126) (lf 14966972619) (lf 14966972619)) (lf 3162391) (lf 1117018059967332363))) (node (node (node (lf 106507) (lf 14362001492) (lf 106507) (lf 106507)) (node (lf 1507492) (lf 972868788104658982) (lf 1507492) (lf 1507492)) (lf 14966939803) (lf 3457357)) (node (node (lf 12013723795) (lf 126450682920988) (lf 12013723795) (lf 12013723795)) (node (lf 864796144299327646) (lf 7674566187574735667212) (lf 864796144299327646) (lf 864796144299327646)) (lf 136354878750920) (lf 3506559)) (node (node (lf 12886220944) (lf 864785692898099244) (lf 12886220944) (lf 12886220944)) (node (lf 48933166964805) (lf 7010483408616565243930) (lf 48933166964805) (lf 48933166964805)) (lf 974951) (lf 100060658843659)) (node (node (lf 90671650296583557193433100) (lf 1026926274868248640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399313) (lf 7453376411968333201450) (lf 14027399313) (lf 14027399313)) (lf 3522845) (lf 12214255656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126455380754476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 1053967664244621388) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 3309867)) (node (node (lf 253969) (lf 105557411561500) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 891820487486259268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504023779) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 100062001020968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 7674737324360576057356) (lf 4765294659) (lf 4765294659)) (lf 7315742797) (lf 13422362635)) (node (node (lf 11611185285) (lf 7084387493895012302902) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 7453232291282698944544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 892989) (lf 109956800512007))) (node (node (node (lf 1089541) (lf 117660227125306) (lf 1089541) (lf 1089541)) (node (lf 26941055115281) (lf 111059801817108) (lf 26941055115281) (lf 26941055115281)) (lf 9076798002144061571270) (lf 3473723)) (node (node (lf 1433759) (lf 900819985864507420) (lf 1433759) (lf 1433759)) (node (lf 105015911276699) (lf 693631310173995020) (lf 105015911276699) (lf 105015911276699)) (lf 125909249589412) (lf 3285391)) (node (node (lf 2080595991) (lf 5637767208) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 936836688792256532) (lf 55530505183301) (lf 55530505183301)) (lf 1076488969238724782) (lf 100064886702108)) (node (node (lf 1035927981061849222) (lf 900819986669961270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7969759141945038684196) (lf 7449747535) (lf 7449747535)) (lf 3260685) (lf 125351037141003))) (node (node (node (lf 581639) (lf 117661166649416) (lf 581639) (lf 581639)) (node (lf 1532083) (lf 999887087334047776) (lf 1532083) (lf 1532083)) (lf 66526963769417) (lf 3162439)) (node (node (lf 11879456905) (lf 105559559241756) (lf 11879456905) (lf 11879456905)) (node (lf 4362592311) (lf 6272586616372495335436) (lf 4362592311) (lf 4362592311)) (lf 127008828350631) (lf 3219847)) (node (node (lf 1318945) (lf 819749696624312364) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 7453205264187376533526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023603) (lf 109960223064104)) (node (node (lf 129205167022243) (lf 8486367067296275890234) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 972878685722574886) (lf 16040845519) (lf 16040845519)) (lf 3293463) (lf 12214255644))) (node (node (node (lf 1155211) (lf 15704342612) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 882802293115224112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510338127) (lf 3244369)) (node (node (lf 945853788618670227) (lf 128649974677532) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1581121) (lf 7453223273088327909388) (lf 1581121) (lf 1581121)) (lf 61030076801099) (lf 1105948)) (node (node (lf 2886000675) (lf 94563637755948) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 7674566195271317061658) (lf 119310502125765) (lf 119310502125765)) (lf 16712130791) (lf 864793387331960843)) (node (node (lf 97318390292645) (lf 109956800544840) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 909828291610361904) (lf 5839151123) (lf 5839151123)) (lf 3277089) (lf 622632)))) (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 1053968763756265556) (lf 11879702695) (lf 11879702695)) (lf 119311441748119) (lf 3522861)) (node (node (lf 81605370723245044590002182) (lf 819749693805658140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622839) (lf 936857583271673926) (lf 16711622839) (lf 16711622839)) (lf 15772475619) (lf 3506533)) (node (node (lf 12550627475) (lf 102260219002920) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 765696601867108372) (lf 6644359235) (lf 6644359235)) (lf 7315497005) (lf 14362402902)) (node (node (lf 1026915284114751620) (lf 837769592691966006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 972878685319921696) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 210014640652350) (lf 109960223260744))) (node (node (node (lf 2483200005) (lf 128655343566906) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 891795198718820374) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9076798002144061472918) (lf 3244351)) (node (node (lf 1187857) (lf 864793387331960860) (lf 1187857) (lf 1187857)) (node (lf 104466155454618) (lf 765688905285664780) (lf 104466155454618) (lf 104466155454618)) (lf 65427854647335) (lf 3359091)) (node (node (lf 6375596055) (lf 126450682921000) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 909818389160312852) (lf 125907571876035) (lf 125907571876035)) (lf 1712305) (lf 109955994845195)) (node (node (lf 1333091880732508196) (lf 1053942375476985910) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 909828290805055524) (lf 6375989319) (lf 6375989319)) (lf 3211535) (lf 125353386082400))) (node (node (node (lf 1630343) (lf 128656283091016) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 891802895300214820) (lf 12282388643) (lf 12282388643)) (lf 136354006221000) (lf 3293511)) (node (node (lf 14027202705) (lf 109956800512028) (lf 14027202705) (lf 14027202705)) (node (lf 96111964126363120197550110) (lf 7453178237092054122508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16711999717) (lf 3441021)) (node (node (lf 53330676293661) (lf 837764093791649836) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023109831) (lf 7453232285785140805654) (lf 127008023109831) (lf 127008023109831)) (lf 135255098540210) (lf 125353654517800)) (node (node (lf 8633913990596238000266) (lf 1026922976333365306) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 8191246172719034187814) (lf 53331750395977) (lf 53331750395977)) (lf 3244315) (lf 622620))) (node (node (node (lf 1155085) (lf 136353804124246) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 972874285662797872) (lf 101717107957911) (lf 101717107957911)) (lf 122609909481630) (lf 3490133)) (node (node (lf 10256632915856606773254) (lf 837764092583575592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11806208975238779502624) (lf 7969741114352389636108) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 13355929156955920744490) (lf 1138728)) (node (node (lf 15235063971) (lf 1053936877918847020) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 828753601236353050) (lf 114912455614601) (lf 114912455614601)) (lf 16577781943) (lf 1026922978950807610)) (node (node (lf 96768634470564) (lf 1026930672914825288) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728707) (lf 909834889216999492) (lf 1728707) (lf 1728707)) (lf 3162407) (lf 15301640232))))))
set_option maxRecDepth 524288 in
private def p23067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc10682a901d2074430886170dae1a2c31e85e31a3e045c17c8c8d95da049c59a460384e605dc0398055041a35cc56f81e9039a184c3628603191a06f46bacc39008e2df26b9c13d02ee083415480e91ad12d7e1068bc717022d7c57e807302720aa407481e9039e185c34585e3022e049c59f4d0f827201541398d0e9adb35b45484d718ce60f9a6b4c0711ad135b653582171ada09cc5a98b6300e204e4154817703a2185c34585e300e204740738b1c9adf07940c74d6d9496085c02a8071027229cc154817703a2184c30886170d8a1b5c34586030c7a178c6468d1f1a0704e4038811d1a0603a45b24d6b829205a21b4c05f06d118fe2e9863e9ad304746b3c5e103a1340e10b813900e208d45398a41055203a408e81cf0bc3340c2f046438d16190a6b2c5110ab211c2334c6450cd1176e36a85da9ac7039407f4d2780ba349a6b0c1450179357e1ad843c99c7338c0e84d5d845214da6adc059008e01922e1c5c3013d35660228c389aaf011402c8cd49aab011c61c4d53808e31726a8c04518b9353e1c280649a9b037c6a5c3c901790096012801f00c1352645982d7117d35166a2810a9a8f016c0868d45803a308a035c04900d5350e17c81609a4f133c0da45bd813e349c2de4d419952196269fcd0502c934f618d8d249a7715841774cb5996a027a69cc211191934de06f8d329a6b1964332c6d70cc934ce03d821d017934c61848166996f027c65b81009a5f017410f80bc9a5b0be44674d2b84e6334a694c1d10022045a693c6d50ce60f922e3c5c7013d349627c839a9a4716f404f4c93992606aa360c6dd0d821542690c2d5121d347e15482de9a3b0be41204d1b890a0fa265accb50359190635b86409913027c6448164994b0c5c1d985a3802e027c65285a29a331a2c30b443f890a10fa68bc67307d1345602d815308460432329c6c50ca519863228660998f331c04f4d138b7e027a21fc3b5013e0fa421f85bc9a2333ec1804cb182f232c2687c0e901fd072e15481ca990701746414d0d80e6072a685ccf1037e18343674cf18ac233c2684c2cb046a0c02683c2c505aa0bea31ac6dd0c6934162e985f49a071adc30a4d018cf619142dd4cff839a020c67ec6170d1616e20fec0d103fa0932666c07701a207f46664cfb8d96192a67cc18b04d933de10f81b299eb1624679c5990d921b7436d460d8d7a18322d5c5ab0cfd320e10f8c8299e3159c2c44c598ba6184a365c6cd0d9517162e2809e8cfb1b7433e460f8c1e316411d4cef8ae211d42d04ced829a0bd2675c25105b20aba674c3cb017933160668cc4992b016c0a88c9499cf0c1406a816699bf337c17a4ce5839a338e04f8ca50c21338636a860e99bf0a741784c5b808e316a66ec05901b20e440344cdb85ee0bb266cc177097a06ba66bc6c50c053356066806099a7014c04f8cb7020d18ce3748632997702e417a4c298c2232ec11e45b38dae16ca310c62104791afe2a8859918521afa668c56118f21b9e2cc8c290dcd333e60f8698999b012c0464ccb8dae184265accb50c0533260978125013e0214663c5bd0daa16c2662c077008a02322e0c5c1013d330e04f83530b82196e362865a8c0f181c345865e99830c6c20b8356997f011c61a4cbd810608ec2d98cbb8dae188a65cccb7013d32ce659809e8ba71b142e94cb78ba632d636285c09967170c62980fe8c4f027c2e2823f0b5316a431345cf8daa173a658c22b00ba0a040d94caf8d6e1782656c27105d932ae09b80fe99531b5c2ee46578daa195a653c09f0bba329636b85be99470c1c1784ca18be2058a644cc890be1327e052824c8bab175435b8604993b058407c8c9b8be61b5c2e54c9180f6324264cc5a90c0d325e37586ab8dba1aaa64ac2830215324e303809f0b521712648c22703b9323e1c48c80991b05dc0d44c8b8476188604f862119131b542de4c87814a321605382f4990705e40d94c8180b2019a63fc5670b3e30842c34c7d809230ba611c0d500c10bbe2b38c2285db0bbc05b82ec8c6302e417845ad8b5a18c20c2c183030a157a2d5c5ab0da131ee2b485868b5f1b1c2d786e718f3159c2d04c6f98de18ca63bc25504d5191e32385af0dce31ca63ac17b0096067a639c5730b4131c632386298dd218a2637c6e90d8d1a06374868098db092c12380bc98d7089c0ec4c698b0e1224633c6cb0d9a1a4a632c57305ae09da631c565088e0fd42024c6180f605ec11381da98bf10c421580f698bb016406b806098b701641c980668bff08f42ff8c598daa188262bc0a9017205a2031c05901aa018a62ac65d18a71adc2ea4c5180be0f34627c363189b131c268855e9897095c1344c49815e02d401a4c478ac612c434ec5990d3a1b3436f4c4582fa05fc2af4c4380be0f341b04c418b26118a61fc0d5028a059a61ec3d7017930ee06a814502d130e606a8c3780b20182343c0d500b20e24031416f8daa1a1a0b5c16f014a05aa61ac05907220192619c0590716019221fc6d50ce510e621f8555087130c602c83c706fe0d8a617c05901b20e1c0314c2d8b320bec36d86dd0c9130ae0ce8195006930a637486d8984f15842c484ad184b1b2434dc6dd0d35308e2c4859f18431b1c60fc6e90dcd30762b084570b19162e2b0856d0b15306e12882d318330b141564c17834e06fa2c3c5610b0d) (ReplayFast.packedGroup 6 0x82c1388a5114960be41548c6b03a2332c31e4bcb952209c45e581bd14c2012c6644c4f81ce28da5e5c1770416310c3008ccb03a20aa452546e981ce1b62149c2930aae0a62303c60706a5073e5c08bdd178e2f2c15482130272073c6ab8a6a8c1f082430746e58426347a371c05519251b8602a8cb48dbf017c62746dd8652314236cc21319a9072e03981ca8daf0ed468d46d5841a3472366c0751a491b1603a8d3c8d7b015c66c46bb8776330235cc1311ac51abe02f8d4e895f158c257411780e2045a0d4c0550351021e0378086811701bc04541cd80e6073208cc07102310476038811c86a7015c1a9408380de020a1cbc075072d0d4602b835086af015c1ab435580ae0d5208dc071023506be02a81ae835701540d541ad80aa06b2083c053020d040602981008207014c081410580a6041207fc05301fd0e5603a8394873301d41cc408580de0212044c06f011110262b28408880f159420341d180e607421cdc075073516262b085888b1b15842c644058aca1012258c563096112ae2b184aa895b158c25646a38d9a1a8a316c6cd0c59182e366860a8d2f1b7436c466d8dba19b230dc6dd0c3517a636e85e88b4b1b142d245cd8d8a1732331c6d51a45194636a86628c9f1944327463b8ca218ea30fc6510c3d17be32885ee8d2b1a5c34a46838d2e1a0a33fc6970cfd19c634b86708bdb1a5c2f646a98d7a1aba352c6bd0d4919be35e866e8c8b1ba435445218c8a148235bc6450d751a36322868c8cf7191433d46558c8a1952345c68b0d711a2635b86888bef1adc2fb45fb8dae17ea2ccc6e50b311b6e37185988db31b6c2cc46c38db2166235ac6e10b31169e36f85988aa31b0c2a845218d6a148200bc5a7002d16962d2801698d70aa409c821305bd310e02a8d38985f03a40298caa982704bc6b64c0d80ba33da343c14719cd185e03d8c6a812701dc04941b380ba06ca1cfc07d073d06ee02e81ba836f01740db41b580ba06d20dcc05d0371078603d81e083b301ec0ec41db80f6076a0eec07b03b9077e03d81de86c7017c1b1410b80b6042a088c05b0221044e02d811280d30164034408d80ee0232048c0770121043e02d810e821b016c086406580b20192090c07902410d9602f836486cf017c1b3436180be0d82308c329188516fe06c8cbe84770124343418f845e33a204fc18f04762f745fc8b8917d20154105807102ee30bc5d0812f018e304c58881e9024a073430886170dae1a2c2df85b9013e020c01b803d181a2a42609cc13152133fe2fa81608c1f183c0e64c2f97d205dc5c4807117f2082c5a48c2f1622030c0f48039024e33fa617ca910bff016c2ff423b831e08ec6948d79170a2f2c5f18b0900e204e410b82a902ee074430b868b0bc630bc65e8d769af335e45258a6b14e605dc6a2c20d14a235145174d7994e6292c0a2820d00b604e415481cf021608340bb80e319aa359e51b8127145d073e0398afd167e07a40738127039e178408b4d29831e359c5c28bcb17c601c409c82a9042e05dc0e886170d16178c6948d7797362d146b6c07101ce048c08b4d678476359c5394d69894a00d22e5c6d70b9603e230ec6bd0c39359e11d8d6714d6292c51b820d02ee039c66a812314a1359e0c78d29828a016c085801d1993033c047c077011d08ee0c7823b170a2f2c5f1807102720aa410b817703a2185c34585e318262c246178cbd1736049466a80e7168932f602d8145021530be03880e3022e049c5a2423b831e0834617823b170601c45b58b99018e0be46098b03024a019c5f7c037008e2ed40de81ed1979019e02d806196062e640638b8300e201545a1803900c2019c06c838507162fc45f78bed07660e9c6644b8b876a0efc5f8837f17dd08ee02a820d00b601cc0bb8b6b182634a456f8b75018607a409981cd0c221b5c2df8623013e08ec0de8b7d008e018403380d9070a2e341d98b8a9a8b030c0f481251a3d34a610681771a8a016c69481bd021602940308c8d008e33540738b3a9a8b038c66a8c8d991a04940918aca9a53083403981770552074430886d70c4634a40f48aed018e3472694c20d00e60aa40e886110dae188c11d8aed0186323468fc0730552074430b868b0b72335400180828477083406382f9047534160f481e515ed335603981390552359c08b4c2f841a2f1c5c0807302720aa45b58b97018e304c57e81e9024a073c30b868b0b72178c6bb45dd80e617dc2f986b70dae18542ee8d289827011402d8cd496d7016c0a28d44831f35b40c78bdd17f22e245f48b6b00aa082c038813702ee2d945d080c71aae2c440f48125039a184430b86d70d1616fc2dc809f010600dc01e8c0d980e01640338c2f06f6304c1d98c0c96cb35645888b65184735545e04b65841601c40bb81e9039a184436b862301862d7e0de823c8bff0114611418f831e2e145e58be316ca04e415480e9042e05dc6b4418f841a355c5af818f17062d8c5818273018617f45da8d5517320be409281391a1e34140b045fd818601540b981bd03da17fc0d4418f841a01cc0bb8d1f16a62b5409c82a9018607a40e886130c2e1b1434585fd0b72178c0c78b57024a35de0418003022d063e0f481771aaa2d6c0de803b031d347e0bb8073041a180c68f8adf16ea030c0f482f9039a184436b8623047d347e139813d02ee)) (q (ReplayFast.packedGroup 6 0x440e84117855204e408b4b3f970201845fb8b3f172e2ec45e94bc784ba0b0a5d8cafd0182049406b8bc718062f741818221049a2ec40c582029807084c53d8bb19aa62ec259fcbd3167e2bf406b8bc7061235545d88175013e2f741108c01840609325fbcd5100c12fb617180bc979714442ad826a973708840aa8d4c970b055454e4b5b890e0f8a2fec31706a1018603085fd17ed2d1629586b70c11063e0a8805b031d2c4e25c8362961316cc2f945fd80c217f45f34af7864a0d2254ec22f18791ba624c85108c1f17342da45fd80c22e1c2fe817704161ba40f481cd1a32030c039805500c2183c0978d1b0b8a00dc01e8a8717fe31f460183b318020dec64046e980c22c3c0308d57150d019e1e9836080c3018454e80670dd22c245c28b9b024a2d1401c812f01ce2d6c6034a7b83d62f2a374c68714f517262e480f880cf2a7403085fd041633dc0338b8315be05dc59380c7025200e4374406795ee29cc0ab820b16262d8c64a801d00cd2c4e57b8b0314e62c4c01b803d162a2fb2589caf7160629cc0638b13037a2ed402385bf17e2049461b8c81014e02941c58bef17da34161d3808496272bdc58181250fa52bde0bb812f00e2031c10580551a0a06f457b80371a3a2c4c0f481250072073430a8ccb1a3217dc68985b902c602241ed8b4d194b036461a4b13806e2b2c0208b13162b0e2c6404af7825e01c40638d1b145e2bdc02385bf1632329456a8c951902038c58a4ca58b7e2c64023812f00e203a46408b1587160e145898ca5162934765178039146d346e06381250dd134160ab8c8d0fa51ba60f486e899ef018467b8b750d0e292a67bc0610c1e33dc5cc4d038b260a8a67bc68714e517f65c085fd178d2a766ab8a9d14f533261e38360997f121c0b14c13878e0fc254ecd57153a29ca5e1c0a7014a0bc254ecd5700c232fc0bb8a9d178606f4525860f0412292c51b8123025e039c2f082a5018e298402580d319ee29041418c13199133de1048123025e039c2f082a5018e298402580d31992339e3098c130ba609c46174cdf8c661b0a54eccbf02ee355c0308a9d014e02940678a4b14a228dc09782090246039c2f082a519bd336e1908344953b32fc0bb8055041201cc6ab807700c22f0c0de8a6114962a9c025860f025e032c54e85c51a3233260e681e301192f0e6ab8bc3149517262e785c8997f17f45c04cb5882e041a628c66319412f8e20180fa9787183c2fe8bc300c12a761d783b507660edc5558a9d155a055402f8be2982704bc30a85f719b605825e1c12f02ee08245e180cd146e048c07385e1054a029405382f504e20a0c6288a40978705dc1048bc3039a07940f18d5719692f0e063812f02ee0824309861519ae32bc2fb81a904e2355c51b8123182605841528cda8c1f17f40bb820900c2183c65f8bc315da07a406181cd1a3216e46604bc3837a05dc1048bc3161e2d1c0f480c3024e00e43744bc38412339c0e68d190b72332406580c3178628bc2df8af699931a1c6644ce783d234146aa8a2e97872a9c6aa8bc2997f32fc6738d59150d33a612b82c299cf0c1406786e499ab0a9417545e1822e17840e84c939926042a0e7c283039d32ae3318d708c1f018430780c319562bb466a8a2e99b30c5c1a94cd581861a1c5874cab8c1e32fc0308d57017e2a1c614c147060a05b2307c5fd02ee0184655860f15da07a46144cc195da32346608b348c1f05dc104860f145e07a40e68d190b7233265178d67198228da307cd5502ee183c17b80d50dcb051c0b3460f80e61b9430781e915ed330601c8082995732ac65fcd5714a132ae2fe8d57019e32ac0f181e5196b2984025808c995705dc614c20918520732649c0ef04d5314662185d5185d2f8e11780bc8bfb17f45cb8be314d5301e2e480f897f3020c5ad85b097c7355c5f14bef81d204bc2da85b10b6e174c2ed85f701fe045c0b08271054a0bdc1754be3818e2bf40f48125167e039c01c80830b6a173407c4bcb807605d4374c08319fa0732372c07303ca05d430745fd841217f457e81e9018629ac59f81270072020c2d88ce1039a05d46aa8bb08c7b03740b443278b32193c17e4325864e0c942af4603845e0bca2fecd5914d5073e64a80ef05860bb2030c1cf0c7a01845c28be316122fe40bb8b45013f049c37440618c7a073c2fe809f17d229cc5818b9905f22e0c09280c300e2082c02c8bef00c1027e2fe81cf041618f40bb86031996188c04f8b8916ea2b7c17c80c103d208fa04fc1cf013e09c40bb820b0c7a180c3098cd7035206f468c85b90c2a19042fe86e51a8a2a42372cbcb018607a43728ba1178204940238083190200f41c58c068dcb030c0f48c8d0dc92f2e5768b1105f231aa301c1cd179607a456f45fd813e073c301863d0bfa2c0a5b2c0dd07e12d6e2ed81188bfb09c4539820b1aaa17f45da4603839e082c31e809f04e205dc3018b5b15be07a40e6861319ae06a40de8b7d1aaa292a5adc17704162f2c309861519ae19040d481bd16b6308c5484b5b82ee31ac17b8235047230fc5178d670dc9180e0e7863d013e09c45ad8b8916a6180c5254b5b82ee082c5e586130c2a335c657864103522d6c5b28a9096b706f41548c6b1a0635546b98b5a979707440e682a903d22c4231ecd5714f6355c53981cf1aae027c5e58a9102ee) (q (ReplayFast.packedGroup 6 0x30ca199c14b02150b0625a834a80cf0c8421880668487035c04541fd871e01a20e7c4a71ad10586205847a813f135426c855e81370cb4195855e80c301cc10982a919c5005e00b8a73002e027c030809b173203046a88b028137027c05f80171ab22c0c062808b17e102561e38362802f027c0308017149602fc6a88adf018a2e34045c39100d1005e04f8a6b00c2090c05f8161002e359c51780c114a217740e74017802e022c58780c11739022e0a38307017e059a00bc22102ee026c04b8099017e01541818b7d1676093464685cb03c6039c0e685e10c26186468c82a50b9a174c66b86b703fa005c06080c915aa2c64617853d034e14ac58d40178b72025457680c50072022c5d480fb002e0ccc63e8ba283fb32b46214161817e355c51b82c1167e2a1c05f8099012e0b0452880e702ee17841528221060605840fe8a4114c232b455642c1828e0c1c0b3424394d605dc04f8099017e01841218c03058235442e580e70db22c440608ba08b972cd40608aca858329ac030809f017e026412182c100c20c240b54243848632346a88b3e84872aac12185cb161e17fc54345cb82ee172c548424382ee090c5488d5916222c9c56a4a9182ee2a445208b278552343c62c81d08b972c3c66281e3039a184c5fd8bb116cd027e04f8b8300c229cc2e58be70442035c1818b7d1aa209345b18b431606078c09b80e90072049c5fc4a7b84aa09a22e5c061013e29cc5358be91706035c6a88b431606039c01c812714f6172c09c821700b201c402a85d11a26343c1d78b63186e01a400d8b8b017a054c5f94a7b970635445818b43024e039c09c821700e2088c5fa8b031686015453d8d13076e14fc5f84a7b8072172a372c2a505e91ae61e983688d0f0de41b143db876a198a121c1451a61046e0a9810a822f31c417d409f94d6018404f81171496035c08d8b5316fa2e1a08dc3db01ae0164110821102ee01cc02a811b049a078c0e686131996174c68983af04861b945c7815516ea2c9c34382710d711b961e183b5172214f45c64687964e2dd405e82eb00ee0b0c56f855b025214443a8424381ae0164110814704850f6e0988b750d0e2e1a121c0bd003630e208dc303170d045e1088177022e029406b80d101b628bc5288125025e046c5208a87168e28dc15280e70bc1046e0978221042205dc07485e1054a0bc41818a86822f045c08d81cf94822a1c0b0c303039d046e54380e9026e0884108817706060584517824314a2049408d424386061b920b0c30301d204dc110821102ee05845288243023717841528ce70235090e1818b3f02c304dc110821102ee01cc02a81610486344a08dc11b049905860a3807704420ebc05e8019011d045e110811716920f6c0a88b7d169605840978b9c82c3084453d805902ee01cc02a8bbf008e2e745c485f102c20bdc12681e3179607343a88ccb017a0ebc6894b8980e6338433181cd075e078c05e802b0ea21ba40cf4b4b96962df664a8b57803a30da553c5cf19410f6e5a4805502ee084455383db169629ec6a98bbe969704945ce43db80fe08840398303049a32340f181cd0c2a332c68c85f71a2616e466080830112058c01c803d07b62d2c63e8b4c969301fc59dc307044235546004117842205dc08b8b3b1aa22bb40978c8d1596039c2f082a5161e2d1e0a8822106060a0c1754b3b842205dc5538d5715aa2c3c1108303049a078c0e68c8d0c2a32bc58ec0e902312a9e097813716ad045e08b85ff161e30e400e8c948bbb051c1838221042205dc09b80e90bc20a9417582710bba30ba08bc14704421a1c5b3821102ee015409b8117161d17762e88243849a332c08dc1e30399045e02c807300ee331405e81e3075e339204fca6b042205dc039805500c2027c06b80d101b6037c5258a9114a228bc5ee8aa7055204942ee85e103a2045c0b18003199616c468983db0109027e535821100c2027c5c48a4b02362dd46a88adf048604a45934aad80aa1ae401f80e50b91090e53d8d5316f9046e6ac8adf02362d4c61f8309170d046e139813d164e08440bb80e501fe174466581cd03d635d204fca6b042205dc0308243013e2f7458e811b042229ec5568d5317812ab61088a7b15592c7603f8c8c813f05dc5558b1d1522027c51b4b1d842229ec6118aad82ee027c6a98b3a955701fc0938d67169208440bb82a903a2184c2e98d0f163a30fc1848b46848729ac108817704862ab45ee8aab02372a4415481d10c2a32bc08d4aab94d605dc5fb8aaa955b090c5358177155a300e5488c4f0db12ab61218a6b02ee3564555cb110db2039c56542c197f605dc36c80e7168d090e0308a6b042205dc039805504860b045ee8c03152228bc154807703a2184c66585d31a26343c1d78a4100b602f40a98aab076a0f0c553853d1559300e6a88c8c8583090c535821102ee01cc02a82c1152228bc154813900ee07443098ccb0ba6344c68783af14822e0602d8d60858329ac108817700e6015402c8d5916220aa409c81d10c26332c2e98d131a1e0ebc56a8145017a0b04385424380c2088c1218c0315220aa41608b80980732341228cc497bb04e40978ba09763174c6874b3f94a2048c51b424380c2090c05b81668487090c1848b0f198a2a1a535cb3f14d52e5e05d83f09703143c41f41178552084c2ed8ce1022e) (ReplayFast.packedGroup 6 0x164558457787ea1012273c05f00ba2d8452b82a10b2a33b46a285771a721c7c55184e708222f7a5b0c57b053e34a252bc2990162028c02c816d0e42121c6a28a56948f06f453f4299948e2d8414c80b50162017c02d868f08fd34e6390871508961c7a5b0c0b5016215e423f44e780ba016c5b084e715471bec69c8706948f353414c805f00b601645588a4708222a8a6a6c05b0532017c21c871e9a8b02d4058805f00b611fc2bc868f87f210f22c7c1af0baa041a14cc4ed1a8a163c2c9844300ba016c01380190e421c5438e856f09121a3c60f85a105a20a6438384e90df61c941a481a706722f3a6a2c4e30e4d34f616b8c7305f6193c3784d39834e1c9a698c1f7049934a602e805b04aa0a5a692c39300d1348e61b801f036517fe09985fe9a3f082c3714d1d83c2097415f4d1b884e0432687c31706de0d4267bc17319e708640d54ce7808a2d12647c049191d33961d883a119bf0e5419e86530ccd30d61ea8362986702a40538536980f06140d94bb98412301a5dac053027e17125c9c30505792dee10881ae968b0334032423780ea13e40bb8237168a06aa11bc23716b3073430c86b70a5508de11b86a18d4214aa197c3d10a060cbc1cf4af38d921a6c2554adf8b02157a52dc51b14b52b5e19c84930955296e19b84aa8f7719c434f43ad8d6a19bc1d6434184b609b219fc33f068200d23c1c51d0596063411a81f48eff0b5c61947758a4a13023b5cbc517a613e45ed475f8ac2115c56f4755831a12c222dc45b19d91d4617780ad0156028417a874d82d20c3a2a8c5510e7719fc20247058a46167a177c2ef0dfe1c1239bc07700f633da37fc07700f6092410042ef85421cc4177876b0dfe158439d82cf19e615b42c447338afa357a37fc07d00f6146428e87830dd21dfa350c68b0b890bbe15087310f760bbc03e807b0dd202ac050816915ae1cdc3a88ce504a213de2b086c285df1eec150873105de1d340f1802b0036067c27b875f0e6513de28e807b00fa143c16380a1003606345da8bb90eea13dc25686a10c3e07c41188a5b186a1502177c7bb19ce0a8439885610a461bfc17781e30056006c0cf82d10eaa06343a6c74d0ebf02ac050816915ad1d56056802b0366006c03d807916f62d6439b8af318722e4a37fc1e30056006c0cf80ad03660b1c03d87550ebe094428e8cdf055a0b4437f8b5899bf158466f4bbb8ac20b6417747bb85421cc403e807b03921eec3ba853b0a1d1eee05680ab17762b923bac2c70ac21dd42b687bb0f62147c56f4bbb815602840b44b9380f6296a583c1eb03ca2c1a37fc18d0dfd2bd657a81e917752cb624984ac95cb0bd41884ad780f62b5c5728125024e2cb2572cad700ee01ec55f812315c92bce03b807b15e604945c94bad8b4e2db6365858c96b32ecc5ac827317592c7e262855e95af01dc03d807915ae2db40948b1e89fb1aa427e4cf78332080a672c2d90e6d2b9e13c87c70b111b9e373859e8d870b1c3614ad995ce2b62597c56d19ed2b9e6728b2f024e2b9a67ec6350c552b6656c8b6e99ef09e42c387c78b5a1b4a3ddc7bb08a61f1a676c5790b29339e01480ab02152b86094812315c12dd65ba84049643158456f4ad9964204a456c4ce5824604945624af1824e2bc2671c225030206d2670c21f197124be4a38937066e24ba662c3d30dbd1b0e28c81c90d8618cc1564187830e06242af4cc180e608242e24cb982f206d265bc3b906360d5c69a839a8d0f0c843434cad897a0d52650c0e917e928ae06180c7145532360a682b9024131662b7859e98ab036c0a480bc989f0f541b34c3f843a07dc61ec17b03b130ce16582fc8a93016c2a44c2f892612ba611c04f15ed30861d183a1158d152602f843884f703740678acc84eb09d42a4827a980f07a40418cfd1a19300e65785b701093006110824c97c701045f14bfb80f6089c05e4bf9845606ca5fbc0e501d22ada5fac053196d2fce027803497e312842bf855e97d308240ba81e503992f9e05d80a9036a007c0324bdd829603b40894bcb88422f061e9836688130f342044bbf826232e40824bb1829a0ae411382ea97530ae430b4ba389fa2e8616881c705792e7616c858b184216825ccc22105e92e4660f859c971f069c5e64b8d918a0b344e74b8b892212b2377c6950ddd2e261248312970f089c17942b1858a0ac2204c32906c50d365ba840886870d0c010834c97070134191834496eb19fc36d4b678d9233c2525c51514952d8e33e869b0956152c2024b5386760eaa158c2d505612d2e0cc826c9693095c1364b4388ea11342454b3f8d6a1aa427f4b3b8d92163259ac1d505852c9e24c850a96370ea427f86450cd5294633e84750d221222349ca510d252c6636885869623089c1784b098d92161a24dc49d093600d2581ccfb05f92bb60ea850c95bf33cc2c34ad583aa0af2556c1d51557095c15e4a9182f6076a525c07500e6292a543c6cb0d5929ce038806f14d70b34530c15f0255294636585869497124c27f42b384a20b641594a41844e0ae46764a3780aa197c32d8c990b8200340d54a2f80ee033c05e437786420ddc1b046d9809a023a309c053082e1aec62a81068bff083417c82de8bc3127c28545dd841a0be42e2864305bd172e0a580ed024116e60418b0902c5136607982570241135606b834b8092)))) (q (q (ReplayFast.packedGroup 6 0x377e1328dc69b63124436044fd8d6a124c27e44c1834e13024bfcdb112fd112e225885490df21bc42c4ddd815211fa6edc0b907e137661fd8c2a9baf19246844dd587f6157a631c29f18ed21be223887a8897112c4374a5188a229446314b8785862e1c15f4dd3879e0e7a6e8c5230a8131a61ef8c689b9f114c22a8858938315b42b489c09b9b08d417d4dcb910e218422888788e2b006438a4c59889a115c42b444f90b2113c43d426384c6099401a4ba3892a14945d18c58972311d42268b909b9315fc251855e9b8715642aa8dc29b8f0b0c15f822703b537161ef84889b8706c426d4c97984a161a5d6c5611759191e32382fc8b3b09742bd855e89f713ec64b859c9b83147434b473b86722b5c34fc73b0d3d36fe20b8bf48f77146c19d87ba9b7b114419c84049b77013c1a4459d8a4a15bc2ce4db986762d8a6dbc18d184d36d65198abc96eb12442b48c268ddf11d437747bb8aca2dd2257c3ab0f7612ba6d9c5690b1136c628a8db089f7125429284fa942f02041d5497f942e147428d897e942f264428f8a169b63146428b897a9b5f12dc27583448edb00643b64dad8096023a6d5c15f064d298616b82fc85ff08c40ff407f8bde193c0af82cd05860af408a82d114c20bfc03f8231040136a6069808e9b4f30942c64b3b96c62cea6d2c3c5073d2cfe28b8b3e982b09745f84c1186520f341cf4c0b982a30441b68c0a9b471a742564da182be22026cfc15f0fd11a4e349848a9a2334442c34d9d8ae60b5c2cf4d919b221bb26cdc5590aa610da6b9c18b066212da356c5671ae61ab259fc495167d366601a82651b2f0ff42af45af8b5e161a280c4950a4a1402377ccef0dde122a6cac15f1b272c0c2c54d918d9633c26c7c1430179363612485409b171a5c5b34bbf80a62efa503c45108a6281a6c0c5631b0136260c0822503c1342e0d38d0a9b0f029c05281e1005e04826c2c451088a215a6c1c44d10dd360628a8493167d2e762b98b9c8583013c16045b9818216e2030c13900c1020e063808299cb03540344bb986323392583c0c317712bd65838af49aff032c1204613827e184a5bcc51516f12a7603b8a9c9abf050c0b4403b8076357a682c13b02392b5e28a8ad6995b0f0465646d7818a34120e5c21303951b5606486d68d9b031c36a46c5877a1b3235ec3b90d891aee10a86bc84fb015c35d4183830609f258cc3b11631359e01c8d669afb0b5c639460382aa180a199c0ed06652df606b8b7c8d5f035c3574d7b87ae35e611480bc9aef0f4c21083769aeb0ae41884d738d9616226b8c179036535b60c6851d171509f613e81b69ad305e40db4d458aba0a5a686c257057d2dee0bb8b7a971b2e3416282c911a530be16282c911a92de619d8c2e95e31f843ee84550fd5139e2738af116f133ce2c0857f06c9330619d833912592a7602c80cd153931062ea8104968b01141c88b4497bf128c01a4b918ace2e4258cc31907420e5257ec2c305e92bce2668c3495c703546924aa381b6059a544c1d503fd2a0e10f81b48b4701c407481370b4529e606b8d2494e301a464080a900420d82255c51b0955290e2b4849115e61622390c51b184d0f86390845315461cb2013c4bd19e500661f0801906d62f7c0138a42810704a40414a4f896a106612a826c87c310641f0836b1881292626e8348946705cc6a24a2d8262031c5fa46f39a1a3464660468386060bca2ebc06f00ea2bf2273c12902462b8a20cc4190032104402f805b0e3e10e423984e70e4110661b58059004e1c7454d83350e350f8602c836b17be2a2400c836d004e2a0a1eec13f03f3105c080408383da020a05ac56b08321a0c58c40a383321c9200cc05900be016c51f86f31466358c527813101ca04042e985f506d602d454f80c90146058c09480191459028e24283e08033016402f805b147e04c407281010bae16a40518019011a078c1ee81f914e10f76064805900be016c51f813101ca04042e985f50ba2332c02e8a690162008c039821102ee2fd468683dd054a058c0908123149107e60518019011a078c02e805f00b229a46b481f914be29e40de820b018e08f26b3c1291acd35a6051801903f602326b3c0c10109358e05880a302d134e62e685de8c1f00e4060860e94670dac205805f00b234e422e8aa08de72f7c3798a329487016c02c8a3d14730db45214a3380b228cc51c4d618afa11026afc1ed010d009e0138019068916ae2d5858c9ab3017c02d85590aa611026a8c55d0aae11026a7c1770dc535362d78cf09a8b06f468f4b918b0e2e443634d298cba196c62985c1001604025efc36b016b02d405183f089cf0a642734b73892614542564aeb8cca180256ec4910955183e094860e954b2a945b9812715d52a96094812315b928d62b3859c87c30a641f084e788ae1cb21f0c05f17be016405880a307c205a452743e180b22f7c02f805b147e04c414c8aa106d61184205805d14d20f741f08a3501ca139c10c820b154a14ec53c4ced85aa31e2650c07114ad2f7e14c86f300b20db41b88a9b06d6118a542c31b0729295e09b8ca08de7009c00c836b0689183e042860f01f5139e3798bf485330a6427385931546017c02c8a8506d60164013801906da295c5414aa389da1c523aac51d0ea928ce02f8059146a0db45194a5789d20d22273c4e71a8a) (q (ReplayFast.packedGroup 6 0x2aba4eccdcb13b2373c757c45710e13ab63f087e308a61faa755c8151d53147c43349b18a36203a4d0c9a1135e0b644ea49a185ae0b544d049a393620b5c16a89a29c57109420e855e93a738ac4a882d912b926b64d682d913a53a9e24884c29d4b10d42af4b4d9d4a2d341d28acc9d4b0e9c1d08aca9d4704c420881049d430ecc243837107d13a7e01083629d3b03946594e518742394427c86750cca0e5a728c3a11ca13a6e68083e49d332fd46948e9780260d4274ac2c3029a0af240dc81b10393a4e28f86969d23156c2828afc933f0b5416b899e9d1f1ff43f9815f0fa53a3607981209d1706d414d4e8988060dbc42a499985ae2662743c51f03e53a1616682c51181359616582cd114931be06b806896570fe4220440787ea1124203458b8b1631bc60d44e789ce2caa056c07d00f601e46b240ab815a02ac7424bc780ee01ec1004b2580f601e45e34aa5954a2c92742cce905e1350632d835296e319845b84ce980f601e4674427d84fa35046824e8387f211c2740c5170d2d35d66ba820084cb0754132811f05851ba603d807d0dd139fe0ea8a89040603440474e7d859e1a5a73dc0e5027e0402081c0e5020539e62d686a69cef16cc6b34e75827a3872581c56d1605281e5018a0713fd39ce22988829c6f010471b4e718afe0a6a737c49f0a1939b60ea81d7033d13062ba84c085ff0b141698c1b05f6071c17f4df39be6046a735c4210c212d8e5b18b089cd308ac1408c069ccf03540b44be197c200d2732c2d90ada1f243e38cf096770cd428d8b3a8f93069c3e44c97818e032c5294ad795ae115464b4e6385b209441564b01893e2c022f0c52d0bc106b610b81ac9363275c16c89b096e304cc06485c6967308a40f04b33878e0d9a574c5650d2d2b6e56d812702462ba256dcadb02522dc2592cb2515912cc6010806496572b3c595812516712c8e591812516612c9659981251649398607481009cbf061c0ec41818302349a5a8c13316a10abe12882ae9a7f054c0884b17876e0f0458b40ff826234fc07f4c8b80e608240f28c8a8cab19542dd41fd81b207f265fc0c9197d39760c082250365327e0768c9e9cb70f3419483689cb328dc1a98e57801e00543714b5b86e22d6a72ac3231ba506e611681b89ca705440884e5187620f925b6c44d16d9393e12b855e94c30b345304e4d8aba155c21d48119026114c4084e4b8a463632724c29d18ed391e16486969c8b15841648d8a9c870a7453d4e4184920c4227ec56309f9328e0a38ca29c7f0efc6874e3d876610446874d4b81b201640aa8d4a9c7701ec11280bc9c730ee418d835086eb0dd403341dd81ce04bc08c418983ba07640c4850a996b04fc65a4e37862e0dbc71ac403067938ce24c850c9c632f5c1398bfc9c5f127c5764e2d98a604021fbc0e507ee106a6bfc507073d1f2612882768f8711d438f47bf8c6a0ab23dac69d09551a4e22986928f4b017402d855b0aa60a5a3cfc7a50f920064276879e8f4b00643cf84eb0f7e1e9428d8d7f0f86290c19d87b49aff0064272879e810700e40414a9d841e35fa061c155153900ee061803a9967014c65945dd82661772694c0531a51389e25e8607004d38160988e1c9b83158c6e04dd584b609aa581cb030b1136be0af848a9b2f04245f2c43d1c2210ea5f0c4291c092ef6142855e976f15542ab80f690370b5440d4bb3878a0fc224ec49d1b5d2c2e0d389f0944716046ea46c38d86288a582c5311c4e1502580c52d0a192be62be8d9695eb2bd45f08b0103da2eca0f5caf917ca2c2c0f58bbc95f32be40f281ed16092be657c81e9176d38ae16b82d5129d38a61e4847e95bf0fe456f424d81760932713c21d04461432712c21d03b1388e0248c809bb702946ed4c9f82960432600c0b7193d2f0e5e18c00849b02a412646d7807a1b5a710c25704d536be00f80331b5d387e080800b0cc5387607281009c3709241024e19849207fc1888e17844e078270ace0b1bb338146ec4dcd85963732709c22f0a6d38461e9836294af105c52b4e0f896e156c1364e0d858a0b5417e4e0b84aa2b7a690c463087126ce2bf84290abd26964d289b293330b544cc41f58a3e07d262cc13117e9246e12c826c9223246c6908910889f31642274e09852e381e078855e9c0b16046cb4e038a2214c40ec4e0184b2096c01a442984be380220fc429083e157a700c261006937fe1e483f09bfb06646c2491b85ae0b6448d49d990aa114c42c4237843208da4d9c9d905b226ca6fdc3df09190d061a0826d04b200d26c9c2d3058a364a6fcc58107fa09842af4d8584de09b412a82a29833066410249cf85aa3062225cd85089526ae4e782d91355269616b82d5134937de31686ec8ae3159c2b84df584a231960d38c649be703bc21e406182ee01826c8c2d51a7528d66c88a349be30b5c63f4bed85c22fb26f7c5631b15111e43c8861088e21fa08dc43d023610da6f6c0a7014a0bca6f5c32106c9378e12b8de2938b34041f345718ae215cc4e24de985420c3a5efc57d0abe12862508bde9bcf062c6134da78ada369a6dbc033033d369e24985151b6d16be2b385ae895b369c2564b6d99de2db43764b2d8a2a2cb26f2cd0107c51bce10486f2984b032c1078620965b161c6128b2c90f7112443d4de3854609aa6f0c2a318951a262e1868908f5) (ReplayFast.packedGroup 6 0x2b245148385166107de0bd81f703b52cc60fc8ac901720294598836283f328a40fc8e268bfb0db42fe41f99c5a2b340fc8ab502962adc038812d004a2af402a8145157203240a88ac5042e054c568836b087d34965628ab717ee085c1398d5496d72dac51441f9945207e45678b6b814a34920fccd471c5a2b340648b6b004a2af475181f91b0d38b651483911c4f02940344187830e07826c3c273158935be0638d479572348e01b8a2883f304b40a8814d02aa2ad45fb81f915a10a1e6a58ac48117134c0da4025814a02dc5148d23050e022c0128a28811702dc0d9801f014a30da012c0250972133c2698ad3159202941a58ac704e200dc55c808b07820c5c064836d1a8e0d4c562865d029a05546298bf7196a2b42012c0a5016e00940da4d47825a086c1e08d47082e2b440a78ab717ee35560388cb29a8f34a45df8073001e2afc1ab84b919c5343e13881b2986f30dc5144b8187aa0da2089c15102252dae750867b0bb10a3606d8b80842b0ec418c83968087010c18b80c90766015c33b867b0cb638f46878353156a102c20684b915a2338c0a98abf00e605d410a85a50b8e038c146811295c7007c0da43e58b362b4a01bcd8715920f945698d6f07ca2b4c5718acf006e2a8e1d98539159900de06a834b158e2a8c55e83e515a606046a38d0f006e197c55a8c9916d609c46aa4d87870a33926aacd5502e606a40de8d6f8a762b026aacd55157532361168ad3186302ec05b859b176311fc568458f85520472006c13d00a609cc00585c119a6335c00881ae8017002c006858e846f0ef411b460580ca28a2146c13102662ad41468ac48c0703bc70345fb8606180a236c37d15990c560aa847e820b017c082816588de2b2a082c105057211b41e9815517f602fc113805300ea0ec42e3866902ca2b3c6bb8421158e30841b08319072e00cc0d5c4f103c1059605f8053076201d42e185f7057201ec243816505ee32346c38bb1003a00c424f89b2820b38440188c8c8007102c06c8e2703562b241e38003062a12e475b8c308007016430086050bf6314c082810104e6000c5fb8ac500f2356c0a68bfb157602f455f82211ade2b0218accf71ab62aea0d5c40b1c4e086425e83c103563ac41ab8ac7062a01241a241ab8cba197c6298c99020200440d54e2786d60dfc1c38ac9158e0c5c1e08eb11c4e19740088e2c9d8f0e4406c80651d8b011c55d81bd18de2b0270fc6770ce6174c70f4ec3870a01a2760c38509a62f9c1b14ebf803601f40508acb00ca0e44566838517d22b2275ec05901ae02f26e9cab7054a048269bc0730426170261cc20b04222b0469b8abe97e70f2c23f4325864a2fca143cac3050e2ad25f4c66b17d1108e0968131025e2ad455b842301da04325f4c0c900ae0ec403a8c39158206045f486770b8204d4098812f15a22ad455b80ed1d4236d668a8ace987330e456884d518422b1c06b80c9076229e461b8acf003a2d6c33b865b1c7238f42058ab51997054c0864c3989aa308406483b1090a0f8c33b865b1c72103453c8ace97d3196c71c840b17d204c40978ab5193e2ada5f4c18100ae01d41d880c91a261994331867317d203247508ace97d3323c58c8ac697972f2c25c84d31b69060610382090416083c55f8abd03022b4a335c36d158e01241b58c808b470efc3358ad0806f2a8c55e820b01aa015c571834b159e2b1c18b8ac31aaa30e40348abb006e0e440b981bd159a0ecc0658e3d0b46196432f8ab70bf632640d4827104e62b146b7830517622afa551c3e515a608b426781b5003e30e21f2cc3b156a2a8c1f28ac09547135456383c11a8e2b8c5678d0f0cbe326406a8d5300d230dc55d801f1546087c27281b495472af410c84bd02e606bc561827306122b140a38aa287cb035461b80d506962b1c6a383c100b200840238abb1d7a2af45718069159e0dac1c88d0f159a196432d80cb199619dc1f283e9169a12045688149079e374c71d84f117d22afa75ec1bd1d6212f432f8c9919ed022e0458acc9d772a8c1848ac28c0f01646978d33157a181c55f4d4788163aec55a81451a8d3aee06a84171ad62b4275cc0cb07d12d7e0f28b5e9b8f0a1c5614b59842a2d626a7c1f704d9352e1408ac298530c6c18c8ac9158e01ae1bd806a8b7f01cc6a74355837a2aec51482c183ce16fc56641e7897a0f040658a2918b635545678ab91d420dc433b865b06a60d5418d81e7081a2b2c1608ad08cd70ee41d98acb159a01f46a5461789e214aa0b8c20b00aa1b8c2e2862102e205dc34581e3157e14ac5d4861709e20ad46e3431f8a5613c41cf42c1825e11bc55b41e7862e2b1c0078315041e032c1d980570b8e17142de86b71a32079c29584b9097a2af41608abb17d2338c55f41e786360c5c18f8015001e032c1d98057144e145c1d5866b0cde191435a84ff03ce189c16286f296fb0544088810b084600745678371159a32945144b71845e3a447094b17962e2ae465e80ed156e04e456283051bda30a258bc12f06662ada303cc6f06d61354563838507222b2458b84bd062e181c26a8ac701ae01cc10c8055097a1aec1e0831704e22dac55c8ac316fa2b14034836b07220d4c5b88acc9d6f00846524eb588623ace2cd8ad09d6312f418b83c106ad35be0ba8d6e963f132c58f4dcf86f22bca6e5ca9b06da))) (q (ReplayFast.packedGroup 6 0x2b0c1418b16802b0ebc07f8abd00aa03b455b807101de026400e85c30b8a17042e38caf19321a2c32d866902222b4c0d583cd159212f40e88015004e0d545608617005e353c0ed41d1875e02a40e841ab81da2adc0388099075e03fc55e80550b8632bc2e3866902222b4c2e0865b0152038c00e802f159606ac0f082a51a0a2b441e98ac9097a0c6c0e8c35314520dac03241ab95960ebc038809900aa171c33484f1164e0ebc018801d07360c6c18c8ac9158e0de41a34111875e038c01783d507ae0f445648ad11596341418d81aa80c303fc55e805501da2adc03880ef0132038c01782d102720444144846d195e01841d783d507ae0f442e38ac915a22b2c3348d0506360aa40e8839a80c3044407880ef163e11b46578111051203b455b813905a203fc55e80f101de038c018802f065e11fc56580610cd6163c55f447f8062044423f86b915920a240768ab700e2026409c80ff157a015407780f1065e171c334831b0a6e13c41cd447f82220a240768ab700e2026409c80ff157a015401880ef01e20cbc2e3866908da32bc16880e3005e2b4423f8acb1a0a0aa455f866b0a0a13c42af839b06362b2421a8b8088ff2adc1cf806180aa13c42838061157d0cbe1978ad1077e0eec5648acb17022b8c752432f80221ae4564832f07722b2a197c32f0abe10cc23f46b988622e02236c111051203b455b813901fe2af402a807101e203bc04c80310b8611b456886b907660ec45648acb0862027c72d46b9822203b455b813900e2026407f8abd00aa0a242e18029004600441d78615817a2b3406c8a2888db0ed41df8ac9013e11b461a4289804600a400880bf1aaa02f41e58acc8223008c014801115a6044405f8d55017a2b341e48eb283a313c43358abe82232b4c0768ab7027203fc55e805500e2026408881d10b82196c144840b1d6a2b247588cad158e0dac7118a2885133acc0e880310d722b245618d3f01fe2af425e805501da2adc03880990272171464c82d101e203bc00e802f04e20a245bd81af0dc2157c55f817306aa347455d8ac1093239b461f41d181de03b41e183c1077a2b445648acb18be396a088c01103a215f42bf811083a32b4c0768ab702720b4407f8abd00aa01c407880ef0132038c017855f093e19ac55f8177055218540e884f915962dac5a685c296d700c41d7839e8c2b038c30a8b4d995e0472335c2bf03c103fe6e380fe83570e6c15281aa850f00bc0da40ff805e06ca04cc099040e00bc0d9809901fe2b4c10d828685e319ac51440ff8132081c0178d2681332af41058ac1002200a410380991d7a28a204cc023157a2d345668211157e082c5608217158a08645698099040e038c017801107ae2b445b582f519460bc40f0827104c22ae417b83030a0a1214704829101fe2ad25b5c21915a60f4456583d715a2008c5a68acd04222afc1058ac1042e2b1407182a505722adc68285e50cd22c6456384d514512d3610c8ad300220f2c61c4b318dca3412571c3d10a060e7a23ec01102190d6623e8033003e0d64302c42306c50d6605483590c0911f6019842306c910fe09a843e88470e14514425f86fa33220fcc25f1b8637220f2cabd099e338a021cac906d6079425c84bd157a0e4c6708acf1576010c36a41e595920c5c1d9836b06a6196c33b86d480fb2b1c56483170766015c03e836b1aaa00441e7853b15a6079455c8a2900b2035c75e8d2f1a66088455e8abf158a12f40998d411a6d07960088eba80370f5400882231d7a006c357414b9aaa015401b8ab90726323c563814b06da2b443ac843e835b0044341414b806e2ae45f48acb079e01f4008814b1582035c697853b157a12f4569414b8972009462d8abb037a2af40348c81014e2b8a012c0371572108c0128181097200dc55c8be915960ecc6aa805700b206b40a58abf03ca2b4c25e8ce3157907962838c32835b0f3c03e83b31aaa015c00880bd035a2af425e8ad3170a08a45628abf05f2322a0d6c0111c7608b455f8ad300e60794612414b80e60794310412d9a520d4204ec0d900d1000e0018021194a00843578ac1006e2ae40638329159601d41908ac7159a2d341d8809d159e121c1b9810587c619d43328b18813b00dc55c80c708462f2c012cc5b1575000e708800309a62af2001c3d306c210c455a842b0816384425c8037157201640088003159a00946aa84c7099a1b7c56982191942003404e8ab7158a3b1403c82b700ca26cc642409d9c2212e41e98361081610c455a8131013a2b146aa85bf19422afc0828ab6804b000c56683b7004902761398c410359000e1e983610862000c012caf315a5000e01b8ab9156a04c47638002802328a4008836b1c4d00467168acd00220ed456881f915920ec45658329076e2b4c608852d08fa2e02008ce2d159a04b46928ab900222b140a8814d02aa2ad45fb8ad116d62b3c20781011b0e1762008ce2d159a35545988a29013a349455c8025157a0154096821700222ad40a9843f15a100460128abd00aa38b45668d55013a04b410b85c119ae09cc0d78011196502767168acd1aaa07e45648025157a02e403a8071013a2b2c55b8329029605340a78ab5158a2b44006840b081e0d841c18ace9b0f19ec36a4d259c5a2b346aa8025157a04b40a28143028e349455a4d558192351a598c4b903f2) (q (ReplayFast.packedGroup 6 0x63c5648031003a008c0148011075e0ee405e8acb1866141c17a826315f903fe5608061031e2b240768ac501fe168c51440ff958203b45628d6f004e2b4c00a8ab5026e01c40c78ac90132038c669840b082e2b441eb831481db01846b7802715a6005455a813700e2063c5648053013200bc0768d1303a2072c3328abf054a0784278850715960c6c1cd40ed831e2b24011802900220ebc1d9861480c3009c56980f1157a005455a81370132038c1178229158a2afc15480ed0239009e0788abd002a2ad409b8071031e2b241e0802701fe063c56480f1157a005455a813701c608741108abf158a0aa413980610d7503fe0c78ac901e22af425e8015156a038c0118029002203fc08880bf1aaa35bc07b80bd159a2b0413983c9078a2b145618ad115960c0c66a827c8223063c56483c101e22af400a8ab5026e01c408880279582009c5144111802a2ad40788abd02222b0c1398ac501fe06b2088c18f15920f0400a8ab5026e026403880e3196503fe0c78ac9078203c455e84bd002a2ad409b80710132038c1388cb301ef063c5648015156a038c0118029002202fc6aa80bd159a0f241e28ad10c262b2a078c02f01fe03c46b78a83158103c608a80ff01ee00bc08882250456087c55f8ac5158203c40e8411181fe0a1a07bc18f1592005401783c115a608b40dd8261080203da07fc02f01fe08ac6a581b281ff044456284cf01fe063c5648ad30782005455a813700e202640718cd308222b3c1208ac114f228a2120c015156a2b142678ad301fe063c56483c1026e026403880e319a6102c618802f03a22afc0e582a503b2078c0c78ac90782005455a813700e2014c04c82d50c4d072e00a8ab500e204dc04c80530b8a190c2ee81cb05bd074600a8ab500e204dc04c80530b8a190c1548c6b0bba072e17b816b157103fe0c78ac915a60f0400a8ab5026e01c4029809901c609c407f8ac11ade39746898abf1952163a0c7c18f145106a63418ac0831f0e1400e8c8082e3005455a8023005200445cd80df158a34bc1398abc827717545bd40ff843e00bc68740f184e206da076c5e30c8634642ef8cd702ee09cc0e581a9046a31aa00ac015013f00740538c3680c31804654811c804f35bc25e8a3305822aea00ac0ed156e03c40778031002a0744564802702762b442188c4d06d1009e01480230022005405e809f157209ec0138ad3051a2b041db818f017e018456280ff157a03b455b8071048205c204fc1d11592009c56980290046004400a80bd0062027c1e183b715a22b3421883ef199109060e88ac9002a00c425c8604813f03b455b812f00e2026401480230022005405e80bf01fe2af402a85c70cf60744564809f159603bc01882410972396c1b18c5f06d60df456886d51599090607f8abd00aa03b455b8071013200a40118011002a02f405f85c3195e063c0308ac501c606ac37041d1804e2b4c0c780290046004400a80bd017e018456280ff157a01540768ab700e2026407184bd0782348c55c812f0b861b8465781ab84e21b9408e409f804e2b4c1de80290046004400a80bd017e018456280ff157a01540768ab700e203bc04c80e3013e2b240d5810918be0bd456882a50276329c68241ab813e2b240138ad3077a063c01480230022005405e80bf00c22b1407f8abd01da2adc04c80e300620da425c81d11761027e0138ad301fe2af425e8242804f063c008801500c22b1407f8abd01da03c40778031054e009c565809f04820cbc2af85051d222afc13881091886180433281aa8483005400880ed00c22b140c78029004602f405f8ab70132038c14882f505e60a9417b8c6d158209043118ca91a0a2b442198314813f004407680ef01e2018456282a7004e2b2c25c809f04862b22013c5030a0e009c2af42a7802a018456280f101de2c7c7094243831e00a40118011002a02f405f8061158a03fc55e80ed156e026407183b903a22b44121812f1a8d090e03886e11cb209c45be41d180aa01c409d86e10b8609c46578b30835713c424f839b17020c6c564418f802a03c40778031031e2b2421186de831f00a40118011002a02f40308ac501fe2af40c78ad306aa2b045618283060637b20c7c01501e203bc58f818f157e14dc29c8507159a2b2c514803717d22ae20c7c0ed01de018456281c700222bf41418ac2804f0a4457e401580c22b1407f8abd00aa03b455b807101de0264071801d0052289c05483af0222005455f802703562b242368ad3031e0f5c1e88acd15a22b2c09d82f10636170c2e085c7195e196c3348d0503a238e41cd82a7055612ec25f824288db0d545608ac305862d1a0d5c0ff157a044400a8abf075e02a402a80ed156e01c404c83d3079a0f545688acb15a604ec2e386690d8a30a4514402781da03c40138ac907a60f34238402783562b3407f8abd0222005455f8177075e01540768ab700e202640718a27004e2b4c1eb83d115a22b2c09d82f10636170c2e085c70dc632bc32d8669097612fc6828e3907360a9c1558243882613d435f402782ee0ebc0768ab70132007401384bd0c1216fc330813b03a22b4418d83cf159506ae0888015157e0ebc0548061158a03fc55e80ed156e026401483c7031e0f245648ad315a212f409d85be822328a46aa8acd006e2ae40638243158100560308ac5002a) (ReplayFast.packedGroup 6 0x2ad402980111582060401b8ab90262171c3468385090a32ac0218acb02c21842021ccdd159a388c610401b870a134c7608be703060d641968367144606da008c03715723afc008804315a5004666e8acd006e2ae4008801b01e22b245f48aca808731bc26a8ac719ba2b3401b8ab9070a2b240218be915a201f45654015802a33745664015802a00dc55c809f026a04bc5688ab708622b245f48164813f00dc55c8011013e2b0406b8ebf01da03c406f8ad315a20f3c30340ed806e2ae45658be901da2b2206fc09f15821354563803715723afc06f8015002203c456980f3070a109c3578329159e3b041b989311d8a2af2079c09f1582135456380d7006e2ae4021806881e30f441118ebc802b005423e40ed813e2b0406b8ec2813f0054008809f15922b0c1c2806914e2042c64080a9085a09fc01086de813f027c56380491629037e01b8ab9002a12142438db515a1027e18b836d076606046aa8ac300ae00dc55c8015002204340858c95081609c456283510cba196c32085c10bfe01c46e9409982621044096409787660db466c4061872600dc55c8be915960ecc53c8069190200a456080a70152007c010865f041e06d434584b9063d009e564820f006e2ae41d98d55004e2af40f384bd157633dc3048cd70d6e1894295823d0d9a2d7c27881e3158a2afc64882b504d9009e1c980270c4a196c014c3b300d2323c64080a7158e007c1b68317036a12e41a94027806e2ae454e86cd05ee2b1456182811a05009624c84b680470c846e74015831e2b240138ab7002a0efc1dc816515a100566a3802900462b4c07680df15a203c40128015156a02640718c58804700740118ac118ba28a2011c18f1592008c55e84bd01be2b4401480f1004a005455a809906aa027c0304029804a008c55e80df15a2009c55b8015156a0264071846f159601d4014809715a608bc562813d1a55025e0148027156e037c568846f159600940118abd031e2b2400a8ab5013212f40068cb7158a13e41138abe805302ec01280df15a2005455a80e3012e35546b78acd158205c4111821d020e2b4c55f85d10cca00a2012c023157a037c568818f159200946aa8d6f01e22b3456080bb02e2088c10e8ad3157e12f45bd8aeb0051009600a8ab5004a027e0988d46804b008c55e818f159203d456280250442089c1178ac1157e2b4c0398177097a0d5468f402581e6005455a8023157a027c561827101ea2b140c78ac908222b3c06f8ad1002200940d48a3301ed0096138840b002212f40d38ad317e617ec5148acd004a2b0204fc015156a0264071809e81eb005455a8023157a02640718273013f027c07a8ad301da32ca07bc111157503d60118abd031e2b2400a8ab500a6026425e80f30b821b8466b8355035e2b040b98abb1aa628a2079c0df15a2009c55b807502c9008e06f8ad10046089455f822d15a601cc04c821f158235bc00a8ab500a608ac562813d0b8e19a4014c027156e063c564846f0d7a2b2a011c027156e03d4018801d004600a401781b3036a13244d940f1804600a400880bf1aaa02f41e48acc81bf00bc06f8abd01e208ac68780df157a03c41158015156a04fc0c78ac9082e009c55b80f501e60264071802f196a176433080f719a601cc03a800f157e2b2c1ab82b9097236240dd8509051e157a07bc02f01ed03c606f8abd005e2b1407880ff1ade2b0410f80f781ee12e40da40ff958a063c56480e3002a2ad40788cb50ba6037c55e813f082e014c04c8cd31a6e2afc11280ed07c903c606f8abd04e200540c78473004e2adc07a802f036e06cc6b08c8c81bf005455a80df04e604ec56240df81e22b040c78ac901be2b4c25e80ff002a2ad409f84170132038c07b800b19a504ee0788ac1031e2b2406f8ad3097a03fc00882710d062b0a07fc18f1592005455a80e3043a088455f8ac504e604ec65a40df81e22b0411180df01db009c55b802f00e601d455f80ed1595037e0788ac104460a2406f40f1802a2ad409f818f1592105c04c80e31ade28a401b8ab901fe2b4c5fa802f00e601d455f8acb01e204762838b3881ff35bc00a8ab5027e063c5648417013212f41aa806081e3009c55b818f1592005455a80e3054a0ae45628273196a18fc2ff40ed8a0e047c0f040df802a2ad404c813f031e2b2420b80e317e9018651b8e5706ad009e0138ad3031e2b2455180ed158a037c5608061002235bc00a8ab5026e01c4029809901c6344c65481ab00e203c455e8015156a04dc06f8ac11ade03fc25c8a331576063c564809901c6334c2088acf0223316c51440ed81be2b040788abd002a2ad413980ec81bf009c56980f1157a005455a813700e2063c564809901c6008c014801104460a2408880bd01be2b341d98ac314ae32cc568827104e617ec5624111804e2b4c00a8ab5026e01c40c78ac900a602641d783d107ae0f2c2e38acb15a22b34330811c81ff009c5698015156a04dc038818f1592014c04c8ac11ade04442e3866101fe0f441eb83cb15962b44566811d8636105c178835081ff005455a8011022a2edc0138ad31582018407f827101e22af41398ac5023a2b446b78137013201c402981111a2632a40718011166104760148023006200740178b7105ea366418a4111802a2ad40788abd01fe09cc5628271158201840138ad3022a))))) (q (q (q (ReplayFast.packedGroup 6 0x645f645fb803238021a0c019068110a600c842884c70064131433f80320cfa2f1c01918a9177600c8bfa8bb3006451745d580322e122e1c01918d916fe00c8c2a817b006405e4035803200d2051c0a315d916be6b288cf059e25a22d5c33b11b9168e3df86c88b1f0b1416488ce8aef0a0c7294555867602c42a285470d3e12aa2a8c3c5161115262b683d088b7062c5a442998146157a0e7c15f10b1028e00c81ce80b70cec4f540598c06043200cc05901460a8400c805a80bf299c25e8a9680b7028c14c847308b6152402f805b0f3615e4595445b8a92028c22d871e8a931e7c051847505310f862ca855704d5028e38a872d01460dac2b38d630ac2016438e871b0dee0f842c385af0d920b4411e831104921c02051c5670ac21e7c23987c30a921544221871d0e361bdc2c3826d0d9208f438083c50145154602f805b1aa114162cd8276862b29141398a9485530fd418a40598e2a13b402c872d0546095467886c7183e0aa463c84730aa21c7c6ac8ade8553016439682a90e4a1bec67886c7183e1b24355869b0546095438782d105aa14143848727155635b438081d50e5614545d145518e5a2db43cf42a989d61c52147c3b306a102ce33283588163146c147405d8a3612443da40598aa21cb43cf805900b6017414982d10f4a0aa47058b6d0e3d0166383870f016602c402c82f305ae2a022a9ce3116d115465b0870f016602c427682f30aa2138c16b801900ba1e845c787568aa313b43b641e782be079a284ce6d1555141602e805b0546095473845038abe0aec72f44fd858e0b2445844f9858e0b2445244f5844e061a26ac94f059e22ca267c4cf024e049459b44cf8006048c57744c980f2363a1e0c5630aca2872043c3b107460f8c6808086862f0c5c1e0440194462f821e0c0570782330a1ffc55f064f10041ff8034839b0b5c1668326827b0edc1f4413982ee08440e64137827204dc098813d16dd04e6264812f02722d52264cb51169d0f462b08cf4856f0f446bf407b80f635ea0a6c14d056e3a3225fc4090a1d12ee1fc843a895f154c286447f859e258223ec429177911ee0a88145061e3002236c3591a6a38e2169c2d31432147c4c942d38a3a146c4c0421f843e0bf208bc2d3022e37d2157c2af19fa37d2227c9af0a3626a2225c3211c21111e16a8422888b16ac6de442385fa33ec678441b85ae191a203cd4907ef0b5416c88b487cb131c34343ad82be2982157c2d3055d06b657486910aca0cd41ef8451035a123409483ac87b7057c70643cf8ab6136a13ec27d0b19084e10b821317890a461488884830f155c2ae8186822703bc08943cb85b233ba1e2c51b1b7109862b782608737032475043698ad23a9a1acc3b9150908561d0821486af0ecc2fe41fb83f631d21aac24903fd0d4e2068e3e83bb048c0ee434d81a61b62197c2551bb10c7e28a8dee862b15942a842f18a3612ba11bc055046d0b7e22784468583142c28883d51af10ab606786d8855704dc73042a98aaa3512079c0f31b960dc41b78a9881e703cc54b8373153d0a9e67c84b08523367c427428f8676114c5b1428d8c5a09da144c5750f9103e61fa856b08a6161c34986c90d8e1b4433e86810d2a101c2bb841b07ee1224020813101f203242e68cfe850f15846c5427f8ac6124428d869d14b509f667d8e0c84f7115459d4261892a1dd2121c5630aca27fa120c3f90abd08f628f8e7c845f112c4378870845b0a7c53d422b854209a42ab8594825b1244096422584aa385210fcc7104ed087612886c084071a8c26041e7888a1bba0f2c03d067a195404241d1891e1514382850c8397073c28841c98262058a0dcc4cf037106f60de88a3058a22820dec2cb058e22fa0ddc2cf0592259a0d6c565069906ae0d581ad127906be04d8360835b24bc0d58335126506ae660892e8353033c048418f8776120c23d4185997e326c5f141818f9239e426041798936066425b417381360d920b8c03d01820494601811882cb00bc00e819e808f011c640416185922c820a5c1d50405050e28a84fc827714b4717412d867612aa088ce7310e9041e0a18e6681ff03fc4438879088a21fa07fc0ff10f621c207fc4531b0503ee431886508a621b207bc249061903d65588ab30b362a52079cdcb154100de02e803681e3173407d40ed8392094416c82c70559037e16b8dcc813f0fd419d840481330b2c6e0409783aa144203ec19704d9002e063800a80c3206c16b82d9105d010e06483da806f05e4192402986420d82013c4cd189d006e63184ee802b099c1924003800628a2008c21d1a61003e7248c82801b06140da400b841e1702001c00315a6002c564838515e60084640400b80062b4c0088ac1030233745668d55006e2ae400a8ab50262014c1d9800b159e0e4c7118c5b158e2aec1b6800d0b82196c0148097157a06f40a5400d80e61d6455f81bd03c9002e1d9813106e21044005800f1d31000e0088ac1030233745668d55006e2ae400a8ab50262014c1db8003159200345678ea10822387a006cac919ba2b340308abd06aa009a005c3710131000e66e8acd076e004456081811aaa00dc55c8015156a04c41c28ac300362af4001807300ea01c455f8acb156e1844204840b0972002c0068ac504e22902001c3850086000c568404399ba2b346aa83b7002a) (ReplayFast.packedGroup 6 0x291453a8ab3155204c411b419f89ee0a84133845f05be07dc3d287a11c921ed40cf8541189e03cc3ba419f8126067a3dac4f70542117c16f81f7062215dc3d287a105ee36a452a8a7f153629145188a3b14560104098812901ca32723d2c3111c9206640c8819709de11140cb819103321e946c684cb098a1e6a3d2cda91aea0d0c3cf4445802e385c1a182011b5203cc2668d8c83ef13dc15082671c9209241818ccd048e14fc0fb8aab08be0b7c3d2801d0042013c0ce84ef002e03cc26384d106c211142af47a58f42117c16f819f0eea03cc1b2858301351dd642f87dd101a21842cac2cf0ee9067e3d0845f05be137400b819f02ca03cc26881af188a111605c83f30242139c3f587e10fc611143f244f784d6155c1278e21061e05341688313199a2e2422e822f0b2a139c3f587e90fb213dc3ea47a1896a1e8210cc0c11911085e0d389fc8423084410c821717d51e866db83488f3f139c54d87dd0fc20cd43ef416989a206ba05bc0a7016e05a23cdcce904ae0ffa38acc770e291d5e04d8c49035d1c9e5368a6706da29a2177c29d19d20bba392c04704dd1c2605d8cba8bff066413744a197e212842ff470188ae37ec6338c1c8df71c9c37d46cd8e4a1c02224c4490aa115266738a6480b70cdc02d434183220d02076c0ed0d9a21dc2298884863f0b343ab40ed8d9a03b418f8827104611542a4431f81da20743eb82cd063d1526275881e81db1b342b6854901da1b94408851907a103b636687090a92202c28c8cf10d921b1c31a86ab183e03b412b8ba3109a1fcc2708da710951dfe28c8517101d15262c28dfd0d9a161475684af0a2a1db416685488edb211c22988488eaf0b5c58146cd8d9a20ac366884f0eae20fc1488d928d9b1b3440e876d100e0b2c3bac51917591db6366881d0b0a1f5c166876d1bfa209a3b6c51517591d663fc85510fed1b363ba87590b0a0a8c3668dfd0ada161c364816b0efe118c3b68b9e8eff1dd42c286cd1bfa15b42c386d30c9e1dfc06f87d48eff15b42c386d30c9e3a3c3bf88928eeb161415186cd1bfa15b43ba880b0a322c82130c1a704c11dd671081bc8edb057c40988710a3208723acc4eb0d9b1b34425856d0b0a161c369864f05461c6c71086bf13420bf23abc5851bc51cee0c6895e8d9b1614151856d0d9a09ba39bc5570d191cb65a4818704d91cae16682cb11511c9e16682c511651c9616682cb113d1c7628c8e7c855f0b14157455588a6155209ec0cb027913d6064871c878315841e042b5856a13d2089c28b022506062ba81808e3f0ec4728432f8ab20cba0c7c135031d010e09a80428e3b0ecc5ad41798e6e05e238dc7e51b42212a23fc71b059211fa38dc8c5058e22a238acdd5021d1bbe164889e87df30bc1f786ee8a8f2b5c2a3873a8e1f0b2c16288088e13211c22a88428def1bdc16682c50fb11c1e37287db059e202a380c8b5059e254237dc997059222d237bc7db059220ba377cc2f13a11b9616582cd0fa91b8e4b682cf11a51b8637088d1059e25aa370c2cb059a229a2fdc5fb139a0b2446845fb859a0b14461435d8afa156c1ae85fa8dab268428e89d28d9b062c596435d86ba136a321c643112a0b3c47f46c58d8a232416789628d8b0b1c16488ac8d7f1afc46482cd13a91afe16282c911b11af60ca891a85e72aac74a82f28d7701845fe45699642151c2b68569138226f43dd89c88d0315a434046618c2a198446c46b98d7222bc16489648d730b3c16388ca8cab195444b82cb11251abe35788af0596236a357c2cd059e25ca351c11f1bbd1a7e0198021033e09b2076c0ed10391a7623d830f02aa1102349c2c710151a4601883fb02351a362ae8df281f303e446a40ed909e202c076882e8d07057c68446818ad615b44e1466b8a3e145c4ca46238c4607fa334c0d31b59198616789708cbf159c2cf4655859e0b3448046479222167a321c2c9058e224a320c3fd0b02365a31fc15f1bf5189e452851f11b91896457851f11dd188e6d682008c3311d46d74399873221f230ac2cb059a22b2304c7e510ce020440a46018a36145450d44af9102114c43941bd837a12bc16482cf12b913ce0198021033d06260c4850e897f02946ee43ef859a231a1f6c3ed07de02f2173c2e705d202f2257c2cd037903e623a80f8882b08d46834399889221ca10ec2cd15d105861fd860082730b440e8401790c2005c5788831140e158409c856108a62d9c723851b13f504e65b38e470a3627da00bc81f0ada163436486c70c6a307c314861510620b641288b9d059231fc597827708e633ac73180fd022a12bc0bb81c7034203f41e184730ada15840b086090a36145409c8b590c3212e42488669043a0e6420a8017081234844fc44af8c6a0b2473181c70a4627fc5018ae9079613cc5008a0507f22c0425784bf0881185e1678dc08c2b237c47188e10aaa2372309c51b050d18261638dc08c0f26644d3899905b2272a302c09b0dbd163e742858f1395180e05480b902cd01ee03d83a307422c3203dcbff074e2c3a02cc0590535006600c807a8993006426443ff80320ffa193c019064d100600c840088fb006423e42c180320b020e5c019039505e600c817889430064250460180322f7a192c0190649005600c80148bff00644d9449b8032126a197c019065d089600c82248bfb)) (q (ReplayFast.packedGroup 6 0x384405c810b1c99014600b82ef05420a7400784ef0afa0924123853b049609b42ae8c0706ba02441a180508367131c71541a983f62a320bbc2171369052624f816081271ffc3ac88048097125c0b040178292012c13382ef0542003c00b80b718ae2d9423189d902ee06740ca84b302c2024a0bbc04b04ce0bbc150829d001e13bc0bb8191032e3634262816082ef0d0c6b8830502ca06a465e81b2812714dc2a040178292012c13382ef05420a740078237033a06540cc84b3096a024c23189d902c235a41888c61153628ec53f8a6f1462005c53a804102ee07a458388af112622c4732889e846f0524025826705420a7400784ef0afa0c4423189d90f4a05942798c9507f212ec662811a8293012c14e8237016e35c462b8b65060a0a844ec846304ce0bbc0078241033a06540cc8499096a024c1ff82a910a6203443081490fb906ce0d98a6e855303cc134ca6f086a06ce0d98315104108de025826705de0a8414e800f048206740ca8199093212d4049816106220fe41ff82370dba10bc2888a411d0508de16889d908c608dc0f5826901fa0ccc27388e511ce22dc63d81a70f8e09d2134c43908ca1e7a11bc0f30a720c1c11b416195f2058401a424189de15f424f824083d7240c134851f1259052628f82cf17590386018834880970a84231826d04b2096c5a482a1053a003c4ec80e1066202dc62b8cbd0096393414984730292176460c81d903d623f44848905121a0aa44814331801e0a74150826d04b6276418885570aba32547348e4d052611cc40287ef0fee1ff43fa82a98ada31a2070c9d90686012c14981ab1535012e070804a84bf097c26d4269920624d444c822b859e0a1a0fdca8f06da2a4a0dcce5d037238ca0efc1df147907de674875083bf28e451f41b3953628c41d38aae833f29a41b78a66821f29b41b98a66801f003c06ec04700d2390c5a480a7014a092c06a8ae4801f003c0d98e431236043c0ef81f70542117c16f80dd0a4614c429681b909de0a4c24c8025033e2d240ec8e03170607ac48689091722241a0fbce4304d2312c186855b0551077e08781b31236003c12483090a761174625822b1c4a08da087c1b31236390c007804b03be0a8422f82df03ee0a4c0fd85231692043a0fdc00f0366246c0ef81f706220b44150845f05be390c0258293046e071c1368b49049e1fec3e988050fe215ac2c382c90b4507de00781b31236077c15082490a7608dc5a48e2483bf2e241898269189614ec71281de8367003c0fb81fb053a0a8417782670612037429684ef0b0606540ce84b307fd03762a080dd03662ecc59384ee83f707dc0078e491c4209ac2ad81fb061a0aa60a3863d160a0bd20fdce21001e14ec61f845d07c208da0fbc00f03ee0a8422f82a906220b440fd85230a5e14e4296836709de12d40798d3b10c107ee00781f70542117c16f82a906220a7411b854102f607ec0cc819d096a2ea46d4879e83f708dc16f845f03f60d0c183ca410f3d0aa600781f7054214ec1818237187e34341548469164d0aa668684ef08d2178211bcb011c6613ba0fbc3130a7638841358c3f03bf156c28641b38a5a17845d98540833f0ab460c410f900a1fc45dd87ee802f28ec52a81291461003e007801719ce386c48d872500d20a841368b49014a092c06a845f05be13640ef8306802f003c5a4801703ee003c48d8e4303be117411582df046e0c24070829305be1fb40d481ea81c302dc0d94017801e2d2400b404b981a2fe41884017833e08dc150845f05be003c48d8e43002e13740db80e10a82012c08787f5052729bc5238a62821f246c0db80f314de298c198826d049e291c40288010ff61fe44018681092a0aa2070c2370542117c16f8017001e390c48d84dd036e07dc18180e0802f067c11b82a1001e390c2778017021e0d0c150845f01e613342a0410f846e0a84181845f05be003c48d8e43181a07dc070ca6f04da096c087831501c1067e0078b49033e003c48d853f062208dc150845f05be07dc0ef8e0f069a07ac136814d09ce1f520cfc00f169208dc29f83110542117c16f81f7001e246c0ef829304be067c010814d1b520c1e27381eb0fa90a4e11b82a109de003c721891b0a7e0c445fc85390526155c1e74293801e09b211bc00f04dd07de007891b06aa386c0fb80cf05260c1411b8d8d1672357c686429386aa03dc15a826883ef003c48d8b491c31003e023800e833f33241e3836709ba1a7a025c4dd189d003e183800f033e012c2a08c57016e14da0cfc307001e15041498267053a11740fb819f00961374266853515222e4c00b834301e50c1e11b804a852711740cf82df151507de22e800f00961bfc0cc8191032e07dc27782371b1a132c2628e490526099c1ff4293861a3884222423781ba315c1f841f788ba067e15083e0801f012c1248309060e003c38a829308ba0f8416f855301c320b441587d70b2a201a025c4f705420b7c22f82ef03ee0c442bb8cb10f4a31840cf85330042012c0ce84ef097208dc070453389ee0a84177845f05be07dc3d2819f1c921ed429984ef0b061af4259879a8a670c4404980e181c217f42998540833f07dc18884f70542117c16f8cb10aee1e946308e49033e0074010804f009606742778017097208dc0798361017204843cf42378a7236945378a5514fe) (q (ReplayFast.packedGroup 6 0xa1c3648635169227341468bbb1cca071c2918e6f13e106f60e389ce83530a1c30989130ada005c4928589013e06a4369864f0d9218d45a482ff123905762b081cd05ae30b40ac815d037a334410783c30d41074e507851f1315061e0cc850882e3007c1a040ff84aa1cda06ec0310c81033e064843e816f0c6438f40b1825e05c2047c0c9062d005e15f80170162023c1aa82290e59023e12485411c36034c1aa808f169209b400f8187016e3862058c017001e09245448cf10d8e307c7218567013e16140678541071a0e44272826d049e037407f81ff061202c418a83130796250a067ce1b06aa074c291852f0a0e28d469d847305a2390406784c904da157423842bf9c86005c007809f06aa071c5a482d3057e227445e88c91cca139447d42bf813e33c43648e45057d0b4e2cb809f19e21b2431a82d31cc6209a169c09f057f27a44f1845306210aa615f83d0802f390c00b40fb8b0a03ea12dc33b096107de22b8dc4802f07dc2c28b49002d096616882e305c231fc1f68dd083eb165c12d81f4835306a412c41bf9d5606fc4d84087818a021a122c8f11c8e27820efc0bb0c6106f62b085670dcd068606b8204829739fc026814a813f16141368255013e13ac0078330813f027c72185851b09027e04f85850666378204fc585002e1ba40fb80ec802f005c04f81a08353146c28e8904834306f42b381df001e33c4363862903ea0aa412282d303520b645dd82510afa0d6c6a6835d04ee148c23980fd034211042ac84da85a733c4364869b08fe202416787550676230a154c1f519e21b2431a856707a2096e4bf851b0a3a257c4aa8e631cca071c580897c83eb159c36283d112fe096c0d189590a3e26ea0d1c2d90345077e32181de837b07d415481bd050d0aa636a81bd04d233c4369864f01da096c15481a399e21b1c31486c90c6a34ec6a683c30ace13c473282511cc609dc0e381a316022d6428f8a148553113c6e6895884b7277c28f896283eb06f40efc56719e20f4436482591b82146c48241a9848a399435c409f866603b404f8d3b0a4638cc24c84eb060e029c05d83f11609027e0de89d30482147c143401783ea06a413688410ab6093c00b83c105a61b6c33f85990c7615c443c882d05b2398c373888d038e148c43680ff013e14340ef41a983ea0ccc17682a3134a13ac0d442599216147c49e41f584da09646c283d5049e07d412d856707a211fc1f0824484b71b141cc8bac83eb159c2cb81f501fe161c3648eab0a361474154831312fa39944aa425984da0ccc12d825905da03b41518025067e117c16f86ba87c3190c35c8a4316ea399419d873a87ab139400743cf8a7203ca149c12905250f161668daa852712f43f341ff83fe39741494315862a24621bec37d125502c648789230ada02c21bec9251252155449340b1923e2484058891c86bb15b41288ae6848b135416386ee844f029c12282270c450c3e187883885272a2c1338292866713ac0074331854617fa182cadd060a1a6218ac915122e155448943138ac215442c38939127e1b241fa8db0862320ec1e2883280bb0cec02e430f889a20da186c5870d8e18a413b81a713ea365447d4309929624ec2a88944860f30f424e81d8860b18a4144430393aa27a40af88c880072b6c591800285df0b246c041cb806a0e740e542bf8a8a0652154c5691b82146c4af42a18a361662146c44f1cc6275428d89cc84e7267c4d6426f8a3614744bc42698a361474407424b858a1a5c2cc86490c760bfa0a8c333170e054415f41bb8aae0d6c346418983761faa0bbc409031200cc0bb424791be16ac47141a988be06a2120c24105b20b5c4e6424193360b544d44237981608dc6048371180908de1b78373181d085e42882c5108105de252817683f715cc2cf828d0dd907d60fa851b0a3a25da0fac9830a3e28220f5c9ab05aa0b5c4ce41df93ce1b0c4c441cf8e561b8a0dfc51d1d5106ee443815f10a106a616f8bfc833b073c42141958ac6368a0c4c363186a102405d818882ef380c285416587aa0f34289410f91ea0b3c4c2410b88760e0422040dd8aae0e341be868c801f03740074081813610f2028c51f1759005e27e81bb1199003e00b8c770102005c007857909d2138c028824904d607dc2ae8257021e042c279826e821f1c2462b8de88217091c12485c306c6043a040ce490102092c00b816501721d3400b808102ca02e40854165810209240fb824b048e005c00780bd08f609ac0b2830f08c6178c726416582aa118c726410f88f61a742f18440821738845cc4091821e29ba040ce4900a3005c1868313028e02dc17a80171c41012e53f8a7d06e629da00bc0170542003c177805104ce02440ca819d009614fc25984b503320a74641818b060608c408584431c56107c0d481eb0102239445b8d0b11cd0206040858d10c1020636486cf0c3618340df816502ee0b3c04081f483531c9c0d481df04e62084403882d0fae147c115416592ea069c4a9410b80a2003c04884b5002e0a841778267032a067429f84b303320a746418ccd06060c244ec83ff04d22764079810b0666119421c410b9a1a139c460862711ce13e45d64091802e0a7402882670542003c124816509de118c1fc857d0abe131c08d40518542118c14e826d00a2003c2ab868d04b6137470783210d0e) (ReplayFast.packedGroup 6 0x2994024837117a20c84050842904c603545ca848701ae096418582731799018e06c8bd5076a01bc05f8688809b09241b580d917aa02a40268023004e13345e78427084229942048b5d17b2035c06680d517a601ec2eb805317922bec5ca82470b6219440218215041213c46ae8bc4809b092406c8bd5017e02a45ed806317b2093c5e7868706420ddc25c81b30816109c5ae813f009a2f2406880db15f62e542428267967a04a45538e0484b3029405380a104c610a417a404d97b22f6c05280a70142096457d804d04c610a417a859b1799096606c8bd517b6083c5ec83b7017e02a40378bb50b361a2c5e6852b09e20ad41cf876a849f018c5ec80d917aa0edc05f8a6501ae033406a8bc915f62e541d38247090a2712031c0d917aa0edc124836b017e02a40528d771cd610845e78bd306c201d41d080310042299403180d7019a346c5ca8bc915f62d74123820f00a604c4663424986d603645ea8a6517a20db47118bce8107012412383a317a60c8c0418b3c848f00ec62d8bae81070d1c04184b5175d09160118bd084870494120c46f16fd036606c8a64846f359c59e422f90e2057c3f042298586072e08f81ca8353095c0d4414b853a3882012c14b004907fe2b982771bee31ca0f3c199013d074e16c828883a3003c15141c19316057c4b841af86c6134436f842b035d06f613781d2835b15340de81d08343159435a41738ac63a4a0b0c7f908a61ff202ec5cf0cae105c1df8e9707b9000e00782a309c6003c15185930006099c0b0800f05460174027859115ed01760018267008e35a40b0800f054605ac117805d02e62ccc29c8a6f14aa1c6c54d8aa115660ce425e887480bb21643ee8855103e210c42b82d703cd000e02e800f1692068403480d901aa29c46ab8e23190200740528121014e0bac15185930006101c11b41a1801e2d2422e822f05da018454a405d80ba2d240d0800f05da181c117845d1529017600781610b5e090c42d885510ba017442940e1803a03820d4c2bd04420bca0d0cd57034201a20d1c0a509b1061e0538b9682e703cc2c8817282c3003c27482a282bb2f441df8bd88273057c246400380062a941b684cf16ee133c5708b28821f147c0d640fb8fee0cec3fc40b58ac60172049c3df14a1023e0ea82f280b7043c04780ed0952005c0c5805b0ace33c43638c1f0126309c08885fb0551024e67886d30c9e1b2431a80170952016c04780ed021e07fc69d85231a9a0f0c2788597012612e47178e6f038e0a3421182fb026a031c107852b0d6e02d407584831172162c46140b58f4e1e8c2e340938b2e33c4367860d002e12a402d808f01da043c0ff818b012602d40758925135227c40d381c081d7057c21140b59a9a11e45b68cf10d8e18a4367860d1a760f0c00b818b11721d0444d88ef11a2305c0d3852918ca08e413a80eb17e9024e67886c70c521b3c352860d002e12a402d808f01da043c0ff8d3b1a9a0f0c0c587a7127623ac4dc8a1113da305c0d385291606319411c836904ea05640758dbe811f024c00b818b01f6165c5ba84a9001e0dac08781970322016c2b1856719e2309c36486d1091e152c249869b048a1a543d887af142626fc50d84b104ae05845068b6d172211d422682db05ba1224245808f016903ee00b818b055212a400b818b00b6145404989410ace26fc1ea85890c021b3c0d3860d0381024e00784e5012603ec25480171ad2003c087805b027220844318cf1002e114c43486d10d2a1b3c35281a7092213042918d8d07b219a41c6848d15fe04a45a0413984921bfc0078017032e161475688b911de399409c88c2812703ec2b384a90b0a016c49b8453012503ee254800f002e043c0cb805b0f5224ec4dc8a11049239944ee80fb027309640c3410f8952005c0c5805b021e1b8413482a8821f12a41ea805b021e005c0c5859716ea0572087c1bf050d016e08780ed0a36005c0c582a900b6159c28d87210b121b24363869b183e12c419d81111719016e28d80170316043c1548b750d5e139402d411184ae2b540ea8138821f043c08880170a36062c2b38cf116ea1c8436484930d3612c419d81a3001d044628d8017031633c41438b750d921a6c258833b001e139412486ff001e06a4088825704b22b52087c0170316146c678828716ea1b2434d84b10676003c272810e83ff065c1688187048105764be82cf11dd016e28d801703162dd407684f119e21b2434d84b106760cdc02d82470f2e1cac3cc815d136d06a647a82c913c9068e2728a1e802f068c00b841901d9068e0d181a8839b198414341a9802e027c0d48b490d7e0a1a0d1c419013e005c0d481ff0b2e2d240e689a10846057c181894b0346271a0e6c9a111f222f4479889d1192114c2b682510b1637c418681c7039907fe00b809f0352212a0fac56b089106a620c81a8839b148c73741a9802e06a40e68b490bf507360d480170b0a07346f082cd058a2e342cb833b04f6290c2c784e51195073600b85851bc2005c0d481cd171a15b42cb833b04f611242a88a430b1e0fbc221826d0aba07d416483f706ba236c07e873283eb13944eb41cd96921bea0d4c1cd0c2606a400b858519e20a1c369864f03fe378467886d30c9e1b2431a809f03ea0bfc41941ff91722d244cd83db1371073600b8613135206a4076809f19e2)))) (q (q (ReplayFast.packedGroup 6 0x2f3a01ec36b07222f445eb8b3d17aa004c062812716fe30ec5ae846f17b212041d9805d1a2d00e65328b3d17ae000406081350252120c009816301c617d45e7865b06a62f441bf83cd07e1004e5ea80c5167a00e40218bd7009a2f3c1b984030dae00f42da801301e10136000804c80872f5459e803914ca02140678bd10086323c5e740438766010a067c38308422f6408285d10b661b5c5e7804919b502165328bd5018a2cf401c80cf17a20e0c3088bd307460ec404285b10b76194433d83e7022608ec6bb8b95090a2f62089c3830c222f4c5ea8b19179d033e5ea8b3d00720ecc0678bcf00870e9c1b68042820b2cf420584271cf62d72080c06f167a0004072813f17ea387410385d1099216cc6b38b9481df2cf407281290072172470240e9967a048c0738bd717c629940718bce81b72cf4073812f01b5038e1918049070e0d1206dc5df023103660638d4281af102c20b8c9f16b903561c1806881a3339c57d40cd98fa2992041c1310392104404185f0817f31f45e740b197b6083c5e440a1818a31f45ea408988de2f62043c37917a1020e32b85cf06a2004c080407b833a1f72033c53d1791018e1c88008809b0d2c5324043818a3a6c042403d874e0792002c00116ae323c5e78b7f167a048c68a8bd900120dac1c7838317aa05740648485000a008e6ab8afa801301a4000c00100122dfc03d806715f500260d18008800300040314005874e379436b400180022f6409a80d917aa121405f816300022f6406c8bd5009a361c2fc400194ca010c5ca8009014a033457d800500022f3c06c8bd5019a2bec004802300862e5405886d70b62176c01e8113029a2d7458e8b7e807b03645ea80cd15f600045e786d70b6e17dc06b8bc90012008c0218b95016202fc6a18bcc8003010c5ca8a65019a2bec0008bd7007a0e2406b8bc90046002402680d917aa02fc05280a7010e044c0a68b5d16fe2fbc041408797922e545e6830b1a5900f600480a5000b049426c8b7e800329940668afb01ae2f24004802300862e54058804d01b22f5405f80a5090e0224092824316fe2f4c01e8e8d0762021c15282bb000200143798bc48113299405080d917aa010c5ca8009004602c465f85f30b66121c53280cd15f6035c5e480bf0b72021404483a306462f4a058c13302622f340898b5c8143033457d80391679022600480a70142078c0f681e9175e2f140be804f04c60762033c127167900f6004855b0aae157405381e303d20222011ca65081603645ea80bf019a03540118afb172a2f44210843117ae2d74243813104cd008e0118bcf019a2bec01e80d917aa0e9c20583570cb219942d98066804703645ea8023076e0ecc1228bda8113140c5e240238046033c5eb40238046299422180090aae15740508049011210f419082630852321a044c0090aae157414580ef0862046a011c063179a055c53280d70616008c6478bd68047299406b8bc905f20834099807b15f603645ea848700de1c3410c400994ca008c5eb8009009a03645ea80bf019a035457d8b95090e02245e783a70162090c5e983b1020902c60668afb01b22f540448bcf074e008c5eb80d5172a121c02680bf0dae16ec33d83ea811302245e8800901520c841bd81ae8113033457d80d5172a008c5eb800901b22f5405080b1179e012404483a317a611ac72a846f16fe049409780d10232038c074829916ba10cc66540d18bca19ec1cd408981b22f5406a8b95019a2bec0118bd7011213d2033c0cd15f603540338b94816303545ca80cd15f603645ea83a709ea19dc3298e371679008e004802317a201ec57d8a65019e2f3c06c8bd5074e01340588b7f08de2f4c236840b097d02c606c8bd5074e03545ca80b101ce2cf2067cc8f14c9022633a85b3046d019e05f808506b2036a011c009015210841c0816917810026011800880770e04212841d0c09008e06c8bd517b21214031400997b200245e8807b15f6018c037805701b22f5402680cf004603645ea83b514ca035c5e4820d04122f345e280670cea19942d9803b17a60c6c1d18394807703645ea80bf014e141c0d9803b175e05ec548811d03c60ae4068808883670e9c15b8323179d008e5ed81b300de015c06c8bd5009a083c067806280132f64004802317a60ca453280d71792083c1048bdb056e2f12068c12516fd008e06c8bd5076a034433a8665004606ce5e480d714c9008e06c8bd5041e2f6c58c802281a3013406c8bd5017e0f8c1d18afb01a23ae45e4400980122bec03dc0cd14c9019e02680d917aa02fc1f440098012018e5ca804381aa2992011c023179d002603780d917aa2f641da804d014e018c20580670ca2010c000800914ca035c5e4807b17a60e8c043839703c607b40f484f1175e2a445e2407b94ca0e143084067809a03645ea80bf0ce60f8c1d383a3179e2f4c308837b14c9018e5ec813500de03645ea83b5017e1a240268a65070a1e72026c0d917aa02a41b5804d17ae0dcc1b88a65179e2f4406b80cd01aa0c840118bc915f62e541b08bdb090e102c107806717b201ec09a86df00c610b40298b5c80cf03645ea804d17ae299406b8bc906e22f441b98bcf00462f6c10783b706d603545ca8487019a2bec03780bf00ce2d740298131195631441d180db84862f4a03dc0d917aa01345eb8373179e) (q (ReplayFast.packedGroup 6 0x159c031885f000a20c416a81ad0e42214a002c4a90b0a33c40218005101a018c42f813b09dd018e03180670a4a01ae271885c80cf019c007884300d620c416a885b0a2a158c3ee83c510b101ae007884300d601de16687dc80d721640358067001e210c42d85150ac6050c34b8599038e1bac6ce881f04ba01fc3ee406b801e019c42d85630086210c40687dd00f61c746eb406789d2018a032c00f1085018e3ee88610ac2003c42182cd19e21b24740885280870194271804300c61ffc40282870a361fda032c7f90086018c3ff8801016a1fda021c7f900ca165c03187ff00ce20142b387f701f607d42a887fb088633c4364869b025a200402182a680cf13b4032c00f0fe60b343e9406389d220140b088050fee018c0f387ec80c720142c686c90ac208f43e940138dd2004a02ec3350125013628f8a16809300ac0b8404587f60202021c25503750106274885a807f095c5568227011d009613e88388027004c012403d90b606344064035859e00d2002c235000900e6724805a806b147c2d34027846a3442011c02f0d45006601a81971b09004e24c80970326066c132839d006900461688aad1341002600881a8800f13b400740058d9e18340e2400194ca00140218bcf00122f4c0318bd500022f5c1b98b3d0082100c5dc4001800a000406a4005800e004c0028b95028a324a009c005172a000400381451c92059a003cbd1000a2e540008b5d000e105c6b58bd8800f001c0048bd317a2004c05985d0802700245e98bd116ba001c00c8e3906d60c6c1dc8a65167a039402b80750002040c1ee82ab1cea09c45ec8b7f179a356c5d7803f00260e5c33385a502ea29045e24013800201e42ea80090025006659e80e500122f4c18d83b90002196432e866518a60e5c08183dd055639d41388bd916fe2f3403c85d5002729043b5400780122f4c0038bcf074a00f2003cb5d000e2f545e8800100262bec53283871bfe2f6409f80a1000a2e54532823b17ae104459e80e500122f4c1dc807500462fd2009c007069a2f52003c00917a600145ca83a307422bec1568bce800b001400c804c800b001c00c8bd5090a03240048bd307762cf41b5800517a2004c5e7804106320e841f18a650cee0e0c3298e3517ad004e043800586d600640098afb0002001436c8bce800b00245e9831b000e00645ea848501920eec1d083e314ca19dc002865b051d006600c8027071e2992013ca6501a2008c0668bcf00122f4c00383bb026a01d459e80c102520e9437a806a803303345e7800717ae299459e840309060114342801906d6009c22c401997ae01143428b3d000e03345e7803916fe2994201848300020064024845906de304c5e84049881610345ee8bd1078e33241b3832b182a172a022c00917a603345e7800714ca000432b816f06a6063c5e88027182500e6073812317c634e40ee4005800e103406b8417000a2f5a013c37f071e2f442068bd6804714fc29c80b0800f29945ec803900122f4c00383b917a20ec45ea83bd17b60dfc63e8bcf003210c40134019967a2f5c201800917a62d740728ce7010a2bea003c01914ca001c009806515f5001e53280bf000e2f6c01c8bd7003229941b58bd906de2f44032802715f6102c21880ef16b90066532800717b601245e6805d00ce01141068bc90a7e2cf45ec800717b600040248bcd00ba019c02282130032053c5bf812301ce054c5ae813300722f5c5ea8013090e061457d8083179e008c5e8406780722f5c5ec800917a62cf402b8bd100ce2f540098afb00462f3c20183a10111019e02b8bd100a62d745eb8b3d06ea0dfc5e784030f2d017606480c700cd01165ec800717b60f5c0248bcd026600e45eb800917a601d459e80010b8a198c2d485f100ba2bec03b8045016e048c0468b7f03c6053c05e822317920be411f40b7826600245e980750cc617c406c8cbf00cf2f2429e8bd480bb04cc59e8129002603640334007800e2f3c02e8afb019a004a02ec007179e000436c402386f6339a003c03917ae00245e98b3d0806299402e8007010a008a044c00917a60c6459e804119bd02161d2860e80bb00245e9807500922f34099821b14ca2cf402e806515f603041d2806b9cee344a02ec03917ae01245e68a6500ba03240608bd5168a2bea02ec00917a601d4099821b14ca0c6459e840300821704329833d074a008a024ca6517b201241e4800107220fc2024ca6500262bec01c8bd717aa121c0648bd900122f4c59e806500ba2f440358bcf07420124042406b871601aa042c3a11c6d01ae00980d080bb000403b85d517b605540048bd307a601ac05e85dd040e08845e28bc9027a19e405b868b179e14ac190837b162500e601c805d009b004c026406b8012000406181550bba1daa02ecbd9007200046ff4013967a04a4009404d8a922bea01cc39314c9002601c8afb00ba2e5459e812900260134004406586d6339a002c00516b90176532802300122cf453281fd0026049c0838b7e809b07f453240498ca619dc27a4009801200f657d80399aae2992004c009172a00e45ec824100122e5459e81290026036c2e680e88013299401e804906fe0022024c03d00862f3c1e68bd7167a2f5400983a7024e2dfc61d8b5d011203141da840f0201010e000806a807b2f4401e8bd7167a000403280491d12) (ReplayFast.packedGroup 6 0x13743d58cf10a2e1b243db821d0e9501d603a80730a01020e041808999e2004a041c71100261b243638c1f066600e431a80890efa020c72487728113004c2b387ab0d56158412b80890f9a023c3a5823d0ecd0226007807500e614042728728810f01d4037851b16a5020e0388073056501766788a871495013604f801381061c4402680130e05013637e86f9059a01c4037804d025617b43268d08809b1be40af87228027020c043873d009a1e2c3c480130eee0b2402e84e90f21017603a806f0a360cec0d0866f0755004e043808300ba1e243c5807500de004c09d87910e520cec248845b05e1021e043805d009a01c403986f9059a29cc2f385ef183e18cc1588089012e0264049877c813313a402640978ac60a82049c13b0e5215bc12b808f83aa023a044c77b03aa04ec394856f0112156c047cb3515aa11a416887050a1d022657680970a46119c6ce859d0edd021e041878f00ba021c00987a70f82146c3a482cd0ac601d403786b50cde0eac19d8870810f20e402680710eba318c3b884e3055e1ca202ec08300e201cc02e808701121e043c982b10c7217b453987c481130174043804d0106023c04984e900e201cc04c8089056214543be409980ea01cc3bb82ef0f21024e038807310720ac43c7408f80ba021c03a80730c6e18e435485ed14961404394804d0106137c3c88a730f81021e026807500e61d3c04386370d52292c280808f0e95021e041807100e61ce4158873c80bb017402680870e9e1ebc16687c50f7229cc2b285ef0b32146c27487cc810f021c3d3804d00ea01cc3a48871059a15946c08b3f0f82023e26f8728810f013403a808f012602243a3847509f6021a044c07500e60b3453985eb0bde1aa4044409381260132047c04d011e024e28b851509d21eaa047c3f9009a15e403a8073011e13fc2478e4e811f013403a806f0d661ac42f7867114e613b43a0873f07be0ea202ec04d010601d403780730f261e2428b878b0f1e095c02e878d0af20fe4276855f0f0e123c1ef8b1a80bb020c026805d09da1e1a026c75301061e543e58a730bd61aa42f782cd00ea01cc3d980930f9e01343e88517011101363d985e70c66023c3c285eb0cde187404187950ea60b3403a806f00e6004c24c87690a3e07cc6b9804c81271d4c04187950f9629cc3d985ed059a158c28d86da811f020c3ca807100e60ac2044c4ff0a861662043c4e30e51020e003872e81030204631888e810333c443480170da6193c36886950d92392404186af0102158459280890d2e147c3358625131a12640af82250602023c11a8987010e2632047c949129a021e226861881072c9412a8017031606440cb80870ace1624364869b16e6020c0428a1a8107005c0c580870ace1624364869b16e61b1c60f81e704aa1c842478adf010604445104087802e065c0c881e701022c9412a88fb142a0b341438517010d022600b80890ace020412a818b011e263c4c38adf091e1c844be408f811e2222044c08319e21b2c0408089102e023e67880990d9102262b0898f142a00d447d408399e21b240408561164a095400b8191032e020c47d8a15059a3a04043ca25010b07540e58b34810733c400b818b0d921a6c041860116e612c450d833b143d020e67886c7183e159c0888aad05a22db400b818b0e422842040ce49109901fe01c808300fe020416588d701f2234a041c05b1c920204165876d01020b2c254837d00b6095428e818d095a123c56f40818ace14741e8407f8a3a08aa03dc017031601ec28d807f01020b3c154408180fe01ec04088d7059633c40b986c88103005c0c5851b0aaa073c154407f80f6146c03f88ab0ace15540e783d080ff146c00b818b05520b34405407b8cc201ec456898b12e20704380885b00fe0f6c17e896305a233c468686c9022a17a43048a6a80ff192c3658db309ca263a03dc51f039901e65268a5506e6294a03bc4b5184501ae0348c8101523a7a033c19f14dd01963ea880b02be204a031c22f108d010601e80410dee13a427684e31076001441e827f10650106003803d807a20dc42080410da21a540318839061e11d44198dc509d60012031c83b007a20dc420883303ea20d201ec0410d9220cc01e883b108215843ec823d03ce2022020ccf1108100f64208cf10d921a6c38587d900b6095441980170a36185c0c5880916e62e2c0c88197107e052441e4027804e145428b877f03ce219a013c02716ce1a6c5b9818b002d009e5b38027007a20542b0869706661c1a01ec1e719e21b1c60f8b670ac21a5c35587e51c8e0b3441d884b04ae003c5d184e51111009e28c8561004e0b1c34b40278ac21c743ec80270ac214640f1869702961c1a013c5610e3a1f5c2788cf10d9e1a9402d80ed0ac21c74007804304c21f9c27087e4800b00f4430800f1086001440f87dd00f60c7a002c043001e210c01e886100c6217c002885b09321c640f3809f044a01ec372880d05be159c013403d80820016032800510c201ac03b8491007a019c0ca403f8922065201ec18b000a218417b84a90ac6018c42f8043007a08b440f803f1062092c033c51b10a500162548cf1000a1b1c369818b183e193c0218b490b0a018c38b871310620b142238d0719da36441198239078604d42e386b70a5612e4277400599e21b1c60f86c90c6a))) (q (ReplayFast.packedGroup 6 0x193c01983ad002e22746b48012806715b42c486d30c9e1b1c31486cf0d4a0b5c69d85271a9a1ef447c82cd14c20bec0ac800b0ba6252c0d38c6504ea153412983dd098500c60638135003500be007800d01d9008e10680cb0045004e0d38012805b115475740118b0e1b4c32786d10d2a03b4278802d0d9a255c4ad889f009a01740d28010805b0b5c0d386af131a03ac457401188ae057c3af863f091a3424688852101961d84010400b8022002a015c011145900a60088bb4804700442de40218022171a00dc0110c4100360028c77053e2764010800d0036106402380f3079e003c0c3866902d6008c01484dd1972019c5188aa115660a4c51d40298042006c0068c770832011c14f800f02d6008c0c4858d0d921a6c07983cf0a7e376c334818b04aa1c6c277801516e607e40cb8bc704020a440a48e6d162238a407a40238036003452a8ba5174e02741b68baa804331dc14f84628037095400d826d0afe095403b401b949e006a00cc189002b019403f871a801b0084011800d064233cc12a800f00520054055832504d900560068321001e095467980150046008400c802d00dd0066014832119e609540078757009e0062014c321002a33cc12a800f005600a405d81df01160a6a015c015064233cc12a800f005600b605d81df06be3a2a015c3211bf20d8c24b80e0804300341908cf304aa0084703802b085a382a010c00d0042131c6f54021801a008c08483e5064233cc12a800f015e0082011c00d04aa008c0bf826c804700bc1908cf304aa008c015842d0abd00ae01480b90219008e015801f064233cc12a802d06c606c414b829b004611f2016c02f0056007c00a832119e6095400781df05360a5401b829f007e027c1a440238056007c1908cf304aa0d8c1b081b1052e0d2414f803f065e027a00ac0150046129c01881d702c9008e1908cf3001e00b400e8cda802b0c84679800f002a00cc011802c80670c846798255007600cc56f8364807700bc00f8ce90946126c0bf822d09dd00ce00f84dd15ed00c600f832114920d8a00ac32118c633a46798255001e09ac6c28dfd0092038400a402d99d20954010c325003308b46c2400d84aa0034019802d00620084194832b065a006404d8401094215ec1b380bb015202e401d8aab0582076c0bc84ee80770034196802104aa00b40198329080200c419584a106ce02e405480bb00760b040f0403b80220034018832d0042095401680330032100419584a106ce02e408680bb036a02a403483af1666313c04d857b001e09c427784b70332118416f816d024209340468091009628ec52281371456084474e4019801a0cb41958021006200b40198255001e006420084a106ce38840ef401984aa0a1404d400d8032095400680a90075003600c8c77001a003c055829f04aa0164173845f06be38ac27784b31691016600c800f001a077c12a803b80760d8200ccc7700da2bcc006828305020a7c12a800f04e2016405280b9028e0ba403483610dbe024420583fd13b202ac031804b1786012400c405998ee00341418cf304aa01640388cc5087501c61fc805880c700441058a4500f2325c5df8aaf076e2aca02ccc7700da003c14f861106c20d9453880a909ba178416f816d00f200fc148871b0a8e018a006ccf304aa00341b083650172134c2638058801b33cc12a8073084e107414d807106c602ec006407380da31dc14f800f00e601bc057835f09de037430180790b7e027c0c4407380d202a4037c06f06c501c612a84271c56135c738406f84aa313421684d31ce101b60378cf304aa0254579806d189901be269809480130bb46f6800880db15641fc825e807f01bc0368041007e214416a821700e2193c43680971bfa2232037c03f10a2010c036804110321054327821710da147c43c85650b3100fe01f83d5111d00fe199888d10da01b40208043007e390c41681d30c561a6c0968878807f01b4020803f05921faa01fc333111a21b428d818b007d01b6436887900e62234037881900da0f543f5888f059e02d2036c06f103201cc446886d04ae010c428806d0596025a037cb4904ae1cc40c8819700de0214448406f831601d44368073111a146c43c825716f21a6460f8645174601ba03ac87910da01cc446833b0a36003c4288b490316311c16687ea80e7095c5a5888710da21e440c87eb059e043c275886080e31fac4288189059a0bf2037c4e5111d01b60c6851d059608d4327861f082a0bec0f88ba10081017623b8527146901360ad84790915004e1518000802300443648088802302240088013011e18d402e808300da01c40398191032e0ac43bd81d504ae08a2009c013009a1d8c0c5861b010601bc03982cb03de08d43ad40138f56186c041806f0ec61e0c3ad40118d8e307c00980830ac201d40088087013e1d9c1658e92810f186c0c580870bd2020c39a8a730ec90046008808f802e004a008c635011e017404182f7002601b4038807303ce065c008865f0562148c3be82650145023e038863500ba020c009806d00e6079c12a8191032e0ac4042877c810f020c037807305963a1a03ac0130cda021c28d828701060b343a2405d80ea01743d780890d9219b404387b880bb01d402e801280eb004c041807519e21b242f487c514e61d3a03ac0130d5a004c04180750e52) (q (ReplayFast.packedGroup 6 0x2092001ca9b089603d2000c0190002062c01a800301fe09b2000c005003200bc25c8d69000200d400680030046003c34880211b76017c0268026800b00bc00c800d000200d401084b914c6002c52f81b7000e001400f8af714b9002e52c84bd14bd002600480190042008c0218271009e012c0228041006e0c1428d80468013002402180df034e08d4325860b0385002600482c50032008c02040098042148c292800b0086006401180410032008c00181a7006a0b5c25c800904a20a2411881ff0c5611cc31a8e63038e00444c881771b361432008c2710032003c0068035040215041a18011004d002e021800b034e0b5c00d82750066158c248801504a6069c16b85270a5215bc205803109861a9c32782fb00560bf2018c0fd000200d41a7868e8037069c00080350ade18bc2d686a50de23a9c6be834f08e600cc1fc8436802b15bc360862b18c9002e2488001006a0b5c29385290ade0fcc2a7801b034e31940ff821f0c5e18b423981350d4a192c75382fb069e015c18e8413001610dc32d80150005006e2a782d70ade006c13c862f00621a9402a803a803700641f98001006a014c07e801b08e610ec001401b883634f4098801a806316b431686f10c96168417e803105f5001e0c18006800300040034059805e003a026c04d006e016200bc0170c8d016600b89a080a3005c4d1404f802e0182026c01703d500062c880008097005c4234049802e0bb2023c0171089011600b884a807f005c426403d802e2072014c029117500e600b802f00c100d60008593000d000e00180068067001c00c8002805300a40108872805f318c000402d800213a44a3402990e2000400b884702be158c1668c6309da008c0f583c505fa146c325862d104600042718a0b126e074c4ed40078002318c00084ed001e001c0068a80801f003c01182ec800f0004003800118c60184012c0250001009e5468a8f000a2a52012c4ed004500762718000801b1c940008ce7001a003c01182ed0006011c640806919ca31bc2bc801d014e0294090826d0aba081472f806115b22bd43ea40238002008c2c98e208047095c007800d02a2000412b8e210006164402284e307f22f92010c4e9000100662768000802f001c000401586d60d42002c36f0009004e22880048023034c6094009858a045a000c03f00120044010801700220644004825500fa00640008b2501090006009801103ce005c0c8800904aa01f467886d10d2a000400c871b095e00942458473015a0c9c00a858105320424085401580262d0c43e401199e21b4c32780430026004400a802300f606f44bd88ed0d0627ba008c009053a31dc004c0150026002401380190dfe00a412b807d00220212014c0290086004c41d80131cca209a014c01300662222013c1bf002633c436488150026158473e87e48047004c0e64019802a004c013888a802b13ac000401380b633c43638c1f0d921a6c36580150ac2392420c818b16e6006442380130a36169c5c682cd005223da009c01910e2392400c884711d20b342b38cf10da6193c25483db07a2004c4ed401980020dac20c80150322065c12a8cf10d921a6c0c58b73005a008c0178019006a1d0c0428038806b00041b58cf10d9212a410e80130069006647887ad003100e63ef80358da6193c00c83db0ef100be724841919e21b2434d818b005a2112011c41919e21b2434d818b005a219200cc2cd0da6193c368869508a6057c6d7813905fa0c041da81410045005601c8035095201fc03d895f095201fc0178585002a228c00c8446802b005467886d30c9e01fc1ed880a802b00d401784a900fe25bc41c8015088d00d6254805b002600bc143403389ca0002017c585005e00f43878692805f16146c2805b0b2e062c0008b75006500b628d825a804b00944f940118322246a000c00d006a012c017804903ce003c254800509ba06e42b38cf1005a0004369864f009e013406f8010809f01240f3800f0d9a00d401784dd19e21b4c327804b03720004002802d0ace12a4143804d0022147c0274035801e159c002804903ce211c22a804b005e13740dc8051000200d45858924806b115467886d10d2a1b1c31486cf0d4a1b2433e86cb0ac20cd4202854b0a9e017401a890112e601644b7405d99e21b4434a86c70c521b3c352889711b6235c02cc1a7098214140fb4051935225443668050809f255445c86831371013602481e7001e001432a802d175a013428f88fd12120eb4449404d9226226c1d6893a809716140e8404980b6012200dc0c70035012600780098012209a01dc0570985000e0068002806f0ce400240218dfe0082019c4e5010100a62b381111bce2d22010c29d001a03dc11382d105ca34ec1f68e4a8027005c0df819719d209540098aad166a0b4469d8523023e028a009ccf10d921a6c00b818b16e6146c435400984e203b401080170026016c4f7807b155a07546f680090c450086138805b00261afc4ea825104e203b42b6892b134239944fa8b01038e168c2c4401380260b5c138805b01da15b42c48d3b1a9a1b2436386d30a4618a4327802105f6185435f82cd1c5e23ea010c6350042227411a88ad11f62c040e3813b18362322010c20f07860b5c2788a61026a031c29586b70d160084014805504e9004e138805b097215b42c285890da6) (ReplayFast.packedGroup 3 0x32000c011802f004200740028043008a00fc020800100790016011803880070074001400180020012001c023005e000c0048021000e00b448a81ab126e12442ba80010956333c00b4007805e001c01440098006008c017804f00420d0c02c800d0086002401b8a8c8013001c0178826800721d4017802300a215940108889105221a400185730a36010416286e6800f00040d382d71b3a07ec376854d0405001624881808007000400e8025110601240288019001a00d443a80131529000600c85230972002401780010042208c01a806b104e003c01b80030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23067 : (runProg 6 (evenMask 217) (s23067,get4 s23067 0) p23067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h4 h12 h28 h63 h64 h74 h76 h84 h90 h94 h109 h110 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5674,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7748 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3500⟩,⟨⟨Z267,(R (R (R Z4883 u12 12) u76 76) u112 112),Z267,Z267⟩,⟨Z1372,(R (R Z6839 u4 4) u28 28),Z1372,Z1372⟩,Z2459,Z3716⟩,⟨⟨(R Z515 u12 12),(R Z5060 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6973,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2745 u61 61),(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5266 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1852 116),Z7326,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z3060 121),Z4407⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),Z5807,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2220,Z3545⟩,⟨⟨(R u71 Z318 71),(R Z4923 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1433 90),(R Z6865 u4 4),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u121 Z2547 121),Z3783⟩,⟨⟨(R Z646 u78 78),(R (R Z5108 u84 84) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1689 65),(R Z7059 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2795 u56 56),(R (R (R Z4022 u12 12) u76 76) u112 112)⟩,⟨⟨Z917,Z5425,Z917,Z917⟩,⟨Z1925,Z7455,Z1925,Z1925⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4494⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4824 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1207 u56 56),(R Z6758 u4 4),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2241,Z3610⟩,⟨⟨(R u7 Z336 7),(R Z4967 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6890 u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2635 u52 52),Z3835⟩,⟨⟨(R u7 Z725 7),(R (R Z5144 u84 84) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z7103 u74 74),Z1754,Z1754⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5468 u106 106),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z7533,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4847 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z6800 u4 4),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2293 u76 76) u112 112),Z3651⟩,⟨⟨Z386,(R (R Z4995 u78 78) u112 112),Z386,Z386⟩,⟨Z1581,Z6927,Z1581,Z1581⟩,(R u116 Z2695 116),Z3877⟩,⟨⟨(R Z779 u12 12),(R Z5225 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1813,Z7224,Z1813,Z1813⟩,(R u62 (R u57 Z2966 57) 62),Z4193⟩,⟨⟨Z1075,(R Z5538 u102 102),Z1075,Z1075⟩,⟨Z2048,Z7634,Z2048,Z2048⟩,Z3446,(R (R (R (R Z4741 u12 12) u76 76) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4770 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1132 7),(R (R Z5711 u102 102) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),Z7771,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3506⟩,⟨⟨Z271,(R (R Z4889 u12 12) u76 76),Z271,Z271⟩,⟨Z1377,(R (R Z6843 u4 4) u28 28),Z1377,Z1377⟩,(R (R Z2475 u46 46) u64 64),Z3754⟩,⟨⟨Z535,(R (R Z5066 u84 84) u112 112),Z535,Z535⟩,⟨Z1649,Z6986,Z1649,Z1649⟩,Z2764,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5283,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,Z7364,Z1859,Z1859⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4808 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),(R (R Z6713 u4 4) u74 74),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2225,Z3572⟩,⟨⟨(R u71 Z322 71),(R (R Z4927 u78 78) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z6870 u4 4),Z1461,Z1461⟩,Z2560,Z3801⟩,⟨⟨Z663,(R (R Z5120 u84 84) u112 112),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z7063 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2843 63),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5432 u102 102),Z938,Z938⟩,⟨(R Z1948 u46 46),Z7474,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3326,(R (R Z4528 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4831 u12 12) u76 76) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1223 120),(R Z6772 u4 4),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2245,Z3615⟩,⟨⟨(R u7 Z343 7),(R Z4973 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1510 62),(R Z6894 u74 74),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u116 Z2643 116),Z3859⟩,⟨⟨(R u71 Z740 71),(R Z5160 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1762 u106 106),(R Z7139 u74 74),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2941 57),(R (R Z4095 u78 78) u112 112)⟩,⟨⟨Z1032,Z5494,Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z7578 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3412,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4854 u12 12) u76 76) u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6811 u4 4),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u110 (R u109 Z2330 109) 110),Z3670⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,Z6938,Z1591,Z1591⟩,(R u120 (R u116 Z2703 116) 120),Z3881⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5235,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1817,(R Z7253 u28 28),Z1817,Z1817⟩,(R u57 Z3020 57),Z4247⟩,⟨⟨Z1079,(R Z5566 u112 112),Z1079,Z1079⟩,⟨(R Z2055 u56 56),Z7654,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3452,(R (R (R Z4747 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4774 u12 12) u76 76) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R (R Z5733 u102 102) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z7778,Z2198,Z2198⟩,Z3519⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4899 u12 12) u76 76),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1386,(R Z6850 u4 4),Z1386,Z1386⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R Z544 u76 76),(R Z5089 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7003,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u90 Z895 90),Z5299,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1863 116),Z7387,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z3106 116),Z4447⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4814 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z6727 u4 4),Z1182,Z1182⟩,Z2233,Z3579⟩,⟨⟨(R u71 Z327 71),(R Z4935 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1471 u61 61),(R Z6878 u4 4),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2586 u52 52),Z3808⟩,⟨⟨(R u7 Z710 7),(R (R Z5131 u84 84) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z7074 u74 74),Z1712,Z1712⟩,(R u120 Z2855 120),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z958,Z5438,Z958,Z958⟩,⟨(R u7 Z1981 7),Z7495,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372,(R Z4540 u102 102)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4836 u12 12) u76 76),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u57 Z1248 57),(R Z6787 u4 4),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2253,Z3620⟩,⟨⟨(R u71 Z363 71),(R (R Z4980 u78 78) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z6898 u74 74),Z1553,Z1553⟩,(R u116 Z2647 116),Z3863⟩,⟨⟨(R u71 Z748 71),Z5209,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,Z7179,Z1787,Z1787⟩,(R (R u57 Z2948 57) u61 61),(R Z4108 u78 78)⟩,⟨⟨Z1049,Z5512,Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z7590 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424,Z4715⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4861 u12 12) u76 76) u106 106) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z6822 u4 4),Z1341,Z1341⟩,(R (R u109 Z2347 109) u125 125),Z3677⟩,⟨⟨(R u65 Z428 65),(R (R Z5008 u78 78) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u127 127),Z6942,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2719,Z3886⟩,⟨⟨Z811,Z5241,Z811,Z811⟩,⟨Z1823,Z7299,Z1823,Z1823⟩,(R u63 (R u57 Z3030 57) 63),(R Z4343 u112 112)⟩,⟨⟨Z1098,(R Z5603 u102 102),Z1098,Z1098⟩,⟨(R (R Z2078 u102 102) u112 112),Z7673,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3469,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4782 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),(R Z5741 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2210,Z3525⟩,⟨⟨(R u7 Z305 7),(R (R Z4909 u78 78) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1392,(R Z6858 u4 4),Z1392,Z1392⟩,(R u121 Z2538 121),Z3775⟩,⟨⟨(R Z621 u45 45),(R Z5096 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1666 1),Z7022,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2781 62),(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u90 Z908 90),Z5419,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1895 u45 45),Z7428,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1199,(R (R Z6743 u4 4) u74 74),Z1199,Z1199⟩,Z2237,Z3595⟩,⟨⟨(R u71 Z331 71),(R (R Z4955 u78 78) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1487,(R Z6886 u74 74),Z1487,Z1487⟩,Z2613,Z3824⟩,⟨⟨(R u7 Z719 7),(R (R Z5139 u84 84) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z7078 u74 74),Z1726,Z1726⟩,(R u120 (R u116 Z2910 116) 120),(R Z4067 u78 78)⟩,⟨⟨(R Z968 u84 84),(R (R Z5457 u102 102) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z7511,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378,(R Z4575 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6793 u4 4),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2264 u12 12),Z3644⟩,⟨⟨(R u71 Z367 71),(R Z4985 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1566 63),Z6923,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2656,Z3873⟩,⟨⟨Z761,Z5216,Z761,Z761⟩,⟨Z1796,Z7203,Z1796,Z1796⟩,(R u121 Z2961 121),(R Z4143 u84 84)⟩,⟨⟨Z1070,Z5519,Z1070,Z1070⟩,⟨Z2030,(R Z7594 u28 28),Z2030,Z2030⟩,Z3430,(R (R (R Z4737 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),(R Z6832 u4 4),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2411 63),Z3694⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5036 u78 78) u112 112),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1614,Z6955,Z1614,Z1614⟩,Z2735,(R (R (R Z3975 u12 12) u76 76) u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5261 u102 102) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1847 116),Z7303,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z3047 121),(R Z4377 u102 102)⟩,⟨⟨Z1105,(R Z5654 u102 102),Z1105,Z1105⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7699,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3475,(R (R (R (R Z4758 u12 12) u76 76) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5687 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2151,(R Z7754 u28 28),Z2151,Z2151⟩,Z3501⟩,⟨⟨Z268,(R (R (R Z4884 u12 12) u76 76) u112 112),Z268,Z268⟩,⟨Z1373,(R (R Z6840 u4 4) u28 28),Z1373,Z1373⟩,Z2461,Z3722⟩,⟨⟨(R Z517 u12 12),(R Z5061 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1637,Z6976,Z1637,Z1637⟩,Z2757,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5271 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z7337,Z1853,Z1853⟩,(R Z3069 u127 127),Z4408⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4803 u12 12) u76 76) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1165 71),Z5812,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2222,Z3546⟩,⟨⟨(R u71 Z319 71),(R Z4924 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6866 u4 4),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2548 121),Z3787⟩,⟨⟨Z653,(R Z5109 u84 84),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z7060 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,(R (R (R Z4023 u12 12) u76 76) u112 112)⟩,⟨⟨Z919,Z5426,Z919,Z919⟩,⟨Z1928,Z7462,Z1928,Z1928⟩,Z3319,(R (R Z4525 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4826 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,(R Z6759 u4 4),Z1210,Z1210⟩,Z2242,Z3611⟩,⟨⟨(R u7 Z337 7),(R (R Z4968 u78 78) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6891 u28 28) u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2637 u52 52),Z3840⟩,⟨⟨(R u71 Z733 71),(R (R Z5148 u84 84) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7112 u74 74),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u57 Z2935 57),(R (R Z4080 u78 78) u102 102)⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z5476,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z7552,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R (R Z4849 u12 12) u76 76) u102 102) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1279 121),(R Z6802 u4 4),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3661⟩,⟨⟨Z387,(R Z4996 u78 78),Z387,Z387⟩,⟨Z1582,Z6928,Z1582,Z1582⟩,(R u120 (R u116 Z2697 116) 120),Z3878⟩,⟨⟨(R Z780 u12 12),Z5229,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1814,Z7232,Z1814,Z1814⟩,(R u62 (R u57 Z2970 57) 62),(R Z4211 u102 102)⟩,⟨⟨Z1076,(R Z5545 u106 106),Z1076,Z1076⟩,⟨Z2052,Z7637,Z2052,Z2052⟩,Z3447,(R (R (R (R Z4744 u12 12) u76 76) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4771 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1135 7),(R (R Z5712 u102 102) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z7772,Z2189,Z2189⟩,Z3510⟩,⟨⟨Z272,(R (R Z4890 u12 12) u76 76),Z272,Z272⟩,⟨Z1379,(R (R Z6844 u4 4) u28 28),Z1379,Z1379⟩,(R (R Z2477 u46 46) u64 64),Z3756⟩,⟨⟨(R Z540 u76 76),(R Z5067 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1653 u94 94),Z6988,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5292 u112 112),Z864,Z864⟩,⟨(R u116 Z1860 116),Z7377,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3094 u28 28) u64 64),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4809 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z6716 u4 4),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2226,Z3574⟩,⟨⟨(R u71 Z324 71),(R (R Z4930 u78 78) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1464,(R Z6871 u4 4),Z1464,Z1464⟩,(R Z2581 u52 52),Z3803⟩,⟨⟨(R Z676 u46 46),(R Z5121 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1700 65),(R Z7064 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2848 u56 56),(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5433 u106 106),Z940,Z940⟩,⟨(R Z1949 u46 46),Z7479,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3337,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4832 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1228 120),(R Z6773 u4 4),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2247,Z3616⟩,⟨⟨(R u7 Z344 7),(R Z4974 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1515 62),(R Z6895 u74 74),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u116 Z2644 116),Z3860⟩,⟨⟨(R u71 Z742 71),(R (R Z5172 u84 84) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7146 u74 74),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z2945 57),(R Z4099 u78 78)⟩,⟨⟨Z1044,Z5509,Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z7582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4855 u12 12) u76 76) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z6812 u4 4),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R u109 Z2332 109),Z3671⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5005 u78 78) u102 102) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1600,Z6939,Z1600,Z1600⟩,(R u120 (R u116 Z2704 116) 120),Z3882⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z5236 u102 102),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1818,Z7259,Z1818,Z1818⟩,(R u57 Z3021 57),Z4316⟩,⟨⟨Z1082,(R Z5588 u106 106),Z1082,Z1082⟩,⟨(R Z2056 u56 56),Z7659,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3455,(R (R (R Z4749 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),(R (R Z5734 u102 102) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z7782,Z2200,Z2200⟩,Z3521⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4904 u78 78) u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1388,(R Z6851 u4 4),Z1388,Z1388⟩,(R u57 Z2512 57),Z3760⟩,⟨⟨Z545,(R (R Z5091 u84 84) u102 102),Z545,Z545⟩,⟨(R (R Z1658 u94 94) u128 128),Z7010,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2771 u125 125),(R (R Z4001 u12 12) u76 76)⟩,⟨⟨Z897,Z5301,Z897,Z897⟩,⟨(R u116 Z1864 116),Z7399,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 Z3117 116),Z4455⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4815 u12 12) u76 76) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1187,(R (R Z6740 u4 4) u74 74),Z1187,Z1187⟩,Z2234,Z3589⟩,⟨⟨(R u71 Z328 71),(R Z4952 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1473 u61 61),(R Z6880 u4 4),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u116 Z2590 116),Z3809⟩,⟨⟨(R u7 Z713 7),(R Z5132 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1717,(R Z7075 u74 74),Z1717,Z1717⟩,(R u120 Z2857 120),(R (R Z4052 u78 78) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5441,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z7503,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4838 u12 12) u76 76) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1251 57),(R Z6788 u4 4),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2254,Z3635⟩,⟨⟨(R u71 Z364 71),(R (R Z4981 u78 78) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R Z6900 u74 74),Z1554,Z1554⟩,(R u116 Z2649 116),Z3864⟩,⟨⟨(R u71 Z749 71),Z5210,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z7182,Z1788,Z1788⟩,(R u121 Z2955 121),(R Z4115 u78 78)⟩,⟨⟨Z1053,(R Z5514 u112 112),Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R Z7591 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425,(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4862 u12 12) u76 76) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z6823 u4 4),Z1358,Z1358⟩,Z2401,Z3689⟩,⟨⟨(R u65 Z430 65),(R (R Z5015 u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u127 127),Z6947,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2723,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5242,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z7300,Z1829,Z1829⟩,(R u63 (R u57 Z3031 57) 63),Z4347⟩,⟨⟨Z1101,(R Z5632 u112 112),Z1101,Z1101⟩,⟨Z2083,Z7675,Z2083,Z2083⟩,Z3470,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4799 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1149 7),(R Z5743 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2212,Z3528⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4910 u78 78) u84 84) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1393,(R Z6859 u4 4),Z1393,Z1393⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨(R Z623 u45 45),(R Z5102 u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u1 Z1672 1),Z7026,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2789 62),(R (R (R Z4006 u12 12) u76 76) u102 102)⟩,⟨⟨Z909,(R Z5420 u102 102),Z909,Z909⟩,⟨(R Z1897 u45 45),Z7438,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u63 Z3231 63),Z4478⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4820 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,(R (R Z6744 u4 4) u74 74),Z1203,Z1203⟩,Z2238,Z3596⟩,⟨⟨(R u71 Z332 71),(R (R Z4956 u78 78) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1490,(R Z6887 u74 74),Z1490,Z1490⟩,Z2629,Z3825⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5141 u84 84) u102 102) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z7089 u74 74),Z1729,Z1729⟩,(R u120 (R u116 Z2911 116) 120),(R Z4068 u78 78)⟩,⟨⟨Z969,(R Z5458 u102 102),Z969,Z969⟩,⟨(R u7 Z1992 7),Z7513,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380,(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4843 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6794 u4 4),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2276,Z3645⟩,⟨⟨(R u71 Z368 71),(R Z4986 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1571 63),Z6924,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2665,Z3874⟩,⟨⟨Z762,Z5217,Z762,Z762⟩,⟨Z1799,Z7209,Z1799,Z1799⟩,(R u121 Z2962 121),(R (R Z4147 u84 84) u102 102)⟩,⟨⟨Z1072,(R (R Z5532 u102 102) u106 106),Z1072,Z1072⟩,⟨Z2032,(R Z7596 u28 28),Z2032,Z2032⟩,Z3441,(R (R (R Z4738 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1366 u28 28),(R Z6833 u4 4),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2423 u45 45),Z3696⟩,⟨⟨(R Z462 u12 12),(R Z5042 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6961 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2740 u61 61),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5262 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z7308,Z1848,Z1848⟩,(R u121 Z3048 121),(R Z4379 u102 102)⟩,⟨⟨Z1108,(R (R Z5656 u102 102) u112 112),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z7735 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3489,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5694,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2157 u46 46),Z7769,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3503⟩,⟨⟨Z269,(R (R (R Z4885 u12 12) u76 76) u112 112),Z269,Z269⟩,⟨Z1374,(R (R Z6841 u4 4) u28 28),Z1374,Z1374⟩,Z2463,Z3725⟩,⟨⟨(R Z518 u12 12),(R (R Z5062 u84 84) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1638,Z6978,Z1638,Z1638⟩,Z2758,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5272 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1854 116),Z7347,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3071,Z4415⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1167 71),Z5853,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2223,Z3547⟩,⟨⟨(R u71 Z320 71),(R Z4925 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,(R Z6868 u4 4),Z1447,Z1447⟩,(R u121 Z2550 121),Z3789⟩,⟨⟨Z654,(R (R Z5116 u84 84) u102 102),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z7061 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2836 63),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z924,Z5429,Z924,Z924⟩,⟨Z1931,Z7464,Z1931,Z1931⟩,Z3321,(R (R Z4526 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4827 u12 12) u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1212 120),(R Z6760 u4 4),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2243,Z3613⟩,⟨⟨(R u7 Z338 7),(R (R Z4969 u78 78) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1504 62),(R Z6892 u74 74),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u116 Z2640 116),Z3854⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7122 u74 74),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u57 Z2939 57),(R (R Z4083 u78 78) u106 106)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5479,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z7568 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3388,(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z4852 u12 12) u76 76) u102 102) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1280 121),(R (R Z6808 u4 4) u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u110 (R u109 Z2325 109) 110),Z3663⟩,⟨⟨(R u1 Z389 1),(R Z4997 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1585,Z6934,Z1585,Z1585⟩,(R u120 (R u116 Z2698 116) 120),Z3879⟩,⟨⟨(R Z783 u12 12),Z5230,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1815,Z7242,Z1815,Z1815⟩,(R u62 (R u57 Z2971 57) 62),(R Z4227 u112 112)⟩,⟨⟨Z1077,(R Z5546 u106 106),Z1077,Z1077⟩,⟨(R Z2053 u56 56),Z7639,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3449,(R (R (R Z4745 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4772 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1137 7),(R Z5721 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z7776,Z2194,Z2194⟩,Z3512⟩,⟨⟨(R Z294 u78 78),(R (R Z4892 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1384,(R Z6848 u4 4),Z1384,Z1384⟩,(R (R Z2480 u46 46) u64 64),Z3757⟩,⟨⟨(R Z541 u76 76),(R Z5071 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6993 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z3997 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5293 u112 112),Z877,Z877⟩,⟨(R u116 Z1861 116),Z7383,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4435⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4811 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),(R Z6724 u4 4),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2230,Z3575⟩,⟨⟨(R u71 Z325 71),(R Z4931 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1469 u61 61),(R Z6873 u4 4),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R Z2582 u52 52),Z3805⟩,⟨⟨Z705,(R (R Z5127 u84 84) u102 102),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z7070 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 Z2852 120),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z942,(R Z5436 u112 112),Z942,Z942⟩,⟨(R Z1950 u46 46),Z7489,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3339,(R Z4537 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4833 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1229 u84 84),(R Z6785 u4 4),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2248,Z3618⟩,⟨⟨(R u71 Z361 71),(R Z4977 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1516 62),(R Z6896 u74 74),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u116 Z2645 116),Z3861⟩,⟨⟨(R u71 Z745 71),(R (R Z5173 u84 84) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z7158 u74 74),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u57 Z2946 57),(R Z4100 u78 78)⟩,⟨⟨Z1046,(R Z5510 u102 102),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z7588 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3415,Z4679⟩⟩,⟨⟨⟨Z194,(R (R (R Z4857 u12 12) u76 76) u102 102),Z194,Z194⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6813 u4 4),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R u109 Z2334 109),Z3672⟩,⟨⟨(R u65 Z424 65),(R (R Z5006 u78 78) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1601 u127 127),Z6940,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u120 (R u116 Z2709 116) 120),Z3883⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5237 u106 106),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1819,Z7295,Z1819,Z1819⟩,(R u57 Z3022 57),Z4322⟩,⟨⟨Z1088,(R (R Z5601 u102 102) u112 112),Z1088,Z1088⟩,⟨(R u120 Z2062 120),Z7661,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3456,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4778 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R Z5738 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2202,Z7787,Z2202,Z2202⟩,Z3522⟩,⟨⟨(R u7 Z302 7),(R (R Z4907 u78 78) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,(R Z6852 u4 4),Z1390,Z1390⟩,(R u57 Z2518 57),Z3762⟩,⟨⟨Z599,(R (R Z5092 u84 84) u106 106),Z599,Z599⟩,⟨Z1659,Z7016,Z1659,Z1659⟩,(R u62 Z2777 62),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u90 Z899 90),Z5303,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1893 u45 45),(R Z7413 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R Z3120 u122 122) u128 128),Z4463⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R (R Z6741 u4 4) u74 74),Z1193,Z1193⟩,Z2235,Z3591⟩,⟨⟨(R u71 Z329 71),(R Z4953 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1484,(R Z6884 u74 74),Z1484,Z1484⟩,(R u116 Z2602 116),Z3817⟩,⟨⟨(R u7 Z714 7),(R Z5136 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z7076 u74 74),Z1723,Z1723⟩,(R u120 Z2858 120),(R Z4055 u78 78)⟩,⟨⟨(R Z966 u84 84),(R Z5443 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z7506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375,(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4839 u12 12) u76 76) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6789 u4 4),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2256,Z3641⟩,⟨⟨(R u71 Z365 71),(R Z4982 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 Z1557 63),Z6911,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2651,Z3866⟩,⟨⟨(R u71 Z751 71),(R Z5211 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z7193,Z1790,Z1790⟩,(R u121 Z2956 121),(R Z4132 u84 84)⟩,⟨⟨Z1058,Z5515,Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R Z7592 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427,(R (R (R Z4734 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),(R Z6825 u4 4),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u63 Z2407 63),Z3690⟩,⟨⟨(R u65 Z431 65),(R (R Z5016 u78 78) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1605 u127 127),Z6950,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2729,(R (R (R Z3973 u12 12) u76 76) u78 78)⟩,⟨⟨(R u1 Z817 1),Z5253,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z7301,Z1845,Z1845⟩,(R u57 Z3033 57),Z4356⟩,⟨⟨Z1102,Z5638,Z1102,Z1102⟩,⟨(R u57 Z2086 57),Z7677,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3471,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4800 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R Z5777 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2217,Z3531⟩,⟨⟨(R u7 Z309 7),(R (R Z4915 u78 78) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 Z1421 90),(R Z6863 u4 4),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R Z625 u45 45),(R (R Z5104 u84 84) u102 102),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1674 1),(R Z7047 u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z2790 62),(R (R (R Z4010 u12 12) u76 76) u106 106)⟩,⟨⟨(R u90 Z910 90),(R Z5421 u106 106),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u109 Z1914 109),(R Z7447 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4485 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4821 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u56 56),(R Z6756 u4 4),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2239,Z3608⟩,⟨⟨(R u71 Z333 71),(R Z4960 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6888 u74 74),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2632,Z3830⟩,⟨⟨(R u7 Z722 7),(R (R Z5142 u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R Z7097 u28 28) u74 74),Z1734,Z1734⟩,(R u120 Z2914 120),(R Z4071 u78 78)⟩,⟨⟨Z971,(R Z5459 u102 102),Z971,Z971⟩,⟨(R u7 Z1993 7),Z7518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382,(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4844 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1274 121),(R Z6798 u4 4),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3647⟩,⟨⟨(R u71 Z369 71),(R (R Z4991 u78 78) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1572 63),Z6925,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u120 (R u116 Z2693 116) 120),Z3875⟩,⟨⟨Z772,Z5222,Z772,Z772⟩,⟨Z1805,(R Z7217 u28 28),Z1805,Z1805⟩,(R u121 Z2963 121),(R (R Z4163 u84 84) u112 112)⟩,⟨⟨Z1073,(R (R Z5535 u102 102) u112 112),Z1073,Z1073⟩,⟨Z2035,Z7599,Z2035,Z2035⟩,Z3443,(R (R (R Z4739 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4870 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1369,(R Z6834 u4 4),Z1369,Z1369⟩,(R u109 Z2440 109),Z3708⟩,⟨⟨Z493,(R Z5058 u84 84),Z493,Z493⟩,⟨(R (R Z1629 u28 28) u64 64),Z6965,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2741 u61 61),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5263 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1850 116),Z7314,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z3058 121),Z4399⟩,⟨⟨Z1114,(R Z5658 u102 102),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z7737 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3491,(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4769 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z5696,Z1129,Z1129⟩,⟨(R Z2159 u46 46),Z7770,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3505⟩,⟨⟨Z270,(R (R (R Z4887 u12 12) u76 76) u112 112),Z270,Z270⟩,⟨Z1375,(R (R Z6842 u4 4) u28 28),Z1375,Z1375⟩,Z2472,Z3750⟩,⟨⟨Z519,(R Z5064 u84 84),Z519,Z519⟩,⟨Z1640,Z6983,Z1640,Z1640⟩,Z2761,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5280,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R Z7356 u28 28),Z1857,Z1857⟩,(R (R Z3092 u52 52) u64 64),Z4423⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4807 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),(R Z6029 u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2224,Z3550⟩,⟨⟨(R u71 Z321 71),(R (R Z4926 u78 78) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1455,(R Z6869 u4 4),Z1455,Z1455⟩,(R u121 Z2551 121),Z3792⟩,⟨⟨Z657,(R (R Z5117 u84 84) u106 106),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z7062 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2842 63),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z926,Z5431,Z926,Z926⟩,⟨Z1937,Z7470,Z1937,Z1937⟩,Z3325,(R (R Z4527 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1217 120),(R Z6761 u4 4),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2244,Z3614⟩,⟨⟨(R u7 Z342 7),(R Z4970 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1509 62),(R Z6893 u74 74),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u116 Z2642 116),Z3858⟩,⟨⟨(R u71 Z739 71),(R (R Z5151 u84 84) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1761 u102 102),(R (R Z7131 u28 28) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2940 57),(R Z4087 u78 78)⟩,⟨⟨Z1023,(R Z5488 u112 112),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z7572,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3390,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4853 u12 12) u76 76) u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1316 90),(R Z6810 u4 4),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u110 (R u109 Z2326 109) 110),Z3665⟩,⟨⟨(R u1 Z392 1),(R Z5000 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1590,Z6937,Z1590,Z1590⟩,(R u116 Z2700 116),Z3880⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5233,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1816,(R Z7251 u28 28),Z1816,Z1816⟩,(R u63 (R u57 Z3019 57) 63),Z4231⟩,⟨⟨Z1078,Z5557,Z1078,Z1078⟩,⟨(R Z2054 u56 56),(R Z7646 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3451,(R (R (R Z4746 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4773 u12 12) u76 76) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1139 7),(R (R Z5732 u102 102) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z7777,Z2196,Z2196⟩,Z3517⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4896 u12 12) u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1385,(R Z6849 u4 4),Z1385,Z1385⟩,Z2507,Z3758⟩,⟨⟨(R Z543 u76 76),(R Z5088 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6995 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R Z885 u26 26),Z5298,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1862,Z7385,Z1862,Z1862⟩,(R u116 Z3105 116),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4813 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z6725 u4 4),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2232,Z3577⟩,⟨⟨(R u71 Z326 71),(R Z4932 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1470 u61 61),(R Z6874 u4 4),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2585,Z3806⟩,⟨⟨(R u7 Z707 7),(R (R Z5128 u84 84) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z7073 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2854 120),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z943,Z5437,Z943,Z943⟩,⟨Z1977,(R Z7491 u28 28),Z1977,Z1977⟩,Z3341,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4834 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z6786 u4 4),Z1235,Z1235⟩,Z2250,Z3619⟩,⟨⟨(R u71 Z362 71),(R Z4979 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1520 62),(R Z6897 u74 74),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u116 Z2646 116),Z3862⟩,⟨⟨(R u71 Z746 71),Z5208,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z7173,Z1765,Z1765⟩,(R u57 Z2947 57),(R Z4107 u78 78)⟩,⟨⟨Z1047,(R Z5511 u106 106),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z7589 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4859 u12 12) u76 76) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z6814 u4 4),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R u109 Z2336 109),Z3675⟩,⟨⟨(R u65 Z427 65),(R (R Z5007 u78 78) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1602 u127 127),Z6941,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u116 (R Z2716 u84 84) 116),Z3885⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5240 u112 112),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1820,Z7298,Z1820,Z1820⟩,(R u63 (R u57 Z3029 57) 63),(R Z4327 u102 102)⟩,⟨⟨Z1097,(R Z5602 u102 102),Z1097,Z1097⟩,⟨(R u120 Z2075 120),Z7667,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3458,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4779 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),(R Z5739 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,Z3524⟩,⟨⟨(R u7 Z304 7),(R (R Z4908 u78 78) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,(R Z6856 u4 4),Z1391,Z1391⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨Z620,(R (R Z5095 u84 84) u112 112),Z620,Z620⟩,⟨(R u1 Z1663 1),Z7017,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2780 62),(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R u90 Z907 90),Z5418,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1894,Z7417,Z1894,Z1894⟩,(R u62 Z3192 62),(R Z4473 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z4817 u12 12) u76 76),Z35,Z35⟩,⟨Z1194,(R (R Z6742 u4 4) u74 74),Z1194,Z1194⟩,Z2236,Z3594⟩,⟨⟨(R u71 Z330 71),(R Z4954 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1485,(R Z6885 u74 74),Z1485,Z1485⟩,(R (R Z2611 u118 118) u122 122),Z3823⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5138 u84 84) u102 102) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z7077 u74 74),Z1724,Z1724⟩,(R Z2877 u127 127),(R Z4064 u78 78)⟩,⟨⟨(R Z967 u84 84),(R Z5444 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z7508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3376,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4840 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6790 u4 4),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2259,Z3642⟩,⟨⟨(R u71 Z366 71),(R (R Z4984 u78 78) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1560 63),Z6920,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2655,Z3868⟩,⟨⟨Z758,(R Z5215 u112 112),Z758,Z758⟩,⟨Z1791,Z7196,Z1791,Z1791⟩,(R u121 Z2957 121),(R Z4142 u84 84)⟩,⟨⟨Z1067,Z5516,Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z7593 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428,(R (R (R Z4736 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4864 u12 12) u76 76) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),(R Z6831 u4 4),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 Z2409 63),Z3691⟩,⟨⟨(R Z436 u74 74),(R (R Z5017 u78 78) u106 106),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1606,Z6953,Z1606,Z1606⟩,Z2731,(R (R (R Z3974 u12 12) u76 76) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5258 u102 102) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,Z7302,Z1846,Z1846⟩,(R u121 Z3046 121),Z4371⟩,⟨⟨Z1103,(R (R Z5653 u102 102) u106 106),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z7691 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3472,(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4801 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R Z5779 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2219,Z3534⟩,⟨⟨(R u7 Z317 7),(R Z4922 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1424 90),(R Z6864 u4 4),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u121 Z2544 121),Z3782⟩,⟨⟨(R u109 Z644 109),(R (R Z5105 u84 84) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),(R Z7056 u74 74),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 Z2792 62),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5424 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u102 102),(R Z7449 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4822 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1206 u56 56),(R Z6757 u4 4),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2240,Z3609⟩,⟨⟨Z334,(R Z4966 u78 78),Z334,Z334⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6889 u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2633,Z3833⟩,⟨⟨(R u7 Z723 7),(R (R Z5143 u84 84) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z7101 u74 74),Z1741,Z1741⟩,(R u120 (R u116 Z2923 116) 120),(R Z4075 u78 78)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5460 u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z7525 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4845 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R Z6799 u4 4),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2292 u76 76) u106 106),Z3649⟩,⟨⟨(R u71 Z370 71),(R (R Z4992 u78 78) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1574,Z6926,Z1574,Z1574⟩,(R u116 Z2694 116),Z3876⟩,⟨⟨Z774,(R Z5224 u102 102),Z774,Z774⟩,⟨Z1808,Z7221,Z1808,Z1808⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4168 u84 84)⟩,⟨⟨Z1074,(R Z5536 u102 102),Z1074,Z1074⟩,⟨Z2041,Z7615,Z2041,Z2041⟩,Z3445,(R (R (R (R Z4740 u12 12) u76 76) u78 78) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z4874 u12 12) u76 76),Z247,Z247⟩,⟨Z1370,(R Z6835 u4 4),Z1370,Z1370⟩,(R (R Z2452 u112 112) u127 127),Z3713⟩,⟨⟨(R Z514 u12 12),(R Z5059 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1630 u64 64),Z6967,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2744 u61 61),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5264 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1851,(R Z7322 u28 28),Z1851,Z1851⟩,(R u121 Z3059 121),Z4400⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z5666 u106 106),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7742 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3498,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23067 ok23067)
